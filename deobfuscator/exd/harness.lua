--[[
  ExFuscator deobfuscator -- runtime capture harness.

  Loads a protected Lua file inside a real Lua 5.1 runtime (LuaJIT or PUC Lua),
  captures every generated stage, locates the embedded ExVM, forces it to decode
  every prototype, materialises the constant pools and finally probes every
  opcode handler with a fully instrumented execution environment.

  Usage: lua harness.lua <protected.lua> <dumpdir>
  Output: <dumpdir>/stageN.lua, <dumpdir>/dump.json
]]

local inputPath, dumpDir = arg[1], arg[2]
if not inputPath or not dumpDir then
  io.stderr:write("usage: lua harness.lua <protected.lua> <dumpdir>\n")
  os.exit(2)
end
local jsonOut = dumpDir .. "/dump.json"

local sfmt, sbyte, schar, ssub = string.format, string.byte, string.char, string.sub
local tconcat = table.concat

--------------------------------------------------------------------- JSON utils
local function esc(s)
  return (s:gsub('[%z\1-\31\127-\255"\\]', function(c)
    if c == '"' then return '\\"' end
    if c == '\\' then return '\\\\' end
    if c == '\n' then return '\\n' end
    if c == '\r' then return '\\r' end
    if c == '\t' then return '\\t' end
    return sfmt('\\u%04x', sbyte(c))
  end))
end

local function num(v)
  if v ~= v then return "null" end
  if v == math.huge then return "1e999" end
  if v == -math.huge then return "-1e999" end
  if v == math.floor(v) and math.abs(v) < 1e15 then return sfmt("%d", v) end
  return sfmt("%.17g", v)
end

local function enc(v, depth, seen)
  depth = depth or 0
  seen = seen or {}
  local t = type(v)
  if t == "nil" then return '{"t":"nil"}'
  elseif t == "boolean" then return v and '{"t":"b","v":true}' or '{"t":"b","v":false}'
  elseif t == "number" then return '{"t":"n","v":' .. num(v) .. '}'
  elseif t == "string" then
    if #v <= 400 then return '{"t":"s","v":"' .. esc(v) .. '"}'
    else return '{"t":"s","v":"' .. esc(ssub(v, 1, 400)) .. '","len":' .. #v .. '}' end
  elseif t == "function" then return '{"t":"f"}'
  elseif t == "table" then
    if seen[v] then return '{"t":"@ref"}' end
    if depth >= 2 then return '{"t":"t"}' end
    seen[v] = true
    local parts, n = {}, 0
    for k, val in pairs(v) do
      n = n + 1
      if n > 128 then break end
      parts[#parts + 1] = "[" .. enc(k, depth + 1, seen) .. "," .. enc(val, depth + 1, seen) .. "]"
    end
    seen[v] = nil
    return '{"t":"tbl","e":[' .. tconcat(parts, ",") .. "]}"
  end
  return '{"t":"nil"}'
end
local function encS(v) return enc(v, 0, {}) end

------------------------------------------------------------------ stage capture
local stages = {}
local realLoadString = loadstring
local realLoad = load

local function saveStage(src, kind)
  local n = #stages + 1
  local path = sfmt("%s/stage%d.lua", dumpDir, n)
  local f = io.open(path, "wb")
  if f then f:write(src) f:close() end
  stages[n] = { path = path, len = #src, kind = kind }
end

loadstring = function(src, name)
  if type(src) == "string" then saveStage(src, "loadstring") end
  return realLoadString(src, name)
end
function load(f, name, ...)
  if type(f) == "string" then saveStage(f, "load") end
  return realLoad(f, name, ...)
end

--------------------------------------------------------------------- discovery
local funcSeen = {}
local dispTables = {}      -- table -> true  (numeric key -> function)
local sizeTables = {}      -- table -> true  (numeric key -> small number)
local modules = {}         -- function -> {disp=..., sizes=...}

local function scanTable(t)
  local n, allFn, allNum = 0, true, true
  for k, v in pairs(t) do
    if type(k) ~= "number" then return end
    n = n + 1
    if type(v) == "function" then allNum = false
    elseif type(v) == "number" then
      allFn = false
      if v < 2 or v > 64 then allNum = false end
    else return end
  end
  if allFn and n >= 16 then dispTables[t] = true end
  if allNum and n >= 90 then sizeTables[t] = true end
end

local function inspect(f)
  if funcSeen[f] then return end
  funcSeen[f] = true
  local i, disp, sizes = 1, nil, nil
  while true do
    local nm, val = debug.getupvalue(f, i)
    if not nm then break end
    if type(val) == "table" then
      if not dispTables[val] and not sizeTables[val] then scanTable(val) end
      if dispTables[val] then disp = val end
      if sizeTables[val] then sizes = val end
    end
    i = i + 1
  end
  if disp and sizes then modules[f] = { disp = disp, sizes = sizes } end
end

local knownAcm, acmIds = {}, {}
local preloaded = {}
local loaders = {}         -- loader fn -> {abx=..., protos={}}
local allCalls = {}
local constLoaders = {}    -- fn -> {acm -> true}
local recording = true

local function noteConstLoad(callee, a1, a2)
  if type(callee) ~= "function" then return end
  if type(a1) ~= "table" or type(a2) ~= "number" then return end
  if knownAcm[a1] then
    local e = constLoaders[callee]
    if not e then e = {} constLoaders[callee] = e end
    e[a1] = true
  end
end

local function hook()
  local info = debug.getinfo(2, "f")
  if not info or not info.func then return end
  local f = info.func
  inspect(f)
  if not recording then return end
  local _, a1 = debug.getlocal(2, 1)
  local _, a2 = debug.getlocal(2, 2)
  if modules[f] and type(a1) == "number" and type(a2) == "table" then
    local e = loaders[f]
    if not e then e = { abx = a2, protos = {} } loaders[f] = e end
    e.protos[a1] = true
    if not preloaded[a2] then
      preloaded[a2] = true
      for uo = 1, 300 do
        local okl, acm = pcall(f, uo, a2)
        if okl and type(acm) == "table" and not knownAcm[acm] then
          knownAcm[acm] = true
          acmIds[acm] = uo
        end
      end
    end
  elseif type(a1) == "table" and type(a2) == "table" and #allCalls < 600 then
    allCalls[#allCalls + 1] = a1
  end
  noteConstLoad(f, a1, a2)
end

------------------------------------------------------------------- run payload
debug.sethook(hook, "c")
local ok, err = pcall(dofile, inputPath)
debug.sethook()
recording = false
local runErr = ok and nil or tostring(err)

----------------------------------------------------------------- proto loading
local containers = {}
local containerByAbx = {}

local function containerFor(abx)
  local c = containerByAbx[abx]
  if c then return c end
  c = { abx = abx, loader = nil, protos = {} }
  containerByAbx[abx] = c
  containers[#containers + 1] = c
  return c
end

for f, info in pairs(loaders) do
  local c = containerFor(info.abx)
  c.loader = f
  local m = modules[f]
  if m then
    local n = 0
    for _ in pairs(m.disp) do n = n + 1 end
    c.dispSize = n
    c.dispatch = m.disp
  end
  local fails, uo = 0, 1
  while uo <= 600 and fails < 16 do
    local okl, acm = pcall(f, uo, info.abx)
    if okl and type(acm) == "table" then
      acmIds[acm] = uo
      knownAcm[acm] = true
      local dup = false
      for _, p in ipairs(c.protos) do if p.id == uo then dup = true break end end
      if not dup then c.protos[#c.protos + 1] = { id = uo, acm = acm } end
      fails = 0
    else
      fails = fails + 1
    end
    uo = uo + 1
  end
end

--------------------------------------------------------------- const discovery
local function findConstLoader(c, acm)
  for f, acms in pairs(constLoaders) do
    if acms[acm] then return f end
  end
  -- behavioural discovery among the loader's upvalues
  local bestFn, bestScore = nil, 0
  local function tryFn(f)
    if type(f) ~= "function" then return end
    local before = {}
    for k, v in pairs(acm) do
      if type(v) == "table" then before[k] = #v end
    end
    local okc = pcall(f, acm, 2)
    if not okc then return end
    local score = 0
    for k, v in pairs(acm) do
      if type(v) == "table" and before[k] and #v > before[k] then score = score + 1 end
    end
    if score > bestScore then bestScore = score bestFn = f end
  end
  local i = 1
  while true do
    local nm, val = debug.getupvalue(c.loader, i)
    if not nm then break end
    tryFn(val)
    i = i + 1
  end
  if bestScore > 0 then return bestFn end
  return nil
end

local function materialiseConsts(f, acm, maxIdx)
  local out, nilRun = {}, 0
  for i = 1, maxIdx do
    local okc, v = pcall(f, acm, i)
    if not okc then break end
    out[#out + 1] = { i = i, v = encS(v) }
    if v == nil then nilRun = nilRun + 1 else nilRun = 0 end
    if nilRun >= 8 then break end
  end
  return out
end

----------------------------------------------------------------- proto decoding
local function findDecoder(acm)
  for k, v in pairs(acm) do
    if type(v) == "function" then
      local okd, r = pcall(v, 1)
      if okd and type(r) == "table" then
        local nums = 0
        for _, vv in pairs(r) do if type(vv) == "number" then nums = nums + 1 end end
        if nums >= 3 then return v end
      end
    end
  end
  return nil
end

local function decodeProto(acm)
  local decoder = findDecoder(acm)
  local ins = {}
  if not decoder then return ins, nil end
  local pc = 1
  while pc <= 6000 do
    local okd, r = pcall(decoder, pc)
    if not okd or type(r) ~= "table" then break end
    local fields = {}
    for k, v in pairs(r) do
      if type(k) == "number" and type(v) == "number" then fields[tostring(k)] = v end
    end
    local handler = r[8]
    ins[#ins + 1] = { pc = pc, f = fields, handler = handler }
    pc = pc + 1
  end
  return ins, decoder
end

--------------------------------------------------------------- handler probing
-- Instrumented register file: logs every read and write.
local function makeRegs(init)
  local backing, reads, writes = {}, {}, {}
  for k, v in pairs(init) do backing[k] = v end
  for i = 1, 512 do if backing[i] == nil then backing[i] = i * 0 end end
  local proxy = setmetatable({}, {
    __index = function(_, k)
      reads[k] = (reads[k] or 0) + 1
      return backing[k]
    end,
    __newindex = function(_, k, v)
      writes[k] = v
      backing[k] = v
    end,
    __len = function() return 512 end,
  })
  return proxy, reads, writes, backing
end

local function snapshotUpvalues(h)
  local ups, i = {}, 1
  while true do
    local nm, val = debug.getupvalue(h, i)
    if not nm then break end
    ups[i] = { name = nm, value = val }
    i = i + 1
  end
  return ups
end

local function snapTables(backing)
  local snap = {}
  for i = 1, 512 do
    local v = rawget(backing, i)
    if type(v) == "table" then
      local t = {}
      for k, val in pairs(v) do
        if type(val) ~= "table" and type(val) ~= "function" then t[k] = val end
      end
      snap[i] = t
    end
  end
  return snap
end

local function diffTables(before, backing)
  local out = {}
  for i, snap in pairs(before) do
    local v = rawget(backing, i)
    if type(v) == "table" then
      for k, val in pairs(v) do
        if type(val) ~= "table" and type(val) ~= "function" then
          if snap[k] == nil or snap[k] ~= val then
            out[#out + 1] = { reg = i, k = encS(k), v = encS(val) }
          end
        end
      end
    end
  end
  return out
end

local function probe(h, aat, fields, init)
  local regs, reads, writes, backing = makeRegs(init)
  local ins = {}
  for i = 1, 24 do ins[i] = 0 end
  for k, v in pairs(fields) do ins[tonumber(k)] = v end
  local upsBefore = snapshotUpvalues(h)
  local pcArg = 40
  local tabsBefore = snapTables(backing)
  local gmLog = {}
  aat.st = setmetatable({}, {
    __index = function(_, k)
      if k == "gm" then
        return setmetatable({}, {
          __index = function(_, k2) return "<G:" .. tostring(k2) .. ">" end,
          __newindex = function(_, k2, v) gmLog[#gmLog + 1] = { k = encS(k2), v = encS(v) } end,
        })
      end
      return "<st:" .. tostring(k) .. ">"
    end,
    __newindex = function() end,
  })
  local okp, ret = pcall(h, aat, regs, 0, ins, pcArg)
  local tmut = diffTables(tabsBefore, backing)
  local upsAfter = snapshotUpvalues(h)
  local changed = {}
  for i, u in ipairs(upsBefore) do
    local u2 = upsAfter[i]
    if u2 and not rawequal(u.value, u2.value) then
      changed[#changed + 1] = { name = u.name, v = encS(u2.value) }
    end
  end
  -- restore upvalues we perturbed (return-value buffers etc.)
  for i, u in ipairs(upsBefore) do
    if not rawequal(u.value, upsAfter[i] and upsAfter[i].value) then
      pcall(debug.setupvalue, h, i, u.value)
    end
  end
  local readList, writeList, initMap = {}, {}, {}
  for k, n in pairs(reads) do
    readList[#readList + 1] = { k = k, n = n }
    initMap[tostring(k)] = encS(init[k])
  end
  for k, v in pairs(writes) do
    writeList[#writeList + 1] = { k = k, v = encS(backing[k]) }
    if initMap[tostring(k)] == nil then initMap[tostring(k)] = encS(init[k]) end
  end
  return {
    ok = okp, err = (not okp) and tostring(ret) or nil,
    ret = okp and encS(ret) or nil,
    reads = readList, writes = writeList, ups = changed,
    init = initMap,
    tmut = tmut, gm = gmLog,
    pc = pcArg,
  }
end

-- three register scenarios, sharing the real instruction fields of a sample
local SCEN = {
  { name = "num", fn = function(i) return 1000 + i * 7 end },
  { name = "numrev", fn = function(i) return 900000 - i * 11 end },
  { name = "eq", fn = function(i) return 7717 end },
  { name = "zero", fn = function(i) return 0 end },
  { name = "str", fn = function(i) return "S" .. i end },
  { name = "tbl", fn = function(i) return { tag = i, [1] = i } end },
  { name = "fn", fn = function(i) return function() return i end end },
  { name = "true", fn = function(i) return true end },
  { name = "false", fn = function(i) return false end },
  { name = "boolnil", fn = function(i) if i % 3 == 0 then return false elseif i % 3 == 1 then return nil else return true end end },
}

local function probeOp(h, aat, sampleFields)
  local out = {}
  -- scenario A: real fields (constants / jump keys resolve), numeric registers
  for _, sc in ipairs(SCEN) do
    local init = {}
    for i = 1, 128 do init[i] = sc.fn(i) end
    local r = probe(h, aat, sampleFields, init)
    r.scen = sc.name
    r.fields = sampleFields
    out[#out + 1] = r
  end
  -- scenario B: synthetic distinct field values (reveals operand roles)
  local synth = {}
  for i = 2, 40 do synth[i] = 300 + i end
  for _, sc in ipairs(SCEN) do
    local init = {}
    for i = 1, 512 do init[i] = sc.fn(i) end
    local r = probe(h, aat, synth, init)
    r.scen = "synth_" .. sc.name
    r.fields = synth
    out[#out + 1] = r
  end
  return out
end

------------------------------------------------------------------ assembling
local dump = {
  input = inputPath,
  ok = ok,
  err = runErr,
  stages = stages,
  containers = {},
}

for ci, c in ipairs(containers) do
  local out = { index = ci, dispSize = c.dispSize or 0, protos = {}, ops = {} }
  local baseAcm = c.protos[1] and c.protos[1].acm or nil

  -- entry prototypes: top level calls into a proto state
  out.runs = {}
  for _, t in ipairs(allCalls) do
    local id = acmIds[t]
    if id then out.runs[#out.runs + 1] = id end
  end

  -- proto structures
  local opSamples = {}
  for _, p in ipairs(c.protos) do
    local ins, decoder = decodeProto(p.acm)
    local consts = {}
    local cl = findConstLoader(c, p.acm)
    if cl then
      local maxIdx = 4
      for _, i2 in ipairs(ins) do
        for _, k in ipairs({ "2", "3", "4", "5", "6" }) do
          local v = i2.f[k]
          if v and v > maxIdx and v < 4000 then maxIdx = v end
        end
      end
      consts = materialiseConsts(cl, p.acm, math.min(maxIdx + 6, 2000))
    end
    for _, i2 in ipairs(ins) do
      local id = i2.f["7"]
      if id and not opSamples[id] then i2.protoId = p.id; opSamples[id] = i2 end
    end
    local fields = {}
    for k, v in pairs(p.acm) do
      local tk = type(v)
      if tk == "number" or tk == "string" or tk == "boolean" then
        fields[tostring(k)] = encS(v)
      end
    end
    local tables = {}
    for k, v in pairs(p.acm) do
      if type(v) == "table" then
        local n = 0
        for _ in pairs(v) do n = n + 1 end
        if n > 80 then
          tables[tostring(k)] = { count = n }
        else
          local items = {}
          for k2, v2 in pairs(v) do
            local tk2 = type(v2)
            if tk2 == "number" or tk2 == "string" or tk2 == "boolean" then
              items[#items + 1] = { encS(k2), encS(v2) }
            else
              items[#items + 1] = { encS(k2), encS(tk2) }
            end
          end
          tables[tostring(k)] = { items = items }
        end
      end
    end
    -- control-flow harvesting: run each instruction's own handler in a
    -- scratch state and record which pc values it can jump to
    local edges = {}
    do
      local protoAcmAll = p.acm
      local function aatFor()
        return {
          P = protoAcmAll,
          st = setmetatable({}, {
            __index = function(_, k)
              if k == "gm" then
                return setmetatable({}, {
                  __index = function(_, k2) return nil end,
                  __newindex = function() end,
                })
              end
              return nil
            end,
            __newindex = function() end,
          }),
          uv = setmetatable({}, { __index = function() return { r = nil, v = nil, m = 0, idx = 0 } end }),
        }
      end
      local fillers = {
        function() return nil end,
        function(i) return 0 end,
        function(i) return 1 end,
        function(i) return i end,
        function(i) return true end,
        function(i) return "S" .. i end,
        function(i) if i % 2 == 0 then return 0 else return 1 end end,
        function(i) return i % 2 end,
        function(i) return (i * 7) % 5 end,
        function(i) return 1000 - i end,
        function(i) return -i end,
        function(i) if i % 3 == 0 then return 0 elseif i % 3 == 1 then return 1 else return -1 end end,
      }
      for _, i2 in ipairs(ins) do
        local h = i2.handler
        if type(h) == "function" then
          local targets, seen = {}, {}
          for _, fn in ipairs(fillers) do
            local regs = {}
            for r = 1, 300 do regs[r] = fn(r) end
            local flds = {}
            for k, v in pairs(i2.f) do flds[tonumber(k)] = v end
            local okc, nxt = pcall(h, aatFor(), regs, 0, flds, i2.pc + 1)
            if okc and type(nxt) == "number" and nxt > 0 and not seen[nxt] then
              seen[nxt] = true
              targets[#targets + 1] = nxt
            end
          end
          edges[tostring(i2.pc)] = targets
        end
      end
    end
    out.protos[#out.protos + 1] = {
      id = p.id, nInstr = #ins, hasDecoder = decoder ~= nil,
      fields = fields, tables = tables, consts = consts,
      instrs = ins, edges = edges,
    }
  end

  -- handler probing
  local function makeAat(pcm)
  return {
    P = pcm or baseAcm,
    st = setmetatable({}, {
      __index = function(_, k)
        if k == "gm" then
          return setmetatable({}, {
            __index = function(_, k2) return "<G:" .. tostring(k2) .. ">" end,
            __newindex = function() end,
          })
        end
        return "<st:" .. tostring(k) .. ">"
      end,
      __newindex = function() end,
    }),
  }
  end

  local aat = baseAcm and makeAat(baseAcm) or nil

  if aat then
    local protoAcm = {}
    for _, pp in ipairs(c.protos) do protoAcm[pp.id] = pp.acm end
    for id, sample in pairs(opSamples) do
      local pcm = protoAcm[sample.protoId]
      local aatOp = makeAat(pcm) or aat
      local h = sample.handler
      if type(h) == "function" then
        local okp, res = pcall(probeOp, h, aatOp, sample.f)
        if okp then
          out.ops[tostring(id)] = { sample = sample.f, proto = sample.protoId or -1, results = res }
        end
      end
      -- also probe the canonical dispatch entry for this id when present
      if c.dispatch and type(c.dispatch[id]) == "function" then
        local okp2, res2 = pcall(probeOp, c.dispatch[id], aatOp, sample.f)
        if okp2 then
          local key = tostring(id) .. "d"
          out.ops[key] = { sample = sample.f, proto = sample.protoId or -1, results = res2 }
        end
      end
    end
  end

  dump.containers[ci] = out
end

------------------------------------------------------------------- write json
local f = io.open(jsonOut, "w")
local function W(s) f:write(s) end
W("{\n")
W('"input":' .. ('"%s"'):format(esc(dump.input)) .. ",\n")
W('"ok":' .. tostring(dump.ok) .. ",\n")
if dump.err then W('"err":"' .. esc(dump.err) .. '",\n') end
W('"stages":[')
for i, s in ipairs(dump.stages) do
  if i > 1 then W(",") end
  W(('{"path":"%s","len":%d}'):format(esc(s.path), s.len))
end
W("],\n")

local function emitScalarMap(t, conv)
  W("{")
  local first = true
  for k, v in pairs(t) do
    if not first then W(",") end
    first = false
    W(('"%s":%s'):format(esc(tostring(k)), conv(v)))
  end
  W("}")
end

W('"containers":[')
for ci, c in ipairs(dump.containers) do
  if ci > 1 then W(",") end
  W(('{"index":%d,"dispSize":%d,"runs":['):format(c.index, c.dispSize))
  W(tconcat(c.runs, ","))
  W('],"ops":{')
  local firstOp = true
  for id, o in pairs(c.ops) do
    if not firstOp then W(",") end
    firstOp = false
    W(('"%s":{"sampleProto":%d,"sample":{'):format(esc(id), o.proto or -1))
    local fparts = {}
    for k, v in pairs(o.sample) do fparts[#fparts + 1] = ('"%s":%s'):format(k, num(v)) end
    W(tconcat(fparts, ","))
    W('},"results":[')
    for ri, r in ipairs(o.results) do
      if ri > 1 then W(",") end
      W(('{"scen":"%s","ok":%s,"pc":%d'):format(esc(r.scen), tostring(r.ok), r.pc))
      if r.err then W(',"err":"' .. esc(r.err) .. '"') end
      if r.ret then W(',"ret":' .. r.ret) end
      W(',"reads":[')
      for k, rd in ipairs(r.reads) do
        if k > 1 then W(",") end
        W(('{"k":%d,"n":%d}'):format(rd.k, rd.n))
      end
      W('],"writes":[')
      for k, wr in ipairs(r.writes) do
        if k > 1 then W(",") end
        W(('{"k":%d,"v":%s}'):format(wr.k, wr.v))
      end
      W('],"init":{')
      local ifirst = true
      for k, v in pairs(r.init or {}) do
        if not ifirst then W(",") end
        ifirst = false
        W(('"%s":%s'):format(esc(k), v))
      end
      W('},"ups":[')
      for k, up in ipairs(r.ups) do
        if k > 1 then W(",") end
        W(('{"name":"%s","v":%s}'):format(esc(up.name), up.v))
      end
      W('],"tmut":[')
      for k, tm in ipairs(r.tmut or {}) do
        if k > 1 then W(",") end
        W(('{"r":%d,"k":%s,"v":%s}'):format(tm.reg, tm.k, tm.v))
      end
      W('],"gm":[')
      for k, gm in ipairs(r.gm or {}) do
        if k > 1 then W(",") end
        W(('{"k":%s,"v":%s}'):format(gm.k, gm.v))
      end
      W("]}")
    end
    W("]}")
  end
  W('},"protos":[')
  for pi, p in ipairs(c.protos) do
    if pi > 1 then W(",") end
    W(('{"id":%d,"nInstr":%d,"hasDecoder":%s,"fields":'):format(
      p.id, p.nInstr, tostring(p.hasDecoder)))
    emitScalarMap(p.fields, function(v) return v end)
    W(',"tables":{')
    local firstT = true
    for k, t in pairs(p.tables) do
      if not firstT then W(",") end
      firstT = false
      W(('"%s":'):format(esc(k)))
      if t.count then
        W(('{"count":%d}'):format(t.count))
      else
        W('{"items":[')
        for ii, it in ipairs(t.items) do
          if ii > 1 then W(",") end
          W("[" .. it[1] .. "," .. it[2] .. "]")
        end
        W("]}")
      end
    end
    W('},"consts":[')
    for ii, cst in ipairs(p.consts) do
      if ii > 1 then W(",") end
      W(('{"i":%d,"v":%s}'):format(cst.i, cst.v))
    end
    W('],"instrs":[')
    for ii, ins in ipairs(p.instrs) do
      if ii > 1 then W(",") end
      W(('{"pc":%d,"f":'):format(ins.pc))
      -- only numeric fields; handler functions are identified by op id
      local parts = {}
      for k, v in pairs(ins.f) do parts[#parts + 1] = ('"%s":%s'):format(k, num(v)) end
      local eparts = {}
      local ed = p.edges and p.edges[tostring(ins.pc)]
      if ed then for _, t in ipairs(ed) do eparts[#eparts + 1] = tostring(t) end end
      W("{" .. tconcat(parts, ",") .. '},"next":[' .. tconcat(eparts, ",") .. "]}")
    end
    W("]}")
  end
  W("]}")
end
W("]\n}\n")
f:close()

io.stderr:write(sfmt("captured: %d stage(s), %d container(s), payload ok=%s\n",
  #stages, #containers, tostring(ok)))
