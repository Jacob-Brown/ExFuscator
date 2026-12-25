-- Deobfuscated by exd (ExFuscator deobfuscator)
-- Virtual machine payload lifted from a captured container.

-- ===================== prototype 1 (58 instructions) =====================
local function proto1(...)
  local K = {
    [1] = "world",
    [2] = "print",
    [3] = "K9jAs}t",
    [4] = "ZElG",
    [5] = "sum:",
    [6] = "ipairs",
    [7] = 983720,
    [8] = 994129,
    [9] = nil,
    [10] = nil,
    [11] = nil,
    [12] = nil,
    [13] = nil,
    [14] = nil,
    [15] = nil,
    [16] = nil,
  }
  local R = {}
  for i = 1, 64 do R[i] = nil end
  local pc = 1
  while true do
    if pc == 1 then -- op178 JMP
      pc = 2
    elseif pc == 2 then -- op95 NOP
      -- no effect
      pc = pc + 1
    elseif pc == 3 then -- op110 NEWTABLE
      R[4] = {}
      pc = pc + 1
    elseif pc == 4 then -- op156 LOADI
      R[5] = 1
      pc = pc + 1
    elseif pc == 5 then -- op156 LOADI
      R[6] = 5
      pc = pc + 1
    elseif pc == 6 then -- op96 LOOPDEC
      R[5] = R[5] - 1
      if R[5] <= 0 then pc = 12 else pc = pc + 1 end
    elseif pc == 7 then -- op128 FUSED
      R[9] = R[4]
      R[10] = R[8]
      R[11] = R[3]
      R[13] = K[1]
      R[14] = R[8]
      pc = pc + 1
    elseif pc == 8 then -- op137 CONCAT
      R[12] = R[13] .. R[14]
      pc = pc + 1
    elseif pc == 9 then -- op115 CMPJMP
      pc = pc + 1
    elseif pc == 10 then -- op117 SETLIST
      -- bulk table construction (see body comment)
      pc = pc + 1
    elseif pc == 11 then -- op139 SETT
      R[9][K[10]] = R[2]
      pc = pc + 1
    elseif pc == 12 then -- op131 FORLOOP
      R[5] = R[5] + 1
      if R[5] <= 0 then pc = 7 else pc = pc + 1 end
    elseif pc == 13 then -- op156 LOADI
      R[5] = 0
      pc = pc + 1
    elseif pc == 14 then -- op204 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 15 then -- op181 CMPJMP
      if nil then pc = 16 else pc = pc + 1 end
    elseif pc == 16 then -- op91 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 17 then -- op50 FUSED
      R[22] = R[21]
      R[7] = R[4]
      pc = pc + 1
    elseif pc == 18 then -- op115 CMPJMP
      pc = pc + 1
    elseif pc == 19 then -- op117 SETLIST
      -- bulk table construction (see body comment)
      pc = pc + 1
    elseif pc == 20 then -- op140 CALL
      R[6] = --[[ call sequence, see comment ]] nil
      pc = pc + 1
    elseif pc == 21 then -- op130 FUSED
      R[12] = R[5]
      R[13] = R[9]
      R[11] = R[12] + R[13]
      R[5] = R[11]
      pc = pc + 1
    elseif pc == 22 then -- op142 NOP
      -- no effect
      pc = pc + 1
    elseif pc == 23 then -- op181 CMPJMP
      if nil then pc = 24 else pc = pc + 1 end
    elseif pc == 24 then -- op127 MOVE
      R[8] = R[4]
      pc = pc + 1
    elseif pc == 25 then -- op102 GETT
      R[7] = nil[nil]
      pc = pc + 1
    elseif pc == 26 then -- op115 CMPJMP
      pc = pc + 1
    elseif pc == 27 then -- op181 CMPJMP
      if nil then pc = 28 else pc = pc + 1 end
    elseif pc == 28 then -- op153 LOADK
      R[7] = K[5]
      pc = pc + 1
    elseif pc == 29 then -- op127 MOVE
      R[8] = R[5]
      pc = pc + 1
    elseif pc == 30 then -- op51 CMPJMP
      pc = pc + 1
    elseif pc == 31 then -- op157 RET0
      return
    elseif pc == 32 then -- op156 LOADI
      R[25] = 690
      pc = pc + 1
    elseif pc == 33 then -- op22 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 34 then -- op114 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 35 then -- op156 LOADI
      R[25] = 83
      pc = pc + 1
    elseif pc == 36 then -- op41 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 37 then -- op114 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 38 then -- op156 LOADI
      R[25] = 988
      pc = pc + 1
    elseif pc == 39 then -- op204 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 40 then -- op114 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 41 then -- op156 LOADI
      R[25] = 375
      pc = pc + 1
    elseif pc == 42 then -- op36 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 43 then -- op114 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 44 then -- op156 LOADI
      R[25] = 530
      pc = pc + 1
    elseif pc == 45 then -- op57 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 46 then -- op114 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 47 then -- op156 LOADI
      R[25] = 219
      pc = pc + 1
    elseif pc == 48 then -- op248 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 49 then -- op114 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 50 then -- op156 LOADI
      R[25] = 70
      pc = pc + 1
    elseif pc == 51 then -- op62 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 52 then -- op114 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 53 then -- op156 LOADI
      R[25] = 856
      pc = pc + 1
    elseif pc == 54 then -- op89 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 55 then -- op114 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 56 then -- op156 LOADI
      R[25] = 864
      pc = pc + 1
    elseif pc == 57 then -- op244 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 58 then -- op114 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    else
      error("prototype 1: bad pc " .. tostring(pc))
    end
  end
end

-- ===================== prototype 2 (35 instructions) =====================
local function proto2(...)
  local K = {
    [1] = 713,
    [2] = "ZElG",
    [3] = -88789,
    [4] = "+?Z83@A;=;6",
    [5] = "!",
    [6] = "Hello, ",
    [7] = 829318,
    [8] = nil,
    [9] = nil,
    [10] = nil,
    [11] = nil,
    [12] = nil,
    [13] = nil,
    [14] = nil,
    [15] = nil,
  }
  local R = {}
  for i = 1, 64 do R[i] = nil end
  local pc = 1
  while true do
    if pc == 1 then -- op178 JMP
      pc = 2
    elseif pc == 2 then -- op153 LOADK
      R[4] = K[6]
      pc = pc + 1
    elseif pc == 3 then -- op127 MOVE
      R[5] = R[2]
      pc = pc + 1
    elseif pc == 4 then -- op106 SETLIST
      -- bulk table construction (see body comment)
      pc = pc + 1
    elseif pc == 5 then -- op156 LOADI
      R[9] = 713
      pc = pc + 1
    elseif pc == 6 then -- op156 LOADI
      R[10] = 713
      pc = pc + 1
    elseif pc == 7 then -- op156 LOADI
      R[11] = 0
      pc = pc + 1
    elseif pc == 8 then -- op13 CMPJMP
      if R[9] then pc = 9 else pc = pc + 1 end
    elseif pc == 9 then -- op178 JMP
      pc = 11
    elseif pc == 10 then -- op178 JMP
      pc = 15
    elseif pc == 11 then -- op9 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 12 then -- op81 ARITH
      R[10] = R[10] - R[9]
      pc = pc + 1
    elseif pc == 13 then -- op212 ARITH
      R[10] = R[10] * R[9]
      pc = pc + 1
    elseif pc == 14 then -- op235 ARITH
      R[10] = R[9] + R[10]
      pc = pc + 1
    elseif pc == 15 then -- op103 CONCAT
      R[3] = R[3] .. nil
      pc = pc + 1
    elseif pc == 16 then -- op127 MOVE
      R[4] = R[3]
      pc = pc + 1
    elseif pc == 17 then -- op193 RET1
      return R[2]
    elseif pc == 18 then -- op156 LOADI
      R[18] = 258
      pc = pc + 1
    elseif pc == 19 then -- op21 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 20 then -- op114 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 21 then -- op156 LOADI
      R[18] = 471
      pc = pc + 1
    elseif pc == 22 then -- op35 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 23 then -- op114 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 24 then -- op156 LOADI
      R[18] = 599
      pc = pc + 1
    elseif pc == 25 then -- op44 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 26 then -- op114 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 27 then -- op156 LOADI
      R[18] = 110
      pc = pc + 1
    elseif pc == 28 then -- op32 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 29 then -- op114 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 30 then -- op156 LOADI
      R[18] = 715
      pc = pc + 1
    elseif pc == 31 then -- op61 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 32 then -- op114 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 33 then -- op156 LOADI
      R[18] = 771
      pc = pc + 1
    elseif pc == 34 then -- op210 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 35 then -- op114 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    else
      error("prototype 2: bad pc " .. tostring(pc))
    end
  end
end

-- ===================== prototype 3 (8 instructions) =====================
local function proto3(...)
  local K = {
    [1] = 74937,
    [2] = 694099,
    [3] = 831578,
    [4] = nil,
    [5] = nil,
    [6] = nil,
    [7] = nil,
    [8] = nil,
    [9] = nil,
    [10] = nil,
    [11] = nil,
  }
  local R = {}
  for i = 1, 64 do R[i] = nil end
  local pc = 1
  while true do
    if pc == 1 then -- op156 LOADI
      R[1] = 67231
      pc = pc + 1
    elseif pc == 2 then -- op17 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 3 then -- op156 LOADI
      R[2] = 73223
      pc = pc + 1
    elseif pc == 4 then -- op212 ARITH
      R[3] = R[1] * R[2]
      pc = pc + 1
    elseif pc == 5 then -- op156 LOADI
      R[4] = 9175
      pc = pc + 1
    elseif pc == 6 then -- op235 ARITH
      R[5] = R[3] + R[4]
      pc = pc + 1
    elseif pc == 7 then -- op2 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 8 then -- op193 RET1
      return R[2]
    else
      error("prototype 3: bad pc " .. tostring(pc))
    end
  end
end

-- ===================== prototype 4 (5 instructions) =====================
local function proto4(...)
  local K = {
    [1] = -821257,
    [2] = 85304,
    [3] = 954228,
    [4] = -404037,
    [5] = 723648,
    [6] = 789037,
    [7] = true,
    [8] = "K9jAs}t",
    [9] = 502526,
    [10] = 15147,
  }
  local R = {}
  for i = 1, 64 do R[i] = nil end
  local pc = 1
  while true do
    if pc == 1 then -- op112 UNM
      R[3] = -R[1]
      pc = pc + 1
    elseif pc == 2 then -- op127 MOVE
      R[1] = R[1]
      pc = pc + 1
    elseif pc == 3 then -- op152 LOADNIL
      R[4] = nil
      pc = pc + 1
    elseif pc == 4 then -- op152 LOADNIL
      R[1] = nil
      pc = pc + 1
    elseif pc == 5 then -- op157 RET0
      return
    else
      error("prototype 4: bad pc " .. tostring(pc))
    end
  end
end

-- ===================== prototype 5 (6 instructions) =====================
local function proto5(...)
  local K = {
    [1] = -431825,
    [2] = 974136,
    [3] = 388531,
    [4] = false,
    [5] = 911562,
    [6] = nil,
    [7] = nil,
    [8] = nil,
    [9] = nil,
    [10] = nil,
  }
  local R = {}
  for i = 1, 64 do R[i] = nil end
  local pc = 1
  while true do
    if pc == 1 then -- op208 LOADBOOL
      R[1] = true
      pc = pc + 1
    elseif pc == 2 then -- op112 UNM
      R[3] = -R[2]
      pc = pc + 1
    elseif pc == 3 then -- op152 LOADNIL
      R[4] = nil
      pc = pc + 1
    elseif pc == 4 then -- op153 LOADK
      R[2] = K[2]
      pc = pc + 1
    elseif pc == 5 then -- op156 LOADI
      R[3] = 949891
      pc = pc + 1
    elseif pc == 6 then -- op157 RET0
      return
    else
      error("prototype 5: bad pc " .. tostring(pc))
    end
  end
end

-- ===================== prototype 6 (9 instructions) =====================
local function proto6(...)
  local K = {
    [1] = 839540,
    [2] = 706249,
    [3] = -413776,
    [4] = "plmo",
    [5] = "hakyd",
    [6] = 197080,
    [7] = nil,
    [8] = nil,
    [9] = nil,
    [10] = nil,
  }
  local R = {}
  for i = 1, 64 do R[i] = nil end
  local pc = 1
  while true do
    if pc == 1 then -- op127 MOVE
      R[4] = R[3]
      pc = pc + 1
    elseif pc == 2 then -- op243 LOADBOOL
      R[2] = false
      pc = pc + 1
    elseif pc == 3 then -- op127 MOVE
      R[3] = R[4]
      pc = pc + 1
    elseif pc == 4 then -- op208 LOADBOOL
      R[4] = true
      pc = pc + 1
    elseif pc == 5 then -- op112 UNM
      R[1] = -R[4]
      pc = pc + 1
    elseif pc == 6 then -- op77 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 7 then -- op93 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 8 then -- op210 DECOY
      -- decoy: anti-tamper guard, no effect
      pc = pc + 1
    elseif pc == 9 then -- op157 RET0
      return
    else
      error("prototype 6: bad pc " .. tostring(pc))
    end
  end
end

-- ===================== prototype 7 (6 instructions) =====================
local function proto7(...)
  local K = {
    [1] = "nwzfw",
    [2] = -865474,
    [3] = "zkidx",
    [4] = "aavlzwaljs",
    [5] = 273378,
    [6] = nil,
    [7] = nil,
    [8] = nil,
    [9] = nil,
    [10] = nil,
  }
  local R = {}
  for i = 1, 64 do R[i] = nil end
  local pc = 1
  while true do
    if pc == 1 then -- op127 MOVE
      R[1] = R[1]
      pc = pc + 1
    elseif pc == 2 then -- op152 LOADNIL
      R[1] = nil
      pc = pc + 1
    elseif pc == 3 then -- op153 LOADK
      R[1] = K[3]
      pc = pc + 1
    elseif pc == 4 then -- op112 UNM
      R[4] = -R[3]
      pc = pc + 1
    elseif pc == 5 then -- op152 LOADNIL
      R[4] = nil
      pc = pc + 1
    elseif pc == 6 then -- op193 RET1
      return R[2]
    else
      error("prototype 7: bad pc " .. tostring(pc))
    end
  end
end

-- ===================== prototype 8 (9 instructions) =====================
local function proto8(...)
  local K = {
    [1] = "+?Z83@A;=;6",
    [2] = "yfujukljq",
    [3] = 624862,
    [4] = "lkdtzms",
    [5] = 827686,
    [6] = "ZElG",
    [7] = 650457,
    [8] = nil,
    [9] = nil,
    [10] = nil,
    [11] = nil,
  }
  local R = {}
  for i = 1, 64 do R[i] = nil end
  local pc = 1
  while true do
    if pc == 1 then -- op153 LOADK
      R[2] = K[2]
      pc = pc + 1
    elseif pc == 2 then -- op153 LOADK
      R[4] = K[5]
      pc = pc + 1
    elseif pc == 3 then -- op156 LOADI
      R[3] = 402763
      pc = pc + 1
    elseif pc == 4 then -- op152 LOADNIL
      R[4] = nil
      pc = pc + 1
    elseif pc == 5 then -- op243 LOADBOOL
      R[2] = false
      pc = pc + 1
    elseif pc == 6 then -- op112 UNM
      R[4] = -R[1]
      pc = pc + 1
    elseif pc == 7 then -- op153 LOADK
      R[2] = K[3]
      pc = pc + 1
    elseif pc == 8 then -- op152 LOADNIL
      R[3] = nil
      pc = pc + 1
    elseif pc == 9 then -- op157 RET0
      return
    else
      error("prototype 8: bad pc " .. tostring(pc))
    end
  end
end

