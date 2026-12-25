local function greet(name)
    local msg = "Hello, " .. name .. "!"
    return msg
end

local t = {}
for i = 1, 5 do
    t[i] = greet("world" .. i)
end

local sum = 0
for i, v in ipairs(t) do
    sum = sum + i
end

print(t[1])
print("sum:", sum)
