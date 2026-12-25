-- rich feature coverage
local counter = 0
local store = {}

local function add(a, b)
    counter = counter + 1
    return a + b
end

local function classify(n)
    if n < 0 then
        return "negative"
    elseif n == 0 then
        return "zero"
    elseif n < 10 then
        return "small"
    else
        return "large"
    end
end

local t = { 3, 1, 4, 1, 5, 9 }
local total = 0
for i = 1, #t do
    total = total + t[i]
end

local i = 0
while i < 5 do
    i = i + 1
    store[i] = classify(i - 3)
end

local repeatCount = 0
repeat
    repeatCount = repeatCount + 1
until repeatCount >= 3

local parts = {}
for key, value in pairs(store) do
    parts[#parts + 1] = key .. "=" .. value
end

local obj = { name = "ex", count = 7, nested = { deep = true } }
obj.count = obj.count + 1
obj["extra"] = #parts

local str = ("a"):rep(3) .. "-" .. tostring(total) .. "-" .. tostring(counter)
local num = 2 ^ 3 + 7 % 4 - 10 / 5

print(classify(-1), classify(0), classify(5), classify(99))
print(table.concat(parts, ","))
print(obj.name, obj.count, obj.extra, obj.nested.deep)
print(str, num, add(2, 3))
print(math.floor(3.7), string.upper(str))
return total, counter
