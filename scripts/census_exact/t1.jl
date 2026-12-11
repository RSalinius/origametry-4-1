using Pkg; Pkg.activate(joinpath(@__DIR__, "env"))
include("count.jl")
toks = String.(split(ARGS[1], ","))
vals = gendata(toks, 1)
p = 4611686018427387847  # primo ~2^62

t = @elapsed r = analyze(toks, vals, p, [1,2,-3,5])
println(t, " ", r[1][1], " ", r[1][2], " B=", r[2][1], " ", r[2][2])
