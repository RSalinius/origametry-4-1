include(joinpath(@__DIR__, "libA.jl"))
using Serialization
dat = deserialize(joinpath(@__DIR__, "..", "data", "fibre_curves_A_orbit_k7_s8.jls"))
S = dat.sols; n = length(S); println("n=", n)
# distancia al vecino mas cercano (muestra 300)
rng = MersenneTwister(1); idx = randperm(rng, n)[1:300]
md = [minimum(norm(S[i]-S[j])/(1+norm(S[j])) for j in 1:n if j != i) for i in idx]
for q in (1e-6,1e-4,1e-3,1e-2,1e-1); println("vecino < ", q, ": ", count(<(q), md), "/300"); end
println("min ", minimum(md))
nr = sort([norm(s) for s in S]); println("|x| mediana ", nr[n÷2], "  p90 ", nr[round(Int,0.9n)], " p99 ", nr[round(Int,0.99n)], " max ", nr[end])
