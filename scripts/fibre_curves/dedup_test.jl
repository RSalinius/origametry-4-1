include(joinpath(@__DIR__, "libA.jl"))
using Serialization
dat = deserialize(joinpath(@__DIR__, "..", "data", "fibre_curves_A_witness_P_k7.jls"))
S = dat.sols
println(length(S))
n = length(S)
# distancia minima de cada punto a otro
mind = [minimum(norm(S[i]-S[j])/(1+norm(S[j])) for j in 1:n if j != i) for i in 1:n]
for q in (1e-12,1e-10,1e-8,1e-7,1e-6,1e-5,1e-4,1e-3,1e-2)
    println(q, " ", count(<(q), mind))
end
println(sort(mind)[1:10])
# residuos
r = [norm(F(s, dat.P0), Inf) for s in S]; println("res max ", maximum(r))
println("max |x| ", maximum(norm.(S)))
