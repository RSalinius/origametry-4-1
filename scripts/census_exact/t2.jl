using Pkg; Pkg.activate(joinpath(@__DIR__, "env"))
include("count.jl")
toks = String.(split(ARGS[1], ","))
vals = gendata(toks, 1); p = 4611686018427387847
K = GF(p); R, (u1,v1,u2,v2,w) = polynomial_ring(K, ["u1","v1","u2","v2","w"])
eqs = build_eqs(toks, vals, R)
println(length(eqs), " degs ", [total_degree(e) for e in eqs])
h = (u1^2+v1^2)*(u2^2+v2^2)
G = groebner(Vector{typeof(one(R))}([eqs; one(R)-w*h*(u1-u2)]))
leads = [leadexp(g) for g in G]
println(length(G)); println(sort(leads))
for g in G; println(length(g), " ", total_degree(g), " ", collect(exponent_vectors(g))[1:min(4,length(g))]); end
println(typeof(G))
G2 = groebner(Vector{typeof(one(R))}([eqs; one(R)-w*h*(u1-u2)]), ordering=DegRevLex())
println([leadexp(g) for g in G2])
println([collect(exponent_vectors(g))[1] for g in G2])
