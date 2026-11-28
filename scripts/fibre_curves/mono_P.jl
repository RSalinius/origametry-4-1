# Witness set de C_P: monodromia en P con hiperplano fijo
include(joinpath(@__DIR__, "libA.jl"))
using Serialization
rng = MersenneTwister(8)
x0, P0 = construct(rng)
rngL = MersenneTwister(2024)
ell = randn(rngL, ComplexF64, 10)
Lex = sum(ell[i]*xs[i] for i in 1:10) - dot(ell, x0)   # ell.x = ell.x0 (sin conj)
Lex = sum(ell[i]*xs[i] for i in 1:10) - sum(ell .* x0)
Fh = System([Fex; Lex], variables=xs, parameters=Pp)
println("residuo inicial: ", norm(Fh(x0, P0), Inf))
t0 = time()
res = monodromy_solve(Fh, [x0], P0; max_loops_no_progress=20, show_progress=false, 
                      target_solutions_count=nothing)
println(res)
sols = solutions(res)
println("n witness = ", length(sols), "  tiempo ", time()-t0)
serialize(joinpath(@__DIR__, "..", "data", "fibre_curves_A_witness_P.jls"), (x0=x0, P0=P0, ell=ell, sols=sols))
