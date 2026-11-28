include(joinpath(@__DIR__, "modelA.jl"))
F = System(Fex, variables=xs, parameters=Pp)
L = readlines(joinpath(@__DIR__, "..", "data", "fibre_curves_A_validation.txt"))
pv(l) = parse.(Float64, split(l))
for k in 0:1
    x = pv(L[3k+1]); p = pv(L[3k+2]); fpy = pv(L[3k+3])
    fj = F(x, p)
    println("punto ", k+1, ": max|F_jl - F_py| / max|F_py| = ", maximum(abs.(fj - fpy)) / max(1.0, maximum(abs.(fpy))))
    J = jacobian(F, x, p)
    println("  svals/smax = ", svdvals(J) ./ maximum(svdvals(J)), " rank=", rank(J, rtol=1e-9))
end
