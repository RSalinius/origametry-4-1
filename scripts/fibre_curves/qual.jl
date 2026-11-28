include(joinpath(@__DIR__, "libA.jl"))
using Serialization
dat = deserialize(joinpath(@__DIR__, "..", "data", "fibre_curves_A_witness_P_k7.jls"))
S = dat.sols; println(length(S))
@var beta
Fl = System([Fex; xs[7] - beta], variables=xs, parameters=[Pp; beta])
p0 = [dat.P0; dat.x0[7]]
nrm = [norm(s) for s in S]
for q in (0.1,0.5,0.9,0.99,1.0); println(q, " ", sort(nrm)[max(1,round(Int,q*length(nrm)))]); end
# relative residual and Newton refinement
bad = 0; worst = 0.0
for s in S[1:min(end,1500)]
    r = newton(Fl, s, p0; tol=1e-12, max_iters=30)
    if !is_success(r); global bad += 1; continue; end
    global worst = max(worst, norm(r.x - s)/(1+norm(s)))
end
println("Newton fallidos ", bad, " cambio rel max ", worst)
