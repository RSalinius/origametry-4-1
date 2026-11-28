# deg Phi con L proyectivizado: L = Lt / w, carta aleatoria a.(Lt,w)=1
include(joinpath(@__DIR__, "hclib.jl"))
seed = parse(Int, get(ARGS, 1, "1"))
tmo = parse(Float64, get(ARGS, 2, "600"))
@var c s x0 y0 Lt[1:5] w P[1:9]
Random.seed!(seed)
a = randn(ComplexF64, 6)
F = System([coefs(c,s,x0,y0,Lt...) - w*P; sum(a[1:5] .* Lt) + a[6]*w - 1];
           variables=[c,s,x0,y0,Lt...,w], parameters=P)
z = randn(ComplexF64, 9)
ww = 1/(sum(a[1:5] .* z[5:9]) + a[6])
xs = [z[1:4]; z[5:9]*ww; ww]
P0 = coefs(z...)
println("residual: ", norm(F(xs, P0)))
res, t = run_mono(F, xs, P0, P; seed=seed, timeout=tmo)
sols = solutions(res)
println("RESULT seed=$seed: nsols=", length(sols), " retcode=", res.returncode, " time=", round(t,digits=1)); flush(stdout)
ng, nl = write_perms(joinpath(@__DIR__, "..", "data", "al6ab5a7b_degphi_proj_perms_seed$(seed).json"), res)
println("perms good loops=", ng, " of ", nl); flush(stdout)
open(joinpath(@__DIR__, "..", "data", "al6ab5a7b_degphi_proj_fiber_seed$(seed).txt"), "w") do io
    for s_ in sols; println(io, join([string(real(q), " ", imag(q)) for q in s_], " ")); end
end
ws = [abs(s_[10]) for s_ in sols]
println("min |w| = ", minimum(ws), " max|w|=", maximum(ws))
flush(stdout)
if get(ENV, "TT", "1") == "1"
    ct = verify_solution_completeness(F, res; show_progress=false)
    println("trace test: ", ct); flush(stdout)
end
cr = certify(F, sols, P0)
println("certify: ", cr)
