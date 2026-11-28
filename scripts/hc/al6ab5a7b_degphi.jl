include(joinpath(@__DIR__, "hclib.jl"))
seed = parse(Int, get(ARGS, 1, "1"))
tmo = parse(Float64, get(ARGS, 2, "600"))
@var x[1:9] P[1:9]
F = System(coefs(x...) - P; variables=x, parameters=P)
Random.seed!(seed)
x0 = randn(ComplexF64, 9)
P0 = coefs(x0...)
res, t = run_mono(F, x0, P0, P; seed=seed, timeout=tmo)
sols = solutions(res)
println("RESULT seed=$seed: nsols=", length(sols), " retcode=", res.returncode, " time=", round(t,digits=1)); flush(stdout)
ng, nl = write_perms(joinpath(@__DIR__, "..", "data", "al6ab5a7b_degphi_perms_seed$(seed).json"), res)
println("perms good loops=", ng, " of ", nl)
# fibra para simetrias
open(joinpath(@__DIR__, "..", "data", "al6ab5a7b_degphi_fiber_seed$(seed).txt"), "w") do io
    for s in sols; println(io, join([string(real(z), " ", imag(z)) for z in s], " ")); end
end
try
    ct = verify_solution_completeness(F, res; show_progress=false)
    println("trace test: ", ct)
catch e
    println("trace test error: ", e)
end
flush(stdout)
try
    cr = certify(F, sols, P0)
    println("certify: ", cr)
catch e
    println("certify error: ", e)
end
