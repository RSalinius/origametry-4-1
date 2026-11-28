# AL6ab5a7a corte s=0, beta=0: H(u)=P(lam u+mu). Monodromia sobre parametros a0..a7.
using HomotopyContinuation, LinearAlgebra, Random
include(joinpath(@__DIR__, "..", "data", "al6ab5a7a_affine_eqs.jl"))
include(joinpath(@__DIR__, "hclib.jl"))   # carga coefs.jl (5b) pero no se usa; run_mono/write_perms

@var c x0 y0 al ga p q lam mu
@var a[0:7]
vars = [c, x0, y0, al, ga, p, q, lam, mu]
F = System(affine_eqs(c, x0, y0, al, ga, p, q, lam, mu, a...); variables=vars, parameters=collect(a))

function check()
    L = readlines(joinpath(@__DIR__, "..", "data", "al6ab5a7a_affine_tests.txt"))
    for i in 1:2:length(L)
        pt = parse.(Float64, split(L[i])); w = parse.(Float64, split(L[i+1]))
        v = F(pt[1:9], pt[10:17])
        println("check maxdiff = ", maximum(abs.(v .- w) ./ max.(abs.(w), 1.0)))
    end
end

function known()
    L = readlines(joinpath(@__DIR__, "..", "data", "al6ab5a7a_affine_known.txt"))
    return ComplexF64.(parse.(Float64, split(L[1]))), ComplexF64.(parse.(Float64, split(L[2])))
end

if abspath(PROGRAM_FILE) == @__FILE__
    seed = parse(Int, get(ARGS, 1, "1")); tmo = parse(Float64, get(ARGS, 2, "600"))
    check()
    x, P0 = known()
    println("resid known = ", norm(F(x, P0)))
    # re-randomizar parametro de partida: solucion de partida con parametros genericos complejos
    Random.seed!(seed)
    x = randn(ComplexF64, 9); x[8] = x[8]; 
    # construir P0 genérico a partir de x: a = coef de H((v-mu)/lam)
    # resolver para a lineal: F(x,P) es afin en P -> P0 por minimos cuadrados
    Z = zeros(ComplexF64, 8); b0 = F(x, Z)
    A = zeros(ComplexF64, 9, 8)
    for j in 1:8; e = zeros(ComplexF64, 8); e[j] = 1; A[:, j] = F(x, e) .- b0; end
    # F = H - Pcoefs(P) ; mon. cond: F lineal en P pero 9 ecs, 8 params => hace falta eq lider: alpha ya libre
    x[4] = x[8]^8 / x[1]      # al = lam^8/c  (coef lider monico)
    b0 = F(x, Z); for j in 1:8; e = zeros(ComplexF64, 8); e[j] = 1; A[:, j] = F(x, e) .- b0; end
    P0 = -(A \ b0)
    println("resid start = ", norm(F(x, P0)), "  jac sv min/max = ", (sv = svdvals(jacobian(F, x, P0)); sv[end]/sv[1]))
    res, t = run_mono(F, x, P0, collect(a); seed=seed, timeout=tmo)
    sols = solutions(res)
    println("RES seed=$seed deg=$(length(sols)) ret=$(res.returncode) t=$(round(t,digits=1))"); flush(stdout)
    cr = try; certify(F, sols, P0); catch e; println("certify err ", e); nothing; end
    if cr !== nothing
        println("CERT ndistinct_certified=", ndistinct_certified(cr), " ncertified=", ncertified(cr)); flush(stdout)
    end
    if length(sols) <= 2000
        good, nl = write_perms(joinpath(@__DIR__, "..", "data", "al6ab5a7a_affine_perms_seed$(seed).json"), res)
        println("PERMS good loops = $good / $nl"); flush(stdout)
    end
    open(joinpath(@__DIR__, "..", "data", "al6ab5a7a_affine_count_seed$(seed).txt"), "w") do io
        println(io, "seed=$seed deg=$(length(sols)) ret=$(res.returncode) t=$(round(t,digits=1)) certified=$(cr === nothing ? -1 : ndistinct_certified(cr))")
    end
    if get(ENV, "TRACE", "0") == "1"
        tt = try; verify_solution_completeness(F, res; show_progress=false); catch e; "err: " * first(string(e), 100); end
        println("TRACE seed=$seed => ", tt); flush(stdout)
    end
end
