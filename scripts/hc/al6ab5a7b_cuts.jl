# Cortes normalizados de AL6ab5a7b: coefs(N,L) = coefs(P_g)
include(joinpath(@__DIR__, "hclib.jl"))

function polymul(A, B)
    R = Any[0 for _ in 1:(length(A)+length(B)-1)]
    for i in eachindex(A), j in eachindex(B); R[i+j-1] = R[i+j-1] + A[i]*B[j]; end
    R
end
polypow(A, e) = e == 0 ? Any[1] : reduce(polymul, fill(A, e))
# acción de g sobre vector P (9 coefs u^0..u^8); devuelve vector de 9
function act(G, Pv, gv)
    out = Any[0 for _ in 1:9]
    for k in 0:8
        if G == :Aff1
            lam, mu = gv
            t = polypow(Any[mu, lam], k)
        else
            a, b, g = gv
            t = polymul(polypow(Any[b, a], k), polypow(Any[1, g], 8-k))
        end
        for i in eachindex(t); out[i] = out[i] + Pv[k+1]*t[i]; end
    end
    out
end

const NAMES = Dict(:Aff1 => ["c","s","x0","y0","lam","mu"], :PGL2 => ["c","s","x0","y0","a","b","g"])

# fixed: Dict name => value
function build_cut(G, fixed::Dict{String,ComplexF64}, seed)
    Random.seed!(seed)
    names = NAMES[G]
    free = [n for n in names if !haskey(fixed, n)]
    vars = Dict{String,Any}()
    xs = HomotopyContinuation.ModelKit.Variable[]
    for n in free; v = HomotopyContinuation.ModelKit.Variable(Symbol(n)); vars[n] = v; push!(xs, v); end
    for (n, val) in fixed; vars[n] = val; end
    Ls = [HomotopyContinuation.ModelKit.Variable(Symbol("L$i")) for i in 1:5]
    @var P[1:9]
    gn = names[5:end]
    gv = [vars[n] for n in gn]
    Hs = coefs(vars["c"], vars["s"], vars["x0"], vars["y0"], Ls...)
    Pg = act(G, P, gv)
    F = System([Hs[i] - Pg[i] for i in 1:9]; variables=[xs; Ls], parameters=P)
    # punto inicial
    val0 = Dict{String,ComplexF64}(n => (haskey(fixed,n) ? fixed[n] : randn(ComplexF64)) for n in names)
    L0 = randn(ComplexF64, 5)
    H0 = coefs(val0["c"], val0["s"], val0["x0"], val0["y0"], L0...)
    gv0 = [val0[n] for n in gn]
    # matriz de la acción
    A = zeros(ComplexF64, 9, 9)
    for k in 1:9
        e = zeros(ComplexF64, 9); e[k] = 1
        A[:, k] = ComplexF64.(act(G, e, gv0))
    end
    P0 = A \ H0
    x0 = [[val0[n] for n in free]; L0]
    return F, x0, P0, P, free
end

function run_cut(G, label, fixed, seed; tmo=240.0, tt=true)
    F, x0, P0, P, free = build_cut(G, fixed, seed)
    r = norm(F(x0, P0))
    Jm = jacobian(F, x0, P0)
    sv = svdvals(Jm)
    rank_ok = sv[end]/sv[1] > 1e-9
    println("CUT $G $label seed=$seed free=$free resid=$r  Jsv_min/max=", sv[end]/sv[1]); flush(stdout)
    if !rank_ok
        println("RES $G | $label | seed=$seed | NONDOMINANT (jacobian singular at generic start)"); flush(stdout); return
    end
    res, t = run_mono(F, x0, P0, P; seed=seed, timeout=tmo)
    sols = solutions(res)
    n = length(sols)
    ct = nothing
    if tt && n > 0
        try; ct = verify_solution_completeness(F, res; show_progress=false); catch e; ct = "err: $(first(string(e),80))"; end
    end
    cr = try; certify(F, sols, P0); catch e; nothing; end
    nc = cr === nothing ? -1 : ndistinct_certified(cr)
    ngood = -1
    tag = replace(label, r"[ ,=\{\}]" => "_")
    if n <= 80 && n > 0
        ngood, nl = write_perms(joinpath(@__DIR__, "..", "data", "al6ab5a7b_hc_perms_$(G)_$(tag)_s$(seed).json"), res)
    end
    println("RES $G | $label | seed=$seed | deg=$n | ret=$(res.returncode) | t=$(round(t,digits=1)) | trace=$ct | certified_distinct=$nc | goodloops=$ngood"); flush(stdout)
end
ndistinct_certified(cr) = try; ndistinct_certified_(cr); catch; -1; end
ndistinct_certified_(cr) = length(HomotopyContinuation.distinct_certified_solution_intervals(cr))

C(x) = ComplexF64(x)
rc() = randn(ComplexF64)
function cutlist(seed)
    Random.seed!(1000+seed)
    return [
      (:Aff1, "c=0,s=s0",        Dict("c"=>C(0), "s"=>rc())),
      (:Aff1, "s=0,c=c0",        Dict("s"=>C(0), "c"=>rc())),
      (:Aff1, "c=c0,s=s0",       Dict("c"=>rc(), "s"=>rc())),
      (:Aff1, "c=s=s0",          (v = rc(); Dict("c"=>v, "s"=>v))),
      (:PGL2, "c=0,s=s0,y0=y00", Dict("c"=>C(0), "s"=>rc(), "y0"=>rc())),
      (:PGL2, "x0=0,c=0,s=s0",   Dict("x0"=>C(0), "c"=>C(0), "s"=>rc())),
      (:PGL2, "s=0,c=c0,x0=x00", Dict("s"=>C(0), "c"=>rc(), "x0"=>rc())),
    ]
end

if abspath(PROGRAM_FILE) == @__FILE__
    seed = parse(Int, get(ARGS, 1, "1"))
    idxs = length(ARGS) >= 2 ? parse.(Int, split(ARGS[2], ",")) : collect(1:7)
    tmo = parse(Float64, get(ARGS, 3, "240"))
    cl = cutlist(seed)
    for i in idxs
        G, label, fixed = cl[i]
        try
            run_cut(G, label, fixed, seed; tmo=tmo)
        catch e
            println("RES $G | $label | seed=$seed | ERROR $(first(string(e),200))"); flush(stdout)
        end
    end
end
