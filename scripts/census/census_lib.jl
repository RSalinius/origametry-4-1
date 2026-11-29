using HomotopyContinuation, LinearAlgebra, Random
import HomotopyContinuation: Variable

# n=(u,v); P homogeneo (X,Y,W); L=(a,b,c)
sq(n) = n[1]^2 + n[2]^2
function refpt(n, P)
    s = sq(n); k = n[1]*P[1] + n[2]*P[2] + P[3]
    (s*P[1] - 2k*n[1], s*P[2] - 2k*n[2], s*P[3])
end
function refln(n, L)
    s = sq(n); mn = L[1]*n[1] + L[2]*n[2]
    (s*L[1] - 2mn*n[1], s*L[2] - 2mn*n[2], s*L[3] - 2mn)
end
inc(P, L) = P[1]*L[1] + P[2]*L[2] + P[3]*L[3]
cr(a, b) = (a[2]*b[3]-a[3]*b[2], a[3]*b[1]-a[1]*b[3], a[1]*b[2]-a[2]*b[1])

function eqs_for(t, d, n1, n2)
    # devuelve (eqs, validators)
    nx, ny = (endswith(t,"b") ? (n2, n1) : (n1, n2))
    if t == "1"; return ([n1[1]*n2[1] + n1[2]*n2[2]], []) end
    if t[1]=='2' && t[2]!='0' && length(t)==2
        return ([d[1]*nx[1] + d[2]*nx[2]], []) end
    if t[1]=='3'; return ([d[1]*nx[1] + d[2]*nx[2] + 1], []) end
    if t[1]=='4'
        l = refln(nx, d[1:3]); return ([l[3]*ny[1]-l[1], l[3]*ny[2]-l[2]], []) end
    if t[1]=='5'; return ([inc(refpt(nx,(d[1],d[2],1)), (ny[1],ny[2],1))], []) end
    if t[1]=='6'; return ([inc(refpt(nx,(d[1],d[2],1)), d[3:5])], []) end
    if t[1]=='7'; return ([inc(refpt(nx,(d[1],d[2],1)), refln(ny, d[3:5]))], []) end
    if t=="8"
        A = refpt(n1,(d[1],d[2],1)); B = refpt(n2,(d[3],d[4],1))
        return ([A[1]*B[3]-B[1]*A[3], A[2]*B[3]-B[2]*A[3]], [A[1]*B[2]-A[2]*B[1]]) end
    if t=="9"
        A = refln(n1, d[1:3]); B = refln(n2, d[4:6])
        return ([A[1]*B[3]-A[3]*B[1], A[2]*B[3]-A[3]*B[2]], [A[1]*B[2]-A[2]*B[1]]) end
    if startswith(t,"10")
        q = cr((nx[1],nx[2],1), d[1:3]); r = refpt(ny, q)
        return ([inc(r, d[4:6])], []) end
    error(t)
end
# nº de parametros de datos por alineamiento
function npar(t)
    t=="1" && return 0
    t[1]=='2' && length(t)==2 && return 3
    t[1]=='3' && return 2
    t[1]=='4' && return 3
    t[1]=='5' && return 2
    t[1]=='6' && return 5
    t[1]=='7' && return 5
    t=="8" && return 4
    t=="9" && return 6
    startswith(t,"10") && return 6
    error(t)
end
# AL2: solo (a,b) usados pero conservamos 3 numeros? usamos 2
function build(toks)
    @var u1 v1 u2 v2
    n1=(u1,v1); n2=(u2,v2)
    np = [t[1]=='2' && length(t)==2 ? 2 : npar(t) for t in toks]
    P = variables(:p, 1:sum(np))
    eqs = Expression[]; vals = Expression[]
    pos = 0
    for (t,k) in zip(toks,np)
        d = P[pos+1:pos+k]; pos += k
        e, v = eqs_for(t, d, n1, n2)
        append!(eqs, e); append!(vals, v)
    end
    F = System(eqs; variables=[u1,v1,u2,v2], parameters=P)
    V = isempty(vals) ? nothing : System(vals; variables=[u1,v1,u2,v2], parameters=P)
    (F, V, sum(np), eqs)
end

function genuine(F, V, p0, sols; tol=1e-6)
    out = Vector{Vector{ComplexF64}}()
    for x in sols
        u1,v1,u2,v2 = x
        s1 = abs(u1^2+v1^2); s2 = abs(u2^2+v2^2)
        (s1 < tol || s2 < tol) && continue
        norm(x) > 1e5 && continue
        (abs(u1-u2)+abs(v1-v2) < 1e-7) && continue
        if V !== nothing
            val = V(x, p0); sc = (1+norm(x))^4
            maximum(abs.(val))/sc > 1e-7 && continue
        end
        push!(out, x)
    end
    out
end

function dedup(sols; tol=1e-7)
    out = Vector{Vector{ComplexF64}}()
    for x in sols
        any(norm(x-y) < tol*(1+norm(x)) for y in out) || push!(out, x)
    end
    out
end

function match_perm(S, E; tol=1e-6)
    N = length(S); perm = zeros(Int, N)
    for i in 1:N
        e = E[i]; e === nothing && return nothing
        j = argmin([norm(e - s) for s in S])
        norm(e - S[j]) < tol*(1+norm(e)) || return nothing
        perm[i] = j
    end
    length(unique(perm)) == N ? perm : nothing
end

function track_all(F, p_from, p_to, S)
    H = ParameterHomotopy(F; start_parameters=p_from, target_parameters=p_to)
    T = Tracker(H)
    [ (r = track(T, x, 1.0, 0.0); is_success(r) ? solution(r) : nothing) for x in S ]
end

function orbits_from(perms, N)
    par = collect(1:N)
    find(i) = (while par[i]!=i; par[i]=par[par[i]]; i=par[i]; end; i)
    for p in perms, i in 1:N
        a=find(i); b=find(p[i]); a!=b && (par[a]=b)
    end
    g = Dict{Int,Vector{Int}}()
    for i in 1:N; push!(get!(g, find(i), Int[]), i); end
    sort([length(v) for v in values(g)], rev=true)
end

crand(rng, n) = [randn(rng, ComplexF64) for _ in 1:n]

# devuelve Dict con N, orbitas, ...
function analyze(toks; seed=1, nloops=12, maxtries=40)
    rng = MersenneTwister(seed)
    F, V, npa, _ = build(toks)
    p0 = crand(rng, npa)
    r = solve(F; target_parameters=p0, start_system=:total_degree, show_progress=false)
    S = genuine(F, V, p0, solutions(r))
    S = dedup(S)
    N = length(S)
    res = Dict{String,Any}("N"=>N, "nsolall"=>length(solutions(r)))
    N == 0 && (res["orbits"]=Int[]; res["d"]=0; return res)
    perms = Vector{Vector{Int}}(); tries = 0; hist = Int[]
    while length(perms) < nloops && tries < maxtries
        tries += 1
        p1 = crand(rng, npa); p2 = crand(rng, npa)
        E1 = track_all(F, p0, p1, S); any(isnothing, E1) && continue
        E2 = track_all(F, p1, p2, E1); any(isnothing, E2) && continue
        E3 = track_all(F, p2, p0, E2); any(isnothing, E3) && continue
        pm = match_perm(S, E3); pm === nothing && continue
        push!(perms, pm)
        push!(hist, maximum(orbits_from(perms, N)))
    end
    orb = orbits_from(perms, N)
    res["orbits"] = orb; res["d"] = maximum(orb); res["nloops"]=length(perms); res["tries"]=tries
    res["hist"]=hist
    res
end
