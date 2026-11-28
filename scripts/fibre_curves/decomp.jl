# Descomposicion de C_P: monodromia moviendo el hiperplano (P fijo) + trace test
include(joinpath(@__DIR__, "libA.jl"))
using Serialization
dat = deserialize(joinpath(@__DIR__, "..", "data", "fibre_curves_A_witness_P.jls"))
x0, P0, ell, W = dat.x0, dat.P0, dat.ell, dat.sols
d = length(W)
println("grado (witness) = ", d)
@var ell_[1:10] cpar
Fl = System([Fex; sum(ell_[i]*xs[i] for i in 1:10) - cpar], variables=xs, parameters=[Pp; ell_; cpar])
c0 = sum(ell .* x0)
p0 = [P0; ell; c0]
function match(pts, ref; tol=1e-6)
    perm = zeros(Int, length(pts))
    for (i, p) in enumerate(pts)
        dists = [norm(p - q)/(1+norm(q)) for q in ref]
        j = argmin(dists)
        dists[j] < tol || return nothing
        perm[i] = j
    end
    length(unique(perm)) == length(pts) ? perm : nothing
end
function track_to(sols, pa, pb)
    r = solve(Fl, sols; start_parameters=pa, target_parameters=pb, show_progress=false)
    ok = [is_success(x) for x in r.path_results]
    all(ok) || return nothing
    solutions(r)
end
rng = MersenneTwister(77)
parent = collect(1:d)
find(i) = (while parent[i] != i; parent[i] = parent[parent[i]]; i = parent[i]; end; i)
function unite(a, b); ra, rb = find(a), find(b); ra != rb && (parent[ra] = rb); end
nfail = 0; nloops = 0; lastmerge = 0
function ncomp(); length(unique(find(i) for i in 1:d)); end
for it in 1:300
    global nfail, nloops, lastmerge
    q1 = [P0; ell + 0.7*randn(rng, ComplexF64, 10); c0 + randn(rng, ComplexF64)]
    q2 = [P0; ell + 0.7*randn(rng, ComplexF64, 10); c0 + randn(rng, ComplexF64)]
    s1 = track_to(W, p0, q1); s1 === nothing && (nfail += 1; continue)
    s2 = track_to(s1, q1, q2); s2 === nothing && (nfail += 1; continue)
    s3 = track_to(s2, q2, p0); s3 === nothing && (nfail += 1; continue)
    perm = match(s3, W); perm === nothing && (nfail += 1; continue)
    nloops += 1
    before = ncomp()
    for i in 1:d; unite(i, perm[i]); end
    ncomp() < before && (lastmerge = nloops)
    println("lazo ", nloops, " componentes=", ncomp(), " fallos=", nfail); flush(stdout)
    nloops - lastmerge >= 25 && break
end
comps = Dict{Int,Vector{Int}}()
for i in 1:d; push!(get!(comps, find(i), Int[]), i); end
orb = sort(collect(values(comps)), by=length)
println("orbitas (tamanos): ", [length(o) for o in orb])
# trace test
rr = randn(rng, ComplexF64, 10)
function sumtrace(idx, delta)
    pb = [P0; ell; c0 + delta]
    s = track_to(W, p0, pb)
    s === nothing && return nothing
    sum(dot(rr, s[i]) for i in idx)  # dot conj en 1er arg; usar rr no conj -> sum(rr .* s)
end
trace_res = []
for o in orb
    ds = (0.3, 0.3im)
    vals = []
    for dl in (-dl_ for dl_ in ds)
    end
    f(delta) = (pb = [P0; ell; c0 + delta]; s = track_to(W, p0, pb); s === nothing ? NaN : sum(sum(rr .* s[i]) for i in o))
    t0 = f(0.0); tp = f(0.3+0.1im); tm = f(-0.3-0.1im)
    tr = abs(tp + tm - 2*t0)/(1+abs(t0))
    println("orbita de tamano ", length(o), ": defecto de traza = ", tr)
    push!(trace_res, (length(o), tr))
end
serialize(joinpath(@__DIR__, "..", "data", "fibre_curves_A_decomp.jls"), (orbits=orb, trace=trace_res))
