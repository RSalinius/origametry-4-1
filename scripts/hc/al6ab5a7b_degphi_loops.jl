# permutaciones de monodromia completas (recuperando caminos fallidos con lazos perturbados)
include(joinpath(@__DIR__, "hclib.jl"))
seed = 1
@var c s x0 y0 Lt[1:5] w P[1:9]
Random.seed!(seed)
a = randn(ComplexF64, 6)
F = System([coefs(c,s,x0,y0,Lt...) - w*P; sum(a[1:5] .* Lt) + a[6]*w - 1];
           variables=[c,s,x0,y0,Lt...,w], parameters=P)
z = randn(ComplexF64, 9)
P0 = coefs(z...)
d = readlines(joinpath(@__DIR__, "..", "data", "al6ab5a7b_degphi_proj_fiber_seed1.txt"))
fib = Vector{Vector{ComplexF64}}()
for l in d
    v = parse.(Float64, split(l)); push!(fib, [complex(v[2i-1], v[2i]) for i in 1:10])
end
n = length(fib)
topt = TrackerOptions(parameters=:conservative, max_steps=20000)
# refinar
fib = [HomotopyContinuation.newton(F, x, P0).x for x in [f for f in fib]] |> collect
function match(x)
    best = 0; bd = Inf; second = Inf
    for (j, f) in enumerate(fib)
        dd = norm(x - f)/(1 + norm(f))
        if dd < bd; second = bd; bd = dd; best = j; elseif dd < second; second = dd; end
    end
    (bd < 1e-6 && second > 100*bd) ? best : 0
end
function track_loop(verts)
    cur = collect(1:n); pts = [copy(f) for f in fib]
    for k in 1:length(verts)-1
        r = solve(F, pts; start_parameters=verts[k], target_parameters=verts[k+1], tracker_options=topt, show_progress=false, threading=true)
        # path_results en el orden de pts
        newpts = Vector{Vector{ComplexF64}}(undef, 0); newcur = Int[]
        for pr in path_results(r)
            if is_success(pr)
                push!(newpts, pr.solution); push!(newcur, cur[pr.path_number])
            end
        end
        cur = newcur; pts = newpts
    end
    img = zeros(Int, n)
    for (i, x) in zip(cur, pts); img[i] = match(x); end
    img
end
nloops = parse(Int, get(ARGS, 1, "8"))
perms = Vector{Vector{Int}}()
Random.seed!(777)
tries = 0
while length(perms) < nloops && tries < 60*nloops
    global tries += 1
    A = randn(ComplexF64, 9); B = randn(ComplexF64, 9)
    img = zeros(Int, n)
    for rep in 1:25
        eps = rep == 1 ? 0.0 : 10.0^(-1 - rep/8)
        vs = [P0, A + eps*randn(ComplexF64, 9), B + eps*randn(ComplexF64, 9), P0]
        im = track_loop(vs)
        for i in 1:n; img[i] == 0 && im[i] != 0 && (img[i] = im[i]); end
        all(img .> 0) && break
    end
    ok = all(img .> 0) && length(unique(img)) == n
    println("loop try $tries: filled=", count(>(0), img), " bijective=", ok, " fixed pts=", count(i -> img[i]==i, 1:n)); flush(stdout)
    ok && push!(perms, img .- 1)
end
open(joinpath(@__DIR__, "..", "data", "al6ab5a7b_degphi_perms.json"), "w") do io
    println(io, "{\"n\": ", n, ", \"perms\": [")
    for (k, p) in enumerate(perms); println(io, "[", join(p, ","), "]", k < length(perms) ? "," : ""); end
    println(io, "]}")
end
println("DONE perms=", length(perms))
