# cuenta soluciones finitas SINGULARES con s1,s2 no nulos y F_a != F_b (posibles genuinas perdidas)
include("census_lib.jl")
k = parse(Int, ARGS[1]); K = parse(Int, ARGS[2])
txt = read(joinpath(@__DIR__, "combos.json"), String)
items = [(m.captures[1], split(replace(m.captures[2], "\""=>""), ","), m.captures[3]=="true") for m in eachmatch(r"\"name\": \"([^\"]+)\", \"toks\": \[([^\]]*)\], \"sep\": (true|false)", txt)]
out = open(joinpath(@__DIR__, "..", "data", "census_sing_$(k).txt"), "w")
idx = 0
for (nm, toks0, sep) in items
    global idx += 1
    sep && continue
    (idx % K) == k || continue
    toks = String[strip(t) for t in toks0]
    rng = MersenneTwister(7)
    F, V, npa, _ = build(toks); p0 = crand(rng, npa)
    r = solve(F; target_parameters=p0, start_system=:total_degree, show_progress=false)
    nsing = 0; nfail = 0; nbad=0
    for pr in results(r)
        x = solution(pr)
        if !(is_success(pr)) || !is_finite(pr)
            is_at_infinity(pr) || (nfail += 1); continue
        end
        if is_singular(pr)
            s1 = abs(x[1]^2+x[2]^2); s2 = abs(x[3]^2+x[4]^2)
            if s1 > 1e-6 && s2 > 1e-6 && abs(x[1]-x[3])+abs(x[2]-x[4]) > 1e-6 && norm(x) < 1e5
                if V !== nothing && maximum(abs.(V(x,p0)))/(1+norm(x))^4 > 1e-7; nbad+=1; continue; end
                nsing += 1
            end
        end
    end
    println(out, nm, " ", join(toks,","), " singular_genuine=", nsing, " failed=", nfail, " valid_rejected=", nbad); flush(out)
end
close(out)
