# uso: julia export_exact.jl "<t1,t2,...>" seed outfile   (parametros enteros aleatorios)
include("census_lib.jl")
toks = String.(split(ARGS[1], ",")); seed = parse(Int, ARGS[2]); outf = ARGS[3]
rng = MersenneTwister(seed)
F, V, npa, _ = build(toks)
vals = [rand(rng, [-9:-1; 1:9]) for _ in 1:npa]
p0 = ComplexF64.(vals)
r = solve(F; target_parameters=p0, start_system=:total_degree, show_progress=false)
S = dedup(genuine(F, V, p0, solutions(r)))
@var u1 v1 u2 v2
open(outf, "w") do io
    println(io, "PARAMS ", join(vals, " "))
    for e in expressions(F)
        println(io, "EQ ", replace(string(subs(e, F.parameters => vals)), "^"=>"**"))
    end
    for x in S
        println(io, "SOL ", join(["$(real(z)) $(imag(z))" for z in x], " "))
    end
end
println(length(S))
