include("census_lib.jl")
for toks in (["3a","6b","7a","7a"],["3a","6b","5b","7a"])
    rng = MersenneTwister(1)
    F,V,npa,_ = build(toks); p0 = crand(rng,npa)
    r = solve(F; target_parameters=p0, start_system=:total_degree, show_progress=false)
    println(toks, " nonsing finite: ", length(solutions(r)), " all results: ", length(results(r)))
    for pr in results(r)
        x = solution(pr)
        println("  ", pr.return_code, " sing=", is_singular(pr), " fin=", is_finite(pr), " s1=", round(abs(x[1]^2+x[2]^2),sigdigits=3), " s2=", round(abs(x[3]^2+x[4]^2),sigdigits=3), " |F1-F2|=", round(abs(x[1]-x[3])+abs(x[2]-x[4]),sigdigits=3), " mult=", multiplicity(pr))
    end
end
