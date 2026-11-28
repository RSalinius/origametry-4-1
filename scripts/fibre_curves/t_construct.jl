include(joinpath(@__DIR__, "libA.jl"))
for seed in 1:12
    rng = MersenneTwister(seed)
    x0, P = construct(rng)
    r = norm(F(x0, P), Inf)
    s = svdvals(jacobian(F, x0, P)); 
    println(seed, " res=", r, " maxP=", maximum(abs.(P)), " |x|max=", maximum(abs.(x0)), " cond=", s[1]/s[end])
end
