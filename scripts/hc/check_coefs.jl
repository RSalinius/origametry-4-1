include(joinpath(@__DIR__, "coefs.jl"))
L = readlines(joinpath(@__DIR__, "coefs_tests.txt"))
for i in 1:2:length(L)
    pt = parse.(Float64, split(L[i])); w = parse.(Float64, split(L[i+1]))
    v = coefs(pt...)
    println("rel diff = ", maximum(abs.(v .- w) ./ max.(abs.(w), 1.0)))
end
