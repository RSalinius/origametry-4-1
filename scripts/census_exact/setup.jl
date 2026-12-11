using Pkg
Pkg.activate(joinpath(@__DIR__, "env"))
Pkg.add(["Groebner","AbstractAlgebra","DynamicPolynomials"])
using Groebner
println("ok ", pkgversion(Groebner))
