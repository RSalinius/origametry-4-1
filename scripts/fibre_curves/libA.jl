include(joinpath(@__DIR__, "modelA.jl"))
using Random
function hnum(theta)
    h = zeros(ComplexF64, 9)
    for (i, ex, c) in HTERMS
        t = ComplexF64(c)
        for k in 1:6; ex[k] > 0 && (t *= theta[k]^ex[k]); end
        h[i+1] += t
    end
    h
end
function pm(a, b)
    r = zeros(ComplexF64, length(a)+length(b)-1)
    for i in eachindex(a), j in eachindex(b); r[i+j-1] += a[i]*b[j]; end
    r
end
pp(p, k) = (r = ComplexF64[1]; for _ in 1:k; r = pm(r, p); end; r)
# construye (x0,P) a partir de theta,b,c,d aleatorios
function construct(rng)
    th_ = randn(rng, ComplexF64, 6); b, c, d = randn(rng, ComplexF64, 3)
    h = hnum(th_)
    Pt = zeros(ComplexF64, 9)
    for i in 0:8
        t = pm(pp([-b, d], i), pp([1.0+0im, -c], 8-i))
        Pt .+= h[i+1] .* t
    end
    P = Pt[1:8] ./ Pt[9]
    n = zeros(ComplexF64, 9)
    for j in 0:8
        t = pm(pp([b, 1.0+0im], j), pp([d, c], 8-j))
        n .+= (j < 8 ? P[j+1] : 1) .* t
    end
    i0 = argmax(abs.(n)); k = h[i0]/n[i0]
    x0 = [th_; b; c; d; k]
    x0, P
end
F = System(Fex, variables=xs, parameters=Pp)
