using HomotopyContinuation, LinearAlgebra
include(joinpath(@__DIR__, "hterms_A.jl"))
@var th[1:6] bb cc dd kap Pp[0:7]
xs = [th; bb; cc; dd; kap]
hco = [Expression(0) for _ in 1:9]
for (i, ex, c) in HTERMS
    t = Expression(c)
    for k in 1:6
        ex[k] > 0 && (t = t * th[k]^ex[k])
    end
    hco[i+1] += t
end
function pmul(a, b)
    r = [Expression(0) for _ in 1:(length(a)+length(b)-1)]
    for i in eachindex(a), j in eachindex(b); r[i+j-1] += a[i]*b[j]; end
    r
end
function ppow(p, k)
    r = [Expression(1)]
    for _ in 1:k; r = pmul(r, p); end
    r
end
nco = [Expression(0) for _ in 1:9]
for j in 0:8
    t = pmul(ppow([bb, Expression(1)], j), ppow([dd, cc], 8-j))
    Pj = j < 8 ? Pp[j+1] : Expression(1)
    for i in eachindex(t); nco[i] += Pj*t[i]; end
end
Fex = [expand(hco[i] - kap*nco[i]) for i in 1:9]
