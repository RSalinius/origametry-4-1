# Censo exacto: ecuaciones de census_lib.jl sobre anillo de polinomios generico (GF(p)), saturacion via Groebner.jl
using Groebner, AbstractAlgebra, Random

sq(n) = n[1]^2 + n[2]^2
function refpt(n, P)
    s = sq(n); k = n[1]*P[1] + n[2]*P[2] + P[3]
    (s*P[1] - 2k*n[1], s*P[2] - 2k*n[2], s*P[3])
end
function refln(n, L)
    s = sq(n); mn = L[1]*n[1] + L[2]*n[2]
    (s*L[1] - 2mn*n[1], s*L[2] - 2mn*n[2], s*L[3] - 2mn)
end
inc(P, L) = P[1]*L[1] + P[2]*L[2] + P[3]*L[3]
cr(a, b) = (a[2]*b[3]-a[3]*b[2], a[3]*b[1]-a[1]*b[3], a[1]*b[2]-a[2]*b[1])

function eqs_for(t, d, n1, n2)
    nx, ny = (endswith(t,"b") ? (n2, n1) : (n1, n2))
    if t == "1"; return ([n1[1]*n2[1] + n1[2]*n2[2]], []) end
    if t[1]=='2' && t[2]!='0' && length(t)==2
        return ([d[1]*nx[1] + d[2]*nx[2]], []) end
    if t[1]=='3'; return ([d[1]*nx[1] + d[2]*nx[2] + 1], []) end
    if t[1]=='4'
        l = refln(nx, d[1:3]); return ([l[3]*ny[1]-l[1], l[3]*ny[2]-l[2]], []) end
    if t[1]=='5'; return ([inc(refpt(nx,(d[1],d[2],1)), (ny[1],ny[2],1))], []) end
    if t[1]=='6'; return ([inc(refpt(nx,(d[1],d[2],1)), d[3:5])], []) end
    if t[1]=='7'; return ([inc(refpt(nx,(d[1],d[2],1)), refln(ny, d[3:5]))], []) end
    if t=="8"
        A = refpt(n1,(d[1],d[2],1)); B = refpt(n2,(d[3],d[4],1))
        return ([A[1]*B[3]-B[1]*A[3], A[2]*B[3]-B[2]*A[3]], [A[1]*B[2]-A[2]*B[1]]) end
    if t=="9"
        A = refln(n1, d[1:3]); B = refln(n2, d[4:6])
        return ([A[1]*B[3]-A[3]*B[1], A[2]*B[3]-A[3]*B[2]], [A[1]*B[2]-A[2]*B[1]]) end
    if startswith(t,"10")
        q = cr((nx[1],nx[2],1), d[1:3]); r = refpt(ny, q)
        return ([inc(r, d[4:6])], []) end
    error(t)
end
function npar(t)
    t=="1" && return 0
    t[1]=='2' && length(t)==2 && return 2
    t[1]=='3' && return 2
    t[1]=='4' && return 3
    t[1]=='5' && return 2
    t[1]=='6' && return 5
    t[1]=='7' && return 5
    t=="8" && return 4
    t=="9" && return 6
    startswith(t,"10") && return 6
    error(t)
end

# datos enteros aleatorios (semilla) para una lista de tokens
function gendata(toks, seed)
    rng = MersenneTwister(seed)
    [rand(rng, [-1000000:-1; 1:1000000]) for _ in 1:sum(npar(t) for t in toks)]
end

# construye ecuaciones en el anillo R=(u1,v1,u2,v2,w) sobre K
function build_eqs(toks, vals, R)
    u1,v1,u2,v2,w = gens(R)
    K = base_ring(R)
    n1=(u1,v1); n2=(u2,v2)
    eqs = []; pos = 0
    for t in toks
        k = npar(t); d = [R(K(x)) for x in vals[pos+1:pos+k]]; pos += k
        e, vv = eqs_for(t, d, n1, n2); append!(eqs, e); append!(eqs, vv)
    end
    eqs
end
