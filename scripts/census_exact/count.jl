include("exlib.jl")

# orden degrevlex sobre vectores de exponentes
function drl_gt(a, b)
    sa = sum(a); sb = sum(b)
    sa != sb && return sa > sb
    for i in length(a):-1:1
        a[i] != b[i] && return a[i] < b[i]
    end
    false
end
function leadexp(f)
    best = nothing
    for e in exponent_vectors(f)
        (best === nothing || drl_gt(e, best)) && (best = e)
    end
    best
end
# base estandar (monomios no divisibles por ningun lider); devuelve nothing si infinita
function stdmons(leads, nv)
    # finitud: potencia pura de cada variable
    for i in 1:nv
        any(l -> l[i] > 0 && all(j -> j == i || l[j] == 0, 1:nv), leads) || return nothing
    end
    bound = [minimum(l[i] for l in leads if l[i] > 0 && all(j -> j == i || l[j] == 0, 1:nv)) for i in 1:nv]
    out = Vector{Vector{Int}}()
    function rec(i, cur)
        if i > nv
            any(l -> all(l .<= cur), leads) || push!(out, copy(cur))
            return
        end
        for k in 0:bound[i]-1
            cur[i] = k; rec(i+1, cur)
        end
        cur[i] = 0
    end
    rec(1, zeros(Int, nv))
    out
end

# min poly de t sobre F_p via Krylov de 1 en el cociente. devuelve (D, coefs ascendentes monic) o (D,nothing)
function minpoly_t(G, R, tpoly, std, p)
    K = base_ring(R); nv = 5
    idx = Dict(m => i for (i, m) in enumerate(std))
    D = length(std)
    function vec(f)
        v = zeros(UInt128, D)  # coef mod p
        for (c, e) in zip(coefficients(f), exponent_vectors(f))
            v[idx[e]] = UInt128(c.d)
        end
        v
    end
    pp = UInt128(p)
    # Krylov: vecs[k] = NF(t^k)
    cur = one(R); rows = Vector{Vector{UInt128}}(); comb = Vector{Vector{UInt128}}()  # reducidos y su expresion en t^k
    mulm(a, b) = UInt128((BigInt(a) * BigInt(b)) % p)
    invm(a) = UInt128(BigInt(invmod(BigInt(a), BigInt(p))))
    piv = Int[]
    for k in 0:D
        v = vec(cur); c = zeros(UInt128, D+2); c[k+1] = 1
        for (r, cc, pv) in zip(rows, comb, piv)
            f = v[pv]
            if f != 0
                for j in 1:D; v[j] = (v[j] + pp - mulm(f, r[j])) % pp; end
                for j in 1:D+2; c[j] = (c[j] + pp - mulm(f, cc[j])) % pp; end
            end
        end
        pv = findfirst(!iszero, v)
        if pv === nothing
            # dependencia: c es polinomio en t con grado k, monic (c[k+1]=1)
            return (D, [BigInt(x) for x in c[1:k+1]])
        end
        iv = invm(v[pv])
        v = [mulm(iv, x) for x in v]; c = [mulm(iv, x) for x in c]
        push!(rows, v); push!(comb, c); push!(piv, pv)
        cur = normalform(G, t_mul(cur, tpoly), ordering=DegRevLex())
    end
    (D, nothing)
end
t_mul(a, b) = a * b

function gb_count(polys, R, tpoly, p)
    G = groebner(Vector{typeof(one(R))}(polys), ordering=DegRevLex())
    leads = [leadexp(g) for g in G]
    any(l -> all(iszero, l), leads) && return (0, 0, BigInt[])
    std = stdmons(leads, 5)
    std === nothing && return (:posdim, nothing, nothing)
    D = length(std)
    D == 0 && return (0, 0, BigInt[])
    d, mp = minpoly_t(G, R, tpoly, std, p)
    (D, d, mp)
end

# analiza un sistema: devuelve (DA, mpA, DB, mpB)
function analyze(toks, vals, p, cvec)
    K = GF(p); R, (u1,v1,u2,v2,w) = polynomial_ring(K, ["u1","v1","u2","v2","w"])
    eqs = build_eqs(toks, vals, R)
    h = (u1^2+v1^2)*(u2^2+v2^2)
    g1 = u1-u2; g2 = v1-v2
    tp = cvec[1]*u1 + cvec[2]*v1 + cvec[3]*u2 + cvec[4]*v2
    A = gb_count([eqs; one(R) - w*h*g1], R, tp, p)
    B = gb_count([eqs; g1; one(R) - w*h*g2], R, tp, p)
    (A, B)
end
