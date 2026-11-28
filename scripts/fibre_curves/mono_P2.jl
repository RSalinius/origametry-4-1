# Witness set de C_P por monodromia propia en P (con progreso), hiperplano fijo
include(joinpath(@__DIR__, "libA.jl"))
using Serialization
function Polynomials_roots(c)
    n = length(c)-1
    C = zeros(ComplexF64, n, n)
    for i in 1:n-1; C[i+1,i] = 1; end
    for i in 1:n; C[i,n] = -c[i]/c[n+1]; end
    eigvals(C)
end
rng = MersenneTwister(8)
x0, P0 = construct(rng)
rngL = MersenneTwister(2024)
KCOORD = parse(Int, get(ENV, "KCOORD", "0"))
ell = KCOORD == 0 ? randn(rngL, ComplexF64, 10) : [i == KCOORD ? 1.0+0im : 0.0im for i in 1:10]
c0 = sum(ell .* x0)
Lex = sum(ell[i]*xs[i] for i in 1:10) - c0
if KCOORD == -1   # hiperplano m_1 = mu : (d r1 - b) - mu (1 - c r1) = 0, r1 = raiz de P fija (aprox: raiz del P0 inicial)
    pc = [P0; 1.0+0im]  # coef ascendentes
    rts = Polynomials_roots(pc)
    r1 = rts[1]
    mu = (x0[9]*r1 - x0[7])/(1 - x0[8]*r1)
    Lex = (dd*r1 - bb) - mu*(1 - cc*r1)
    println("r1=", r1, " mu=", mu)
end
Fh = System([Fex; Lex], variables=xs, parameters=Pp)
S = [x0]
function addnew!(S, new; tol=1e-7)
    cnt = 0
    for s in new
        isnew = true
        for q in S
            if norm(s - q) < tol*(1+norm(q)); isnew = false; break; end
        end
        isnew && (push!(S, s); cnt += 1)
    end
    cnt
end
function leg(sols, pa, pb)
    r = solve(Fh, sols; start_parameters=pa, target_parameters=pb, show_progress=false, threading=true)
    solutions(r)
end
scale = maximum(abs.(P0))
noprog = 0; it = 0; t0 = time()
maxtime = parse(Float64, get(ENV, "MAXT", "780"))
hist = Int[]
while noprog < 12 && time() - t0 < maxtime
    global noprog, it
    it += 1
    q1 = P0 + scale*0.5*randn(rng, ComplexF64, 8); q2 = P0 + scale*0.5*randn(rng, ComplexF64, 8)
    s = leg(S, P0, q1); s = leg(s, q1, q2); s = leg(s, q2, P0)
    n = addnew!(S, s)
    n == 0 ? (noprog += 1) : (noprog = 0)
    push!(hist, length(S))
    println("it ", it, " |S|=", length(S), " nuevos=", n, " tiempo=", round(time()-t0, digits=1)); flush(stdout)
    serialize(joinpath(@__DIR__, "..", "data", "fibre_curves_A_witness_P_k$(KCOORD).jls"), (x0=x0, P0=P0, ell=ell, sols=S))
end
println("FIN |S|=", length(S), " sin progreso=", noprog)
