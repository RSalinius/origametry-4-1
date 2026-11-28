# Cierre de la orbita de monodromia (moviendo el valor de una coordenada) de un punto x0 de C_P: da la componente (sus puntos sobre el valor b0)
include(joinpath(@__DIR__, "libA.jl"))
using Serialization
KC = parse(Int, get(ENV, "KCOORD", "7"))
SEED = parse(Int, get(ENV, "SEED", "8"))
MAXT = parse(Float64, get(ENV, "MAXT", "600"))
rng = MersenneTwister(SEED)
x0, P0 = construct(rng)
@var beta
if KC > 0
    Fl = System([Fex; xs[KC] - beta], variables=xs, parameters=[Pp; beta])
    b0 = x0[KC]
else   # KC<0: funcion m_1 = (d r - b)/(1 - c r), r = raiz k-esima (k=-KC) de P0 (fija)
    cm = [P0; 1.0+0im]; n_ = 8
    Cm = zeros(ComplexF64, n_, n_)
    for i in 1:n_-1; Cm[i+1,i] = 1; end
    for i in 1:n_; Cm[i,n_] = -cm[i]/cm[n_+1]; end
    rt = eigvals(Cm); rr1 = rt[-KC]
    Fl = System([Fex; (dd*rr1 - bb) - beta*(1 - cc*rr1)], variables=xs, parameters=[Pp; beta])
    b0 = (x0[9]*rr1 - x0[7])/(1 - x0[8]*rr1)
    println("m1(x0)=", b0)
end
p0 = [P0; b0]
S = [x0]
function addnew!(S, new; tol=1e-6)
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
    r = solve(Fl, sols; start_parameters=pa, target_parameters=pb, show_progress=false, threading=true)
    solutions(r)
end
sc = 1 + abs(b0)
t0 = time(); noprog = 0; it = 0
while noprog < 15 && time() - t0 < MAXT
    global noprog, it
    it += 1
    q1 = [P0; b0 + sc*randn(rng, ComplexF64)]; q2 = [P0; b0 + sc*randn(rng, ComplexF64)]
    s = leg(S, p0, q1); s = leg(s, q1, q2); s = leg(s, q2, p0)
    n = addnew!(S, s)
    n == 0 ? (noprog += 1) : (noprog = 0)
    println("it ", it, " |orbita|=", length(S), " nuevos=", n, " t=", round(time()-t0, digits=1)); flush(stdout)
end
println("FIN orbita=", length(S), " sinprog=", noprog)
serialize(joinpath(@__DIR__, "..", "data", "fibre_curves_A_orbit_k$(KC)_s$(SEED).jls"), (x0=x0, P0=P0, sols=S, k=KC))
