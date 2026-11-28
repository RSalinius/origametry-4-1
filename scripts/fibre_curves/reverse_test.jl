# Test de fiabilidad de los caminos: lazo directo + lazo inverso debe devolver el punto de partida
include(joinpath(@__DIR__, "libA.jl"))
using Serialization
dat = deserialize(joinpath(@__DIR__, "..", "data", "fibre_curves_A_orbit_k7_s8.jls"))
S = dat.sols; P0 = dat.P0; KC = dat.k
@var beta
Fl = System([Fex; xs[KC] - beta], variables=xs, parameters=[Pp; beta])
b0 = dat.x0[KC]; p0 = [P0; b0]
rng = MersenneTwister(5)
idx = randperm(rng, length(S))[1:min(600, length(S))]
X = S[idx]
sc = 1 + abs(b0)
function leg(sols, pa, pb; opts=TrackerOptions())
    r = solve(Fl, sols; start_parameters=pa, target_parameters=pb, show_progress=false, threading=true, tracker_options=opts)
    r
end
for (name, opts) in (("defecto", TrackerOptions()), ("conservador", TrackerOptions(parameters=:conservative)))
    nbad = 0; nfail = 0; nmoved = 0
    for trial in 1:3
        q1 = [P0; b0 + sc*randn(rng, ComplexF64)]; q2 = [P0; b0 + sc*randn(rng, ComplexF64)]
        r1 = leg(X, p0, q1; opts=opts); r2 = leg(solutions(r1), q1, q2; opts=opts); r3 = leg(solutions(r2), q2, p0; opts=opts)
        Y = solutions(r3)
        # inverso
        s1 = leg(Y, p0, q2; opts=opts); s2 = leg(solutions(s1), q2, q1; opts=opts); s3 = leg(solutions(s2), q1, p0; opts=opts)
        Z = solutions(s3)
        nfail += length(X) - length(Z)
        nm = 0; nb = 0
        # Z[i] corresponde a X[i] si no hay fallos (se conserva el orden de exito); comparar por vecino
        if length(Z) == length(X) && length(Y) == length(X)
            nb = count(i -> norm(Z[i] - X[i]) > 1e-6*(1+norm(X[i])), 1:length(X))
        else
            nb = length(X)   # no comparable
        end
        nbad += nb
        nmoved += count(i -> norm(Y[i] - X[i]) > 1e-6*(1+norm(X[i])), 1:min(length(X), length(Y)))
    end
    println(name, ": fallos=", nfail, " no-retornan=", nbad, " puntos movidos por lazo (aprox)=", nmoved, " de ", 3*length(X)); flush(stdout)
end
