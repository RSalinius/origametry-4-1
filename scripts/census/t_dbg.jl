include("census_lib.jl")
rng = MersenneTwister(1)
F,V,npa,_ = build(["4a","4b"])
p0 = crand(rng,npa); p1=crand(rng,npa)
r = solve(F; target_parameters=p0, start_system=:total_degree, show_progress=false)
S = genuine(F,V,p0,solutions(r)); println(length(S))
H = ParameterHomotopy(F; start_parameters=p0, target_parameters=p1)
T = Tracker(H)
for x in S
  rr = track(T,x,0.0,1.0); println(rr.return_code, " ", is_success(rr))
end
