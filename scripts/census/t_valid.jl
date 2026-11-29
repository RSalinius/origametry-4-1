include("census_lib.jl")
known = Dict("6a6b9"=>8, "6a6b7a7a"=>11, "6a6b7a7b"=>15, "6a6b5a5b"=>10, "6a6b5a7a"=>10, "6a6b5a7b"=>12,
  "6a6b4a"=>5, "6a6b5a5a"=>5, "6a6b7a10a"=>14, "4a4b"=>3, "3a3b9"=>4)
cases = [
 ["6a","6b","9"], ["6a","6b","7a","7a"], ["6a","6b","7a","7b"], ["6a","6b","5a","5b"],["6a","6b","5a","7a"],
 ["6a","6b","5a","7b"], ["6a","6b","4a"], ["6a","6b","5a","5a"], ["6a","6b","7a","10a"], ["4a","4b"], ["3a","3b","9"]]
for c in cases
    t = @elapsed r = analyze(c; seed=1, nloops=8)
    println(join(c,","), " N=", r["N"], " all=", r["nsolall"], " orb=", r["orbits"], " loops=", get(r,"nloops",0), " t=", round(t,digits=1))
end
