# uso: julia run.jl <seed> <primeidx> <k> <K> ; escribe ../data/ce_parts/s<seed>_p<idx>_<k>.jsonl
using Pkg; Pkg.activate(joinpath(@__DIR__, "env"))
include("count.jl")
const PRIMES = [4611686018427387847, 4611686018427387817, 4611686018427387787, 4611686018427387761, 4611686018427387751, 4611686018427387737, 4611686018427387733, 4611686018427387709, 4611686018427387701, 4611686018427387631, 4611686018427387617, 4611686018427387587, 4611686018427387461, 4611686018427387421, 4611686018427387409, 4611686018427387329, 4611686018427387323, 4611686018427387301, 4611686018427387271, 4611686018427387241, 4611686018427387139, 4611686018427387131, 4611686018427387127, 4611686018427387113, 4611686018427387091, 4611686018427387073, 4611686018427386981, 4611686018427386923, 4611686018427386911, 4611686018427386903]
seed = parse(Int, ARGS[1]); pidx = parse(Int, ARGS[2]); k = parse(Int, ARGS[3]); K = parse(Int, ARGS[4])
only = length(ARGS) >= 5 ? Set(split(ARGS[5], ";")) : nothing   # nombres a procesar
txt = read(joinpath(@__DIR__, "..", "census", "combos.json"), String)
items = [(m.captures[1], String[strip(t) for t in split(replace(m.captures[2], "\""=>""), ",")], m.captures[3]=="true") for m in eachmatch(r"\"name\": \"([^\"]+)\", \"toks\": \[([^\]]*)\], \"sep\": (true|false)", txt)]
mkpath(joinpath(@__DIR__, "..", "data", "ce_parts"))
out = open(joinpath(@__DIR__, "..", "data", "ce_parts", "s$(seed)_p$(pidx)_$(k).jsonl"), "w")
cvec = [mod(seed*7919 + 13*i*i + 5*i, 23) + 1 for i in 1:4]
cvec = [c * (iseven(i) ? -1 : 1) for (i, c) in enumerate(cvec)]
idx = 0
for (nm, toks, sep) in items
    global idx += 1
    sep && continue
    (idx % K) == k || continue
    only !== nothing && !(nm in only) && continue
    vals = gendata(toks, seed)
    t = @elapsed r = try analyze(toks, vals, PRIMES[pidx], cvec) catch e; (("error", string(e)[1:min(200,end)], nothing), (0,0,nothing)) end
    A, B = r
    mpA = A[3] === nothing ? "null" : "[" * join(string.(A[3]), ",") * "]"
    mpB = B[3] === nothing ? "null" : "[" * join(string.(B[3]), ",") * "]"
    println(out, "{\"name\":\"$nm\",\"toks\":[", join(["\"$x\"" for x in toks], ","), "],\"seed\":$seed,\"p\":$(PRIMES[pidx]),\"cvec\":$cvec,\"vals\":$vals,\"DA\":\"$(A[1])\",\"degA\":\"$(A[2])\",\"mpA\":$mpA,\"DB\":\"$(B[1])\",\"degB\":\"$(B[2])\",\"mpB\":$mpB,\"time\":$(round(t,digits=1))}")
    flush(out)
end
close(out)
