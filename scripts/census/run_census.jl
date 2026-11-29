# uso: julia run_census.jl <seed> <k> <K> [all]
include("census_lib.jl")
seed = parse(Int, ARGS[1]); k = parse(Int, ARGS[2]); K = parse(Int, ARGS[3])
incl_sep = length(ARGS) >= 4 && ARGS[4] == "all"
# lee combos.json con regex simple
txt = read(joinpath(@__DIR__, "combos.json"), String)
items = [(m.captures[1], split(replace(m.captures[2], "\""=>""), ","), m.captures[3]=="true") for m in eachmatch(r"\"name\": \"([^\"]+)\", \"toks\": \[([^\]]*)\], \"sep\": (true|false)", txt)]
out = open(joinpath(@__DIR__, "..", "data", "census_part_s$(seed)_$(k).jsonl"), "w")
idx = 0
for (nm, toks0, sep) in items
    global idx += 1
    (sep && !incl_sep) && continue
    (idx % K) == k || continue
    toks = String[strip(t) for t in toks0]
    t = @elapsed r = try analyze(toks; seed=seed) catch e; Dict{String,Any}("error"=>string(e), "N"=>-1, "orbits"=>Int[], "d"=>-1) end
    println(out, "{\"name\":\"$nm\",\"toks\":[", join(["\"$x\"" for x in toks], ","), "],\"sep\":$sep,\"seed\":$seed,\"N\":$(r["N"]),\"nsolall\":$(get(r,"nsolall",-1)),\"orbits\":[", join(r["orbits"], ","), "],\"d\":$(r["d"]),\"nloops\":$(get(r,"nloops",0)),\"hist\":[", join(get(r,"hist",Int[]), ","), "],\"time\":$(round(t,digits=1))", haskey(r,"error") ? ",\"error\":\"$(replace(r["error"],'"'=>'\''))\"" : "", "}")
    flush(out)
end
close(out)
