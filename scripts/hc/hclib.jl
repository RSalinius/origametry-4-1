using HomotopyContinuation, DynamicPolynomials, LinearAlgebra, Random
include(joinpath(@__DIR__, "coefs.jl"))

function write_perms(path, result)
    perms = permutations(result)   # n_sols x n_loops matrix
    good = [j for j in 1:size(perms,2) if all(perms[:,j] .> 0)]
    open(path, "w") do io
        println(io, "{\"n\": ", size(perms,1), ", \"perms\": [")
        for (k,j) in enumerate(good)
            println(io, "[", join(perms[:,j] .- 1, ","), "]", k < length(good) ? "," : "")
        end
        println(io, "]}")
    end
    return length(good), size(perms,2)
end

function run_mono(F, x0, P0, P; seed=1, timeout=600, tsc=nothing)
    kw = Dict{Symbol,Any}(:permutations=>true, :seed=>UInt32(seed), :timeout=>Float64(timeout), :tracker_options=>TrackerOptions(parameters=:conservative, max_steps=20000), :duplicate_check=>Symbol(get(ENV,"DUPCHK","heuristic")), :max_loops_no_progress=>parse(Int, get(ENV,"MLNP","12")))
    tsc !== nothing && (kw[:target_solutions_count] = tsc)
    t = @elapsed res = monodromy_solve(F, [x0], P0; kw...)
    return res, t
end

function report(F, res, P0, t; do_certify=true)
    sols = solutions(res)
    println("RESULT: nsols=", length(sols), " retcode=", res.returncode, " time=", round(t,digits=1))
    flush(stdout)
    tt = verify_solution_completeness(F, res; parameter_homotopy=nothing) 
    return tt
end
