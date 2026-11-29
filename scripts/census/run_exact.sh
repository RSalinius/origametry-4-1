cd "$(dirname "$0")"
for t in "5a,6b,7b,10b" "6a,6b,7a,7b" "6a,6b,7a,10a" "6a,7a,10a,10a" "6a,6b,7a,10b" "5a,6b,7a,10b" "6a,7b,10a,10a"; do
 for s in 11 12; do
  f=../data/census_exact/$(echo $t | tr ',' '_')_s$s.txt
  echo "== $t seed=$s"
  julia export_exact.jl "$t" $s $f
  python exact_confirm.py $f 2500
 done
done
