#!/bin/bash
cd "C:/Users/Gamer/Desktop/Lean Origami"
for s in "$@"; do
  echo "=== $s"; timeout 400 python scripts/circle_parabola/slices_mono.py $s 1 150 10 36 2>&1 | tail -4
done
