"""Formas de grado total maximo (hiperplano w=0 tras homogeneizar) de los sistemas de los casos 7 y 5."""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..")); sys.path.insert(0, HERE)
import case7_dedekind as C
import case5_check as K5
gen = C.build_generic(); data, _ = C.prepare(gen, C.base_random(1))
print("CASO 7: monomios en orden (X,A,B,lam)")
for i, gd in enumerate(data["g"]):
    tot = max(sum(m) for m in gd)
    print(" G%d grado total %d, forma top:" % (i + 1, tot), [(m, v) for m, v in gd.items() if sum(m) == tot])
    dx = max(m[0] for m in gd)
    print("    grado en X %d, coef. lider en X:" % dx, [(m[1:], v) for m, v in gd.items() if m[0] == dx])
d5, _ = K5.zlevel()
print("CASO 5: monomios en orden (c,X,eta)")
for i, gd in enumerate(d5["g"]):
    tot = max(sum(m) for m in gd)
    print(" g%d grado total %d, forma top:" % (i + 1, tot), [(m, v) for m, v in gd.items() if sum(m) == tot])
