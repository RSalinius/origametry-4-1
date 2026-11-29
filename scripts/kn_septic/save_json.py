import json
d={"family_f0":{"c6":"s1","c5":"s2","c4":"s3","c3":"s4","c2":"e(e^2-4e s1+8 s2+4 s4)/16","c0":"e(4 s4-e^2)/16","c1":0},
"E0":"4*a2*e*nu**4 - a5*e**3 - 16*nu**7","E2":"-16*a1*nu**5 + 4*a2*e*nu**4 + 8*a4*e*nu**2 + a5*e**3 - 4*a5*e**2*nu",
"p_e_at_0":"-1024*a4**4*(a1*a2-2*a4)**3/a5**5","example_A7":"y^7+y^6-8y^5+3y^4+y^3-3y^2+2y-1, disc 2^8 31^2 157^2"}
json.dump(d,open('scripts/data/kn_septic_summary.json','w'),indent=1)
