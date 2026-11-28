# generado por al6ab5a7a_affine.py export. vars: c,x0,y0,al,ga,p,q,lam,mu ; params a0..a7
function affine_eqs(c,x0,y0,al,ga,p,q,lam,mu,a0,a1,a2,a3,a4,a5,a6,a7)
    return [
        -a0 - a1*mu - a2*mu^2 - a3*mu^3 - a4*mu^4 - a5*mu^5 - a6*mu^6 - a7*mu^7 - 256*al*c^4*y0^3 - 768*al*c^4*y0^2 - 768*al*c^4*y0 - 256*al*c^4 - mu^8,
        -a1*lam - 2*a2*lam*mu - 3*a3*lam*mu^2 - 4*a4*lam*mu^3 - 5*a5*lam*mu^4 - 6*a6*lam*mu^5 - 7*a7*lam*mu^6 + 256*al*c^4*x0*y0^2 + 512*al*c^4*x0*y0 + 256*al*c^4*x0 - 128*c^4*p*y0^2 - 256*c^4*p*y0 - 128*c^4*p + 128*c^3*ga*y0^2 + 256*c^3*ga*y0 + 128*c^3*ga - 8*lam*mu^7,
        -a2*lam^2 - 3*a3*lam^2*mu - 6*a4*lam^2*mu^2 - 10*a5*lam^2*mu^3 - 15*a6*lam^2*mu^4 - 21*a7*lam^2*mu^5 - 64*al*c^4*x0^2*y0 - 64*al*c^4*x0^2 - 64*al*c^4*y0^3 - 320*al*c^4*y0^2 - 448*al*c^4*y0 - 192*al*c^4 + 192*al*c^3*y0^2 + 384*al*c^3*y0 + 192*al*c^3 + 128*c^4*p*x0*y0 + 128*c^4*p*x0 - 128*c^4*q*y0^2 + 128*c^4*q - 128*c^3*ga*x0*y0 - 128*c^3*ga*x0 - 28*lam^2*mu^6,
        -a3*lam^3 - 4*a4*lam^3*mu - 10*a5*lam^3*mu^2 - 20*a6*lam^3*mu^3 - 35*a7*lam^3*mu^4 + 64*al*c^4*x0*y0^2 + 256*al*c^4*x0*y0 + 64*al*c^4*x0 - 128*al*c^3*x0*y0 - 128*al*c^3*x0 - 32*c^4*p*x0^2 + 32*c^4*p*y0^2 - 192*c^4*p*y0 - 96*c^4*p + 128*c^4*q*x0*y0 + 32*c^3*ga*x0^2 + 32*c^3*ga*y0^2 + 64*c^3*ga*y0 + 160*c^3*ga + 64*c^3*p*y0 + 64*c^3*p - 64*c^2*ga*y0 - 64*c^2*ga - 56*lam^3*mu^5,
        -a4*lam^4 - 5*a5*lam^4*mu - 15*a6*lam^4*mu^2 - 35*a7*lam^4*mu^3 - 16*al*c^4*x0^2*y0 - 48*al*c^4*x0^2 - 128*al*c^4*y0 + 16*al*c^3*x0^2 + 48*al*c^3*y0^2 + 160*al*c^3*y0 + 112*al*c^3 - 48*al*c^2*y0 - 48*al*c^2 - 32*c^4*p*x0*y0 + 96*c^4*p*x0 - 32*c^4*q*x0^2 - 64*c^4*q*y0 + 64*c^4*q - 32*c^3*ga*x0*y0 - 32*c^3*ga*x0 - 32*c^3*p*x0 + 64*c^3*q*y0 + 32*c^2*ga*x0 - 70*lam^4*mu^4,
        -a5*lam^5 - 6*a6*lam^5*mu - 21*a7*lam^5*mu^2 + 32*al*c^4*x0 - 32*al*c^3*x0*y0 - 64*al*c^3*x0 + 16*al*c^2*x0 + 8*c^4*p*x0^2 - 32*c^4*p + 32*c^4*q*x0 + 8*c^3*ga*x0^2 + 32*c^3*ga - 16*c^3*p*y0 + 48*c^3*p - 32*c^3*q*x0 - 16*c^2*ga*y0 - 16*c^2*ga - 8*c^2*p + 8*c*ga - 56*lam^5*mu^3,
        -a6*lam^6 - 7*a7*lam^6*mu + 4*al*c^3*x0^2 + 32*al*c^3 - 12*al*c^2*y0 - 20*al*c^2 + 4*al*c + 8*c^3*p*x0 + 16*c^3*q + 8*c^2*ga*x0 - 8*c^2*q - 28*lam^6*mu^2,
        -a7*lam^7 + 4*al*c^2*x0 + 2*c^2*p + 2*c*ga - 8*lam^7*mu,
        al*c - lam^8
    ]
end
