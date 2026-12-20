"""Check the shifted identity and real harmonic products in 101."""
import sympy as s

A, B, C, D, F, J, N, O, I = s.symbols("A B C D F J N O I", positive=True)
a, z, t, h, y, c, flux = s.symbols("a z t h y c flux")
alpha, beta, tau = C*F/(B*(D+F)), O/(N+O), D/(D+F)
dh = flux-(N+O)*h
da, dz, dt = B*z-A*a-dh, A*a+D*t+J*c-(B+C)*z, C*z-(D+F)*t
dy = J*c-O*h-dh
assert s.cancel((1+alpha)*da+dz+tau*dt+(alpha+beta)*dh-dy
                - beta*flux + A*alpha*a) == 0

M, eta, w, a0, p0, da1, dp1, t0, dt1 = s.symbols(
    "M eta w a0 p0 da1 dp1 t0 dt1", real=True)
freq = s.I*w
Y = -M+s.I*eta/w
C1 = (eta+freq*(1-M))/J
R = -Y-1-C1
P = p0+freq*(dp1-M*(p0+1)/eta)
aa = a0+freq*(da1-M*a0/eta)


def product(x, y):
    return s.limit(s.re(s.expand(s.conjugate(x)*y)), w, 0)


for x, y, slope in [(R, P, 2*p0+1), (R, (I+J+freq)*C1, 2*(I+J)*eta/J),
                    (Y, aa, -2*a0)]:
    assert s.cancel(product(x, y).diff(M) - slope) == 0
assert s.cancel(product(Y, freq*(t0+freq*dt1-Y)) - eta*t0) == 0
print("Shifted identity and harmonic slopes verified.")
