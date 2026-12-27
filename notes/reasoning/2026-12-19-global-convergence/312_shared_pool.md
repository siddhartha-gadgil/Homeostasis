# A shared OmpR pool and weak quadratic inequalities

At positive growth, any probability witnessing failure in 310 has
strictly positive mean square deviation of pooled phosphorylated OmpR
from its equilibrium value. Indeed write P for this deviation, S for
its velocity and W for the time derivative of S. All three are continuous
on the compact pool. Polarizing the stationary square identities gives
the mean of S²+PW equal to zero. If P has zero mean square, Cauchy–Schwarz
forces the mean of S² to vanish as well, contrary to 310. Thus the
inequality in 311 may be **nonstrict**. See NetStill.still and
weak_quadratic in the Crossing.Net namespace.

There is also a different test with only three evaluations. Use the
notation of 311 and add half of αX²+βY²+γU² to its quadratic storage.
Write r,y for free OmpR and free OmpR-P. The negative derivative is
mP² plus the following form in the five remaining deviations
```
[J+λ(I+J+m)] C² + [O+ν(N+O+m)] H²
− λb r C(−U−C) − νk y H(X−H)
− αX[B(Y−X)+A(H−X)−mX]
− βY[C_ATP(X−Y)+D(U−Y)+JC−mY]
− γU[F(Y−U)+JC−mU].
```
If for common real α,β,γ the form is positive semidefinite at
(r,y) = (0,0),(R,0),(0,R), global stability follows. The form is affine
in r,y and the pool imposes r+y ≤ R, so it is nonnegative everywhere
needed. The stationary mean of the derivative vanishes, forcing zero
mean square of P. The proof does not require positive storage.
NetTriangle.triangle and NetJoint.joint prove the implication.
NetPivots.vertex gives a sufficient scalar check by completing squares
in order H,X,C,U and accepting a nonnegative final Y coefficient.

For an exact comparison with 311 use the same equilibrium except for
p*=0.28 in place of 10, so E=3.49 and R=500. Change ATP capture to
135.48, phosphorylation to 133.48 and transfer association to
134.2/103.264, with other rates unchanged. NetShared checks the
three forms with weights (450000,420,274). The fictitious corner
(R,R) fails at (X,Y,U,C,H)=(0.171,1,4.846,−1.602,0.092) for these
weights. The earlier 311 inequality fails even with equality allowed
for every admissible set of gains on the axis d=1,e=0 because j≥0.98.
This example preserves the 26.04% pooled fraction and h*/a*=20 while
greatly reducing free phosphorylated EnvZ. It demonstrates separation
of sufficient conditions in a constructed model. No conclusion about
the kinetic parameters of living cells follows.
