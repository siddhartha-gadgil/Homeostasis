# A growth-dependent bound for the removal reaction

For positive growth, use the stationary probability of 310 if global
stability fails. Write C,H,P for deviations from equilibrium of c,h,y+h,
and X,Y,U for deviations of a+h,a+h+z,a+h+z+t. All norms below are
root mean squares under that probability. Put d=‖C‖, e=‖H‖.

Use the nonnegative coefficients t,j,r,l,w,g of NetGain.Gains (here
t,r are coefficients, not concentrations), with w ≤ 1 and
```
(F+m)t ≥ F,  (F+m)j ≥ J,  L = C_ATP + D + m − Dt > 0,
Lr ≥ C_ATP,  Ll ≥ Dj+J,
w(A+B+m−Br) ≥ A,  Ag ≥ wBl.
```
Here C_ATP denotes the rate of ATP capture. Testing the three squared
cumulative deviations and using Cauchy–Schwarz gives successively
‖U‖ ≤ t‖Y‖+jd, ‖Y‖ ≤ r‖X‖+ld and
‖X‖² ≤ w〈X,H〉+gd‖X‖. Hence
‖U‖ ≤ T = t(r(we+gd)+ld)+jd and ‖X−wH/2‖ ≤ gd+we/2.
Keeping the covariance in the third estimate is important.

Write λ=J/(b p*) and ν=O/(k a*) for the two binding weights.
Half the derivative of P²+λC²+νH² plus
mP²+[J+λ(I+J+m)]C²+[O+ν(N+O+m)]H²
equals λb r_free C(−U−C)+νk y H(X−H).
The second product uses the actual free phosphorylated concentration.
For 0 ≤ y ≤ R,
(4−2w)yH(X−H) ≤ R(X−wH/2)² by completing the square.
Use w=0 for transfer. Averaging now proves global stability if
```
λb R T²/4 + νk R (gd+we/2)²/(4−2w)
  < [J+λ(I+J+m)]d² + [O+ν(N+O+m)]e²
```
for all nonnegative d,e not both zero. Indeed this forces d=e=‖P‖=0,
contradicting positive mean square of JC−OH−mP. See NetQuadratic.quadratic
in the Crossing.Net namespace and its imports.

NetExample uses m=1, E=13.21, R=500, equilibrium
(0.01,1,1,10,368.8,1,130,0.2) and coefficients (1,1,1,1,0.1,0.22).
This gives 26.04% pooled phosphorylation and h*/a*=20.
Even using Y=y* in 161 gives Y/(8a*) > 1+y*/h*, ruling out that
test on the removal axis. The example separates sufficient tests.
It is a constructed rate vector, with no claim of joint experimental calibration.
