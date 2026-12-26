# A fixed certificate for the fifth determinant

The previous certificate searched for pairs and iteratively modified negative
coefficients. This version has four explicit polynomials. Their signs suffice
without any restrictions on rate ratios. The cost is four large expansions.

Use the [Jacobian notation](05_final_manuscript.md), with $1,a,b,c,d,e,f$
the descending sextic coefficients, $u=ab-c$ and $v(x)=cu-a(ad-x)$.
Set $h=e+HJ B L O$ and $j=f+HJ B U L O$. The equilibrium bounds give

$$0<l=h-HJCW\le e\le h,\qquad i=j-HJCFW\le f\le j.$$

Here strict positivity of $l$ follows from the grouped transfer contribution
in [shift_linear_lower](../../../LeanTheory/Design/EnvZGrowthLinear.lean).
Put $Z=G+I+J$ and

$$K=ACFGJML^2\big((F+Z)((B+C)^3+AB^2+L(B+C)^2)
+CL(DF+F^2+F(G+J)+Z^2-GJ)\big),$$

$$r=(CF(G+H+I+J)+JG(C+D+F))(BULV(M+m)-ACFGJM),$$

$$s=2K(CW-BLO)+GJL^2(CFG+CFJ+CGJ+FGJ)(AN+AO+2Lm+MO)(AMO-CFL)^2.$$

Both corrections are nonnegative at equilibrium. Use
$Z^2-GJ=(G+I)Z+J(I+J)$. The square groups the sixteen AM–GM
terms. The four tests require positivity of

$$P(x,y)=2(\Delta_5(a,b,c,d,x,y)-r v(x))-s$$

at $x\in\{l,h\}$ and $y\in\{i,j\}$. In $y$ the quadratic coefficient
is $-2a^3$. In $x$ the chord difference at $e$ multiplied by $h-l$ is

$$2(e-l)(h-e)(h-l)(bu-2ad+l+e+h).$$

The last factor is positive since $a(bu-2ad+2e)=(ab-2c)u+2v(e)>0$.
Consequently $P(e,f)>0$ and $v(e)>0$ imply the desired fifth sign.
[Lean](../../../LeanTheory/Design/EnvZGrowthCorners.lean) proves this through
`of_corners` including the degenerate interval cases.

Run `python3 computations/corners.py` here with the same dependencies as
the original certificate. Each lower-linear test has 12,147,857 positive
terms and each upper-linear test has 12,159,205. None has a negative
coefficient. Each contains a term independent of growth. These four
expansions are the remaining external part of this proof.
