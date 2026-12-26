# Elimination of the fourth sign test

For a monic sextic with descending coefficients $1,a,b,c,d,e,f$, write
$u,v,w,t$ for Hurwitz minors 2 through 5. Put $g=eu-a^2f$. Directly,

$$aw+ug=(ad-e)v,\qquad ut+fv^2=wg.$$

Suppose $a,f,u,v,t>0$ and $ad\ge e$. If $w\le0$, the first identity
forces $g\ge0$, contradicting the second. Hence $w>0$.

For the growth Jacobian the needed comparison holds even off equilibrium.
Use the symbols of [raw](../../../LeanTheory/Design/EnvZGrowthMinors.lean).
In $a d$, the term $z w_0$ covers the corresponding term in $e$, where
$w_0$ denotes the grouped constant $t_0 ACF$ with $t_0=N+O+M$.
The term $z^2r$ covers both transfer terms since $HJ+JG\le z^2$
and $d_0t_0+Lu_0\le r$, using the internal groups $d_0,u_0$ of `raw`.
In the part multiplied by $MO$, use $ACF\le b_0 e_0$ and $b_0\le p$
with the internal groups $b_0,e_0$. The negative term in $e$ only helps.

Translation by growth $m$ adds to $ad-e$ the quantity

$$m(4d+3ac)+m^2(15c+6ab)+m^3(32b+10a^2)+70m^4a+84m^5,$$

which is nonnegative. At equilibrium the earlier constant coefficient
proof supplies $f>0$. Thus the remaining input is $t>0$.

[Lean proof](../../../LeanTheory/Design/EnvZGrowthFourth.lean) in
`LeanTheory.CRN.Design.Growth.Jacobian` uses `fourth_of_fifth`, `raw_gap`,
`shift_gap`, `coefficient_gap`, and `of_fifth`. This bypasses the external
expansion for the fourth minor in the local theorem. It does not establish
the stronger unconditional fourth sign at arbitrary positive states.
