# 341. Binding attempts, a stronger reserve and a family with fixed equilibrium

Use [313](313_inventory.md) and [314](314_donor.md). All rates, growth
and totals are positive. Here R is total OmpR, I is transfer dissociation
and b is transfer association. The paper writes I and U for R and I.

**Theorem.** On the support of every stationary probability on the
prescribed totals, free unphosphorylated OmpR r satisfies

    m S (R−r) ≤ (1+m G) E,
    d=1/(bR),    e=(1+Id)/J,    S=T₀+d+e,
    T₀=(C+D+F)/(CF)+1/F,    G=(bR+I)/[J(bR+I+J+m)].

Here S adds the shortest possible mean waiting time for binding and
the cost of dissociations requiring another binding attempt, with
dilution treated separately. Since G<1/J and S>T=T₀+1/J, this
upper bound on R−r is strictly smaller than the old one at every
positive parameter vector. Either bound can still exceed R.

**Proof.** Write X=a+h and V=y+h. Take

    L=S V + T₀(p+c) + t/C + d c.

By the balances,

    L'=E−X−(1−r/R)p−SOh−mL.

Thus mL≤E on stationary support by the barrier argument of 313.
The same argument using c'≤bR(E−c)−(I+J+m)c gives
c≤bRE/(bR+I+J+m). Consequently S(R−r)≤L+ec≤L+GE.
See [binding_time](lean/NetBindingTime.lean),
[loaded_complex](lean/NetBindingCap.lean) and
[binding_reserve and reserve_gain](lean/NetBindingReserve.lean).

**Global stability.** In both the three-point triangle test and
the two-point donor test of 314 one may now take any B>0 with
mSB≥(1+mG)E. Indeed r≥R−B and y≤B on stationary support.
Use the same affine interpolation and stationary contradiction
([binding_triangle and binding_donor](lean/NetBindingGlobal.lean)).
The conclusion is global asymptotic stability with uniform attraction
on compact sets of nonnegative starts. The bounds on the stationary
support need not hold during a transient.

## Preserving the equilibrium while speeding up transfer binding

Let M=I+J+m. For any u≥1 change only b to ub and I to I+(u−1)M.
Every steady state is preserved since bpr=Mc. The donor price
λ=J/(bp*) changes to λ/u. With fixed B and fixed weights, the
donor form is affine in 1/u. At 1/u=0 replace λ by zero, λb by
its original value and λI by λM. The new S,G are also affine in 1/u,

    S(u)=T+(M−m/u)/(bRJ),   G(u)=[1−(J+m)/(u(bR+M))]/J.

It therefore suffices to check both donor vertices and the bound
on B at u=1 and at the limiting coefficients. Lean uses the five
pivot inequalities at the limit. This proves stability for every
finite u≥1. See [scale_steady](lean/NetBindingScale.lean),
[scale_cap](lean/NetBindingLimit.lean) and
[binding_ray](lean/NetBindingRay.lean).

**Example and separation.** At m=1, E=6.2, R=21.1 take

    (A,B_ADP,C,D,F,b,I,J,k,N,O)=(0.1,0.21,11.2,1,9.2,0.16,1,5.2,0.6,1,1)
    (a,z,t,p,r,c,y,h)=(0.1,1,1,3,15,1,5,0.1).

The bound B=9.3 and weights (1000,20,15) work throughout the family.
At u=1 the earlier reserve requires B>18.48. Every such B fails
the low donor vertex for every weight choice. Evaluate at
(X,Y,U,D,H)=(0,1,0,33/13,0) in 314 notation. The weights drop out
and the value is negative. See [example_ray and excluded](lean/NetBindingExample.lean).

This synthetic example has only about 3.4 regulators per sensor.
It illustrates how arbitrarily rapid binding and dissociation can
leave all steady concentrations unchanged while stability holds.
No conclusion about a uniform settling time or experimental rates
is intended. The exclusion concerns the earlier donor test alone.
