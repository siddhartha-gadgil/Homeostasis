# 346. Global stability with unrestricted catalytic removal and ADP release

**Theorem.** Fix the positive steady profile (1,2,5,10,597,3,199,1)
in the order (a,z,t,p,r,c,y,h), so E=22 and R=800. Choose any positive
growth m, ADP release A and catalytic removal O independently. Take ATP
release D and both complex dissociation rates I,N positive with D+I+N≤12m. Set the
remaining rates by the steady balances of [343](343_profile.md).
Then the steady state is globally asymptotically stable from every
nonnegative initial condition, with uniform attraction on compact sets.
See [independent](lean/NetCoupledGlobal.lean) and the special case stable when D=I=N=m.

At this 25 percent pooled phosphorylation level even an arbitrarily
large removal flux relative to dilution is compatible with convergence
along this family. Transfer and autophosphorylation increase with O to
maintain the same profile. Varying O alone would generally change the
profile. The release budget and exact concentrations are
synthetic assumptions. No uniform settling time across rates follows.
The theorem includes the example of [345](345_physical.md).

## Proof

For O≤80m use 343, which needs no release budget. Otherwise put l=A/(A+m). Use deviations X,Y,U,C,H,W
of a+h, a+h+z, a+h+z+t, c, h, y+h respectively. Write r,y for current
free regulator levels. Use half the quadratic form

    O/(A+m) X² + a₁Y² + dU² + eC² + fH² + wW²
      + 2(bYU+t₁YH+uYC+vUC+nUH+sCH) + 2W(gY+h₁U+iC+jH).

The fifteen weights are affine interpolations at l of the two rational
lists low and high in [NetCoupled](lean/NetCoupled.lean), in order
(a₁,b,d,e,f,g,h₁,i,j,w,t₁,u,v,n,s). The terms involving W bypass the obstruction
in 345. In particular the coefficient multiplying W' now depends on
both complexes even at the same W.

Subtract mW²/100000 from the negative derivative. By the exact
[velocity identities](lean/NetCoupledRow.lean) the result is diss.
It is affine in l since X'/(A+m)=(1−l/2)(Y−X)+lH−X. It is also affine
in (r,y) and homogeneous linear in (m,O,D,I,N) at fixed l,r,y. Use generators

    (1,80,0,0,0), (1,80,12,0,0), (1,80,0,12,0), (1,80,0,0,12), (0,1,0,0,0)

with weights m−(D+I+N)/12, D/12, I/12, N/12 and O−80m respectively.
The last generator is an algebraic coefficient, with no need for a
zero-growth dynamical claim.

At l=0,1, at each vertex (0,0),(800,0),(0,800) and on each generator,
the thirty exact square decompositions in NetCoupled prove
nonnegativity. On the last generator at (0,800) only five squares
are needed. The limiting drift kills (2,4,9,3,1,−600) in the normalized
coordinates. To reproduce the coefficients, set the five-by-five
weight matrix on (Y,U,C,H,W) times (4,9,3,1,−600) equal to
(4−2l,0,597/400,199/400,2l−5/2). This enforces cancellation along
that direction and determines the last column from the first block.
The Lean proof checks the squares directly without relying on the
numerical search. See [interpolation](lean/NetCoupledRay.lean).

Under a stationary witness the derivative has zero average by
polarization of the square identities. Thus W has zero mean square,
contradicting [312](312_shared_pool.md). This step needs no definiteness
assumption on the storage itself.
