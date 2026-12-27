# 343. Certifying stability from a steady concentration profile

Use positive kinetics, positive growth m and positive totals. The
equilibrium profile is ordered as (a,z,t,p,r,c,y,h). Write R for
total OmpR, I for transfer dissociation and O for removal catalysis.
The paper writes I,U for R,I. Use 312 for the triangle argument.

**Theorem.** There is an open neighborhood of

    (1,2,5,10,597,3,199,1)

such that whenever a positive equilibrium is a positive multiple
of any profile in this neighborhood and O≤80m, it is globally
asymptotically stable from every nonnegative start with uniform
attraction on compact sets. The same neighborhood works for every
compatible rate vector. See [cone](lean/NetProfileCone.lean).

The central profile has E=22, R=800, pooled phosphorylation 25 percent,
and h=a. Neither the output fraction nor the abundance ratio alone
suffices for this argument. It uses all eight concentrations, including
separate nucleotide and complex states. This is a constructed example
at a motivated abundance and output scale, without experimental
calibration of the profile or O/m. Lean proves existence of a tolerance
without giving its numerical value. The finite test below applies
directly to other measured profiles.

**Realization.** At any fixed positive profile and growth rate one
may freely prescribe ADP and ATP release A,D, both complex dissociation
rates I,N and removal catalysis O. Set

    Jc=m(y+h)+Oh,    Ft=Jc+m(p+c),
    Bz=Aa+m(a+h),    Cz=(D+F+m)t,
    bpr=(I+J+m)c,    kay=(N+O+m)h.

These determine the remaining six rates. All balances hold, see
[realize](lean/NetProfileRealize.lean). Thus even with O≤80m all
four releases can vary independently over the entire positive axis,
with the other rates adjusted to preserve the observation.
See [free_rates](lean/NetProfileCone.lean).

## The general test

Use equilibrium concentrations in lower case and write r',y' for
the current free regulator levels. Let X,Y,Z denote the deviations
of a+h, a+h+z, a+h+z+t, and C',H,W the deviations of c,h,y+h.
For a proposed cap O/m≤2e take

    o=O/m,   l=A/(A+m),   d=D/(D+F+m),
    j=(y+h+oh)/c,   f=(y+h+oh+p+c)/t,   G=(a+(1−l)h)/z.

For common weights x₀,y₀,u₀ require the following form in X,Y,Z,C',H
to be positive semidefinite.

    j(1+r/c)C'² + [e(1+y/h)−e²/2]H²
    − (j/p)r'C'(−Z−C') − (e/a)y'H(X−H)
    − x₀X[G(Y−X)+lH−X]
    − y₀Y[(f+1)((t/z)(X−Y)+d(Z−Y))+(1−d)(jC'−Y)]
    − u₀Z[f(Y−Z)+jC'−Z].

Only 24 checks are needed. Take the endpoints of [0,2e], [0,1],
[0,1] for o,l,d and the three vertices (0,0),(R,0),(0,R) for
(r',y'). The form is affine in each scalar separately and jointly
affine in the last pair. Lean uses the sufficient five-pivot check
of 312. See [form and test](lean/NetProfile.lean) and
[interpolation](lean/NetProfileBox.lean).

**Proof.** Use the stationary energy argument of 312 with coefficients
on W²,C'²,H²,X²,Y²,Z² respectively

    1, J/(bp), me/(ka), x₀m/(A+m), y₀(F+m)/(D+F+m), u₀.

In particular the removal weight now uses me. The residual term is
bounded by (me−O)HW ≤ m(W²+e²H²)/2 since |me−O|≤me.
This gives the H² correction and retains mW²/2. The steady balances
give j=J/m, f=F/m and the normalized X,Y rows above. The negative
half derivative of the weighted sum of squares is at least m times
the displayed form plus mW²/2. Averaging against any stationary
witness forces W to vanish in mean square, contradicting 312.
See [mismatch](lean/NetProfileChemical.lean),
[balance](lean/NetProfileBalance.lean), [rates](lean/NetProfileRates.lean),
[row](lean/NetProfileRow.lean) and [stable](lean/NetProfileGlobal.lean).

For the central profile take e=40 and weights (24000,88,39).
All [24 checks](lean/NetProfileExample.lean) hold even after subtracting
one from the Y² coefficient ([margin](lean/NetProfileMargin.lean)).
Continuity of the [pivots](lean/NetProfileOpen.lean) and a finite
intersection give a [neighborhood](lean/NetProfileNeighborhood.lean).
Common concentration scaling cancels in every ratio including r'/p
and y'/a at the vertices ([scale_test](lean/NetProfileScale.lean)).
