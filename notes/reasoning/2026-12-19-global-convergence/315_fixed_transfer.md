# A transfer association threshold with fixed background kinetics

**Theorem.** Take m=1, E=3.2, R=500 and rates
(0.1,0.21,133,1,131,b,1,130,2,1,10). Every b ≥ 10 gives global
asymptotic stability and compact-uniform convergence. The equilibrium
has 24–28% of total OmpR phosphorylated and h* ≥ 19a*. See
NetThreshold.Fixed.threshold in the Crossing.Net namespace.

Here only transfer association varies. This permits a one-parameter
perturbation without requiring an occupancy or phosphorylation assay
to apply the theorem. The range is a model prediction for chosen
constants. The rates are illustrative and the threshold is sufficient.
There is no claim of a bifurcation at 10 or a fit to a strain.

**Proof.** Drop equilibrium stars. The balances give

    z=t=c+p/131,    1.1a+h=0.21z,    bpr=132c,
    ay=6h,          y+h=130c−10h.

Since 3c ≤ E and r=500−c−y−h we have r ≥ 340, so p ≤ 132c/3400.
Thus E ≤ 3.21(c+p/131)+p gives c ≥ 0.98. Using h ≤ 0.21E gives
120 ≤ y+h ≤ 140. Now y ≥ 114 gives h ≥ 19a. Substitution in the
two stock balances gives 100 ≤ ν=10/(2a) ≤ 700. Also
300 ≤ λ=130/(bp)=130r/(132c) ≤ 500. See NetFixed.range.

Use 314 with B=160 and weights (400000,500,500). Its reserve condition
holds since (1+1/130)3.2 ≤ 160[(1+131)/(133·131)+1/131+1/130].
Freeze b at 10 in the coefficient of the squared donor deviation while
retaining the actual λ. The extra term is 340λ(b−10)D² ≥ 0.
At each y endpoint, 0 and 160, the resulting form is affine in λ and ν.
The five pivots pass at all eight corners of the box. Interpolating
in λ and ν proves the result for the whole half-line. NetFixedBox
checks the corners and both interpolation steps in rational arithmetic.
