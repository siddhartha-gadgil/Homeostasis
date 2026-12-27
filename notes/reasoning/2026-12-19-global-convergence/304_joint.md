# Simultaneous excursions and a one-sided detector

Fix any positive kinetics, supplies and growth m. Write h for the
removal complex and l=kay for its formation flux. For every
nonconvergent solution from a nonnegative start, each sufficiently
late observation window contains an interval on which **both**
h and l exceed their equilibrium levels by a fixed margin, and
another on which both are below by a fixed margin. The interval
length is bounded below. Their starting offsets can be chosen from
one finite set common to all starts. Only the entry time depends on
the trajectory. See [crossings](lean/CrossDetector.lean).

The [detector](lean/CrossDetector.lean) supplies a finite set of
nonnegative offsets, a positive delay allowance d and threshold ε.
In every sufficiently late window observe at each offset either
channel minus its own equilibrium level, allowing an arbitrary delay
in [0,d] and absolute error at most ε/2. Convergence is equivalent
to all reported values being at most ε. It is also equivalent to all
being at least −ε. Channel choice may vary by sample. The comparison
uses the fixed model units for each channel. The thresholds are
existential and no experimental precision is inferred. This sharpens
the fixed positive growth case of [169](169_crossings.md). Its
compact-parameter and zero-growth extensions remain analytical.

## Direct proof

On a compact set admitting two-sided tangencies and having the
prescribed totals, suppose H, the signed deviation of h from
equilibrium, is nonnegative throughout. Use the same sign for all
differences below. Define
$$
 V=Δ(y+h),\quad D=V+Δc,\quad T=D+Δp,\quad
 Z=T+qΔt,\quad W=Z-αΔ(a+h),
$$
where p here denotes EnvZ-P, c the transfer complex, q=F/(D_r+F)
with ATP release rate D_r, and α=qC/B. The [five rows](lean/CrossRows.lean)
are sums of nonnegative multiples of neighbour differences, dilution
loss and a nonpositive forcing from H, with additional loss in D.
A positive common [maximum](lean/CrossPeak.lean) would have strictly
negative derivative. Hence [all five are nonpositive](lean/CrossOrder.lean).
If V vanishes anywhere, the tangency at that maximum forces D=H=0,
then successively T=Z=W=0 by the other rows. The transfer coefficient
is positive there because free regulator equals its positive equilibrium
value. Thus [the state is the equilibrium](lean/CrossContact.lean).

For an independent balance, let u=B(D_r+F+m), v=BD_r,
r=u+m(D_r+F+m)+C(F+m), and choose λ positive with
λky_* = r(A+m)-uA. Put L=r(a+h)+uz+vt-u(y+h)+λh.
[Direct substitution](lean/CrossBalance.lean) yields
$$
 L'=um(E+y+h)-K h+λka(y-y_*),\qquad K h_*=um(E+y_*+h_*).
$$
At a signed maximum of L this gives
$0=umV-KH+λka(V-H)$, forcing V=0.
Thus [one-sidedness implies equilibrium contact](lean/CrossSides.lean).
A nonconvergent orbit has a compact limit set avoiding equilibrium
by local attraction. On it the two extrema of h straddle h_*,
and at each extremum l=(N+O+m)h. This gives [joint excursions](lean/CrossJoint.lean).
Continuous dependence and local capture yield a [finite sampling set](lean/CrossSamples.lean)
by compactness of an absorbing box. Bounded speed and uniform
continuity give [positive dwell time](lean/CrossDwell.lean).
