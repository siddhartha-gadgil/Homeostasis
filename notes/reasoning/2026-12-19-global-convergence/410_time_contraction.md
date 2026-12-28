# Finite-time contraction of the critical copying equations

[time_uniform](lean/NetSlowCoreAxisTimeUniform.lean) fixes the exchange
window W and an upper bound U on 2/J. There exist T,p,e>0 such that for
the following six real rows on [−T,T], diameter at most one at −T
implies diameter strictly below 1−e at zero. There are no upper bounds
on the individual copying speeds.

The first five rows follow the [centered field](../../../LeanTheory/Design/EnvZCopyCentered.lean)
at θ=1 with errors of magnitude at most p. If the last row V is at
most Q and lies at least p below both T₁ and H, require V'≥−p.
Require the corresponding condition for the negatives as well.
These [hypotheses](lean/NetSlowCoreAxisTimeShift.lean) accommodate
unbounded transfer binding, since the shifted input H−D remains
above V for |D|≤p. Here T₁ denotes the fourth row.

## Proof

The [six-row comparison](405_six_deficits.md) needs two refinements.
At the maximum of the transfer comparison we now bound the H deficit
as well as the Z and T₁ deficits from below by the logarithmic
comparison. Thus the last derivative estimate is needed only when
V is also below H. To [remove the independent Q' bound](lean/NetSlowCoreAxisLogFree.lean),
first choose constants for the case 2Q/J is uniformly small, using
Q≤2. In this case a large D₀+2Q/J immediately gives a large internal
average D₀. Otherwise J is bounded by the chosen cutoff and the
Q equation itself bounds its derivative.

Let A be the midpoint of the initial row range. Take the two families

    Fᵢ± = 1/2 + 4Tε + p 𝟙{i=Q or V} ± (Xᵢ−A),

with ε=(1+W²)p. Shifting Q and V together keeps the J term unchanged.
The only error in the other copying equations due to the shift is
at most Bρp≤W²p. At a minimum the last derivative is bounded below
by the assumed one-sided test. A [minimum argument](lean/NetSlowCoreAxisTimeMinimum.lean)
with a linear correction gives Fᵢ±≥0, and their sum is at most two
for sufficiently small p at fixed T.

To use the compact comparison, replace F by 1+χ(F−1), where
χ=(1−(t/T)²)². The [additional error](lean/NetSlowCoreAxisTaperBox.lean)
is at most 4/T. Both endpoint derivatives vanish, so a constant
path works there, with ordinary time translation locally elsewhere.
At zero the readings are unchanged. Thus [time_small](lean/NetSlowCoreAxisTimeSmall.lean)
makes the Z reading less than 1/4 if any reading of that family is
sufficiently small. Choose T large, then p small. If the diameter
at zero were still close to one, each family would have such a small
reading. This contradicts the sum of the two Z readings being at
least one.

The theorem concerns the comparison equations. Applying it to the
physical system requires controlling feedback for pairs of moving
states, since the inverse of the lifting map need not stay bounded
as rates vary.
