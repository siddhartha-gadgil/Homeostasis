# An entire bounded adjoint on the critical set

[Variation.last_entire](lean/VariationEntire.lean) upgrades the adjoint in
[291](291_class.md) to all real times at positive growth. The conclusion
contains only the chemical vector field f and its Jacobian, independently
of the smooth extension used in the proof. A last failure forces an
entire orbit y in the minimal set and a bounded covector z satisfying

$$
\dot y=f(y),\qquad \dot z=-z Df(y),\qquad z f(y)=0.
$$

At every real time z is nonzero on the space of redistributions
preserving both totals. Thus it detects more than a shift of time or
a change in protein abundance.

[Transport](lean/VariationTime.lean) by the derivative of the inverse
flow preserves the pairing with the forward variation. The group law
gives [agreement at every integer](lean/VariationSamples.lean).
Boundedness between samples follows by compactness over one time
interval and the minimal set. [Forward differentiation](lean/VariationForward.lean)
uses the Tau Ceti variational equation. [Differentiating the pairing](lean/VariationBack.lean)
and using invertibility gives the adjoint equation. Transport of the
velocity gives orthogonality. Finally [a perturbation of fixed totals](lean/VariationAllTime.lean)
detected at zero remains of fixed totals in both directions by exact
dilution of the two totals and invertibility. Its pairing stays nonzero.
