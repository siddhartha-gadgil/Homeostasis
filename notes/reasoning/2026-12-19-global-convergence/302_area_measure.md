# Simultaneous moments for transverse area

Under the hypotheses of [301](301_area.md), let S be any compact
invariant set free of equilibria at the positive last growth. Use the
eight species, f for velocity, J for its derivative and W for the
kernel of both total rows. The compact section consists of
$$
 x\in S,\quad w\in W,\quad f(x)\cdot w=0,\quad \|w\|_\infty=1.
$$
[Transverse.moments](lean/VariationMoments.lean) gives one probability
on this section for which
$$
 \int D F(x,w)[f(x),J(x)w]\,d\mu=0,
 \qquad F(x,w)=P(x,f(x)\wedge w)
$$
simultaneously for all continuously differentiable P homogeneous of
degree two in the minors. This includes every product of two minors
times a smooth concentration weight. In particular it restricts how
a supply-preserving perturbation can change the relative motion of
two chemical readouts. The measure need not be a time average. It is
distinct in construction from the adjoint measure.

[VariationSection](lean/VariationSection.lean) removes the component
along the velocity by orthogonal projection and then normalizes.
[VariationScale](lean/VariationScale.lean) uses exact flow transport
to prove that the derivative scales by the squared norm of the
projected vector. [VariationAreaMeasure](lean/VariationAreaMeasure.lean)
uses the critical point from 301 for every linear combination and
the Hahn–Banach and Riesz argument already used for adjoints.
Thus every nonnegative test derivative vanishes on the support.
[global_of_cover](lean/VariationMoments.lean) allows a different test
to be strict at each normalized direction. Finding a cover at every
candidate remains open.
