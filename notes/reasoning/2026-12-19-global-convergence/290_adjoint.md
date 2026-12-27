# The sampled adjoint obstruction

[Variation.last_pair](lean/VariationPair.lean) strengthens [289](289_variation.md).
The same minimal set must carry a possibly different orbit x with bounded
covectors on the concentration space, nonzero at index zero, satisfying

$$
z_i f(x_i)=0,\qquad z_i=z_{i+1}D\phi_1(x_i) \quad(i\in\mathbb Z).
$$

Growth is held fixed when taking the derivative. This is a necessary
condition for a last positive-growth failure. It imposes a constraint on
how small chemical perturbations propagate along the orbit, without
assuming a periodic orbit. No occurrence of such a failure is asserted.

## Transferring the bound without a second nonlinear inverse theorem

Let T be the cyclic linear system in [289](289_variation.md). Only one
off-diagonal block enters each row and its norm is at most one. For a
vector v of maximum norm one, choose an index j attaining the maximum.
[Weights](lean/VariationWeight.lean) combines forward and backward geometric
sums on the cycle, counting the centre once. With ratio r between zero
and one, the resulting weights satisfy

$$
w_j\ge1,\quad (1-r)\sum w_i\le 2,\quad
|w_{i+1}-w_i|\le(r^{-1}-1)w_{i+1}.
$$

For a target error b choose the ratio so the last coefficient equals b/2.
Then the sum norm of wv is at least one, and the sum norm of T(wv) is
at most the sum of the weights times the maximum norm of Tv plus b/2
times the sum norm of wv. This converts a sufficiently small maximum
residual to a small relative sum residual uniformly in the cycle length.
[Duality](lean/VariationDual.lean) now gives unit covectors of small
transpose residual in maximum norm. The argument uses norming functionals
and finite-dimensional surjectivity.

[Transpose](lean/VariationTranspose.lean) checks the pairing and block
bound. [Cochain](lean/VariationCochain.lean) takes a compact limit after
shifting the index for covectors by one. [Transport](lean/VariationTransport.lean)
uses the time column to obtain orthogonality, then tests the state columns
against the velocity to eliminate the phase multiplier.
[Adjoint](lean/VariationAdjoint.lean) gives a nonzero bounded sequence.
The continuous-time interpolation and matrix measure of
[156](156_last_failure.md) are further steps.
