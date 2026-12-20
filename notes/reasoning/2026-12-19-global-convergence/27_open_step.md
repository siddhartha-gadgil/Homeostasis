# The remaining global step and a second exact obstruction

The [boundary reduction](04_execution_trace.md) and
[local stability theorem](../2026-12-19-growth-stability/05_final_manuscript.md)
reduce the remaining global question to exclusion of a compact interior
invariant set disjoint from equilibrium. This is open even at zero
dilution for unrestricted positive rates and totals. No autonomous
counterexample has been found. The two obstructions below concern
**driven** systems only.

## A tempting extension of the frequency argument

Use real positive ratios in [the closed normalization](15_four_stage.md),
ordinary invariant averages in brackets, and $\eta=h/(1+n)$.
The [frequency certificate](22_frequency.md) proves a strict sign
for the linear analogue of
\[
 Q=[(A_1-H)(C_1-H)+A_1 D-\tfrac12(C_1-H)^2].
\]
In the linear argument, omitting the law $V=A_1Y$ gives $Q>0$
on every nonzero harmonic. Using the omitted law and the output
balance gives $Q\le0$. For finite amplitudes retain all balances
except possibly $U=PR$. Write $B=C_1-H$, so $B=yY'+hH'$.
Then
\[
 \begin{aligned}
 Q&=y[(A_1-H)Y']-\tfrac12[B^2]\\
  &=\tfrac y2[A_1'(Y-1)^2]+\eta[H'B]-\eta h[(H')^2]-\tfrac12[B^2]\\
  &\le \tfrac y2[A_1'(Y-1)^2]
                  -\left(\tfrac12-\frac{\eta}{4h}\right)[B^2].
 \end{aligned}
\]
Indeed $[A_1D]=-h[A_1 H']$ by the sum balance, and
$A_1-H=A_1(1-Y)+\eta H'$. The first term on the last line is
cubic and disappears from the frequency calculation.

## A sign reversal with the output binding law retained

Choose all eight equilibrium amounts and $q,d,i,n$ equal to one.
We allow **two** external inputs, the exchange current D and the
transfer association ratio U, in place of $D=A_1-Z$ and $U=PR$.
Take small fixed $0<e<1$, slow time $\tau=\omega t$, and let
\[
 Y=(1+e\cos\tau)^{-1},\qquad H=1+e\sin(2\tau).
\]
Primes still denote derivatives in t. Set
\[
 A_1=(H+H'/2)/Y,\quad C_1=H+Y'+H',\quad
 D=-A_1'-H',\quad U=C_1+C_1'/2 .
\]
Use the unique periodic solution of
\[
                   Z'=D+C_1+T-2Z,\qquad T'=2(Z-T).
\]
This two-state linear system has negative trace and positive
determinant. Set
\[
              P=6-A_1-Z-T-C_1-H,\qquad R=4-C_1-Y-H .
\]
All variables other than the signed current are positive for small
enough e uniformly for $0<\omega\le1$: the inputs differ from
their constant values by $O(e)$ in supremum norm and the stable
linear system has finite integral gain. Even the exchange current
can be implemented in these equations by positive exchange fluxes
$Z+D$ and Z. All balances hold, including $P'=T+C_1-2U$ and
$R'=H+C_1-2U$ by differentiating the two totals. The mean values
of $H,C_1,U,A_1,Z,T,A_1Y$ are exactly one, by Fourier orthogonality
for $A_1$ and the balances for the others.

In the first identity for Q the term in $B^2$ has order
$\omega^2$. Writing a dot for differentiation in slow time gives
\[
 \begin{aligned}
 Q&=\omega[H(1/Y-1)\dot Y]+O(\omega^2)\\
  &=2\omega e^3\left[
       \frac{\sin^2\tau\cos^2\tau}{(1+e\cos\tau)^2}\right]
       +O(\omega^2)>0
 \end{aligned}
\]
for sufficiently small positive frequency. The constant part of H
multiplies the derivative of $\log Y-Y$, which integrates to zero.
Thus the upper sign cannot follow from the output equations, the
two totals and the remaining balances with these currents external.
Prescribing
$Z=A_1-D$ as well would generally violate its differential equation.
A [stronger construction](28_exchange_obstruction.md) solves that
equation with the exchange law retained and only U external. It still
reverses the sign.

## What would still suffice

The complementary [driven example](22_frequency.md) retains the
exchange and transfer laws, removing only the output binding law.
It disproves a particular inequality for the intermediate flux U,
even close to equilibrium. In that setting a possible stronger
target is strict positivity, on all nonconstant compact interior
invariant motions with the output binding law removed, of
\[
       [A_1\log(C_1/H)-(h/a)D\log H].
\]
Indeed $\log v\le2(\sqrt v-1)$, so this would imply positivity of
the square-root expression in that note. Its quadratic term for a
harmonic has precisely the strict sign of the frequency certificate.
The autonomous balances force nonpositivity. Neither the finite
amplitude logarithmic inequality nor the weaker square-root inequality
has been established. In particular the exact checks for the
linearization do not justify replacing either product by its first
variation over a compact invariant set.

The [derivative method](23_derivative.md) gives another route when
free regulator effectively stays constant. For arbitrary r its
convolution argument fails to apply to the input PR. Even if the
closed problem were settled by one of these routes, an extension
to balanced growth would still have to include the extra source
and dilution terms. The [uniform large-complex theorem](26_uniform_growth.md)
treats these terms in one regime with fixed compactness hypotheses.
