# A catalytic dilution threshold by a finite area norm

For all positive rates and totals, convergence from every nonnegative
start holds if
\[
                            4m\ge J+O .
\]
This halves the [elementary bound](64_turnover.md). In particular
if the final transfers in both directions have the same catalytic
rate, dilution at half that rate suffices irrespective of every
other rate and both abundances. The estimate concerns the specified
ODE, without assuming physiological values for these rates.

## Smaller steps at twice the frequency

Use the [area representation](63_copy.md), in which each update
matrix U acts by $G=\wedge^2 U$ on the fifteen pair determinants.
Give the two catalytic clocks J and O twice their old intensities
and replace each of their area updates by
$(\mathrm{Id}+G)/2$. Every other clock is unchanged. The expected
area still follows the undiluted part of the tangent area equation
since $2((\mathrm{Id}+G)/2-\mathrm{Id})=G-\mathrm{Id}$.

There is a single norm for which all unchanged steps have operator
norm at most one and each new catalytic step has operator norm at
most $5/4$. Indeed let $(d,v)$ run over the rows of
[catalytic.txt](computations/catalytic.txt), with d the first
integer and v the remaining fifteen in lexicographic pair order.
Take the maximum of
\[
                      |v X|/(5/2)^d
\]
on area vectors X. The list includes every coordinate at depth zero.
The [exact checker](computations/verify_catalytic.py) proves for
each row the inclusion
\[
        w=\sum_i a_i v_i,\qquad
        \sum_i |a_i|(5/2)^{d_i}\le (5/2)^n ,
\]
where $(w,n)=(vG,d)$ at ordinary steps and
$(v(\mathrm{Id}+G),d+1)$ at the two catalytic steps. Dividing by
two in the latter case proves the claimed bound.

Apply the Poisson moment formula as in 64. The bound on the
expected norm over one unit of time, including dilution, is
\[
              \exp\big(2(J+O)(5/4-1)-2m\big)\le1 .
\]
Again the word N,A,C,F,I without other events kills all areas,
giving strict contraction including at equality. The rest of the
argument is unchanged.

## Reproduction

The construction follows the idea of an
[invariant polytope algorithm](https://arxiv.org/abs/1502.01192),
applied to the dual area maps. Start with coordinate rows at depth
zero and add images violating the displayed inclusion, identifying
opposite signs. Verification is independent of this search procedure.
From the computations directory run

    python3 verify_catalytic.py

with assertions enabled, NumPy, SciPy and SymPy. The checker imports
the update matrices from the separate verification of 63, tests direct
inclusions using the list and coordinate rows, and groups identical
remaining targets at their most demanding depth. Linear programming
only selects a support. Each target is reconstructed over the rationals
with its full sign and cost checks.

The stored certificate has 2,071 rows. The exact reconstruction
passed for all 7,510 distinct targets requiring a solve. The norm
calculation is computer assisted. The probability and convergence
arguments are analytical.
