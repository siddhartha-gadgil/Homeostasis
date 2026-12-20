# Testing the transfer correlation before closing the circuit

The proof of [94](94_two_correlations.md) separates two signs
for the product of free p and r deviations. The positive sign
there does not use the transfer binding law. Can we dispense
with the slow phosphorylation assumption by proving this same
positive sign using all the other balances?

The answer is **no**, even with arbitrarily small periodic
perturbations of an equilibrium at zero dilution. In contrast,
allowing the output complex to retain its dynamics while equilibrating
the nucleotide chain preserves the strict sign in linear response.
This identifies a specific limitation of a possible separation
argument. The periodic solutions below require external forcing
and do not give an autonomous counterexample.

## Prescribing the transfer complex

Use the [closed flux normalization](15_four_stage.md). A capital
letter denotes the amplitude of a ratio perturbation at frequency
one, with $s=\mathrm i$ and lowercase equilibrium capacities.
Write C for the prescribed transfer complex ratio amplitude.
The retained equations are
\[
\begin{aligned}
 s(aA+hH)&=q(Z-A),&
 zsZ&=q(A-Z)+C-Z+d(T-Z),\\
 tsT&=(1+d)(Z-T),&
 hsH&=(1+n)(A+Y-H),\\
 sU&=C-H,\qquad
 U=yY+hH,\qquad X=aA+zZ+tT+hH .
\end{aligned}
\]
By the totals the free amount amplitudes are $-X-cC,-U-cC$.
This is a test of the real part of a frequency response, as in
[32](32_port.md). The distinction between such an unweighted
test and more general multipliers is discussed in the
[Zames--Falb survey](https://personalpages.manchester.ac.uk/staff/joaquin.carrasco/Carrasco16.pdf).

Take $a=z=h=c=d=n=1/16,\ q=1,\ t=16,\ y=1/4$, with the two
other free capacities and transfer dissociation ratio all one.
For $C=1$ the [exact calculation](computations/verify_driven_correlation.py)
gives
\[
          \Re((X+c)\overline{(U+c)})
             =-\frac{3163727335070943}{95895847720984832}.
\]
It checks the five balances and verifies that the homogeneous
five-state linearization is Hurwitz by the leading Hurwitz minors.
For the nonlinear retained equations prescribe the transfer
ratio $1+\epsilon\cos t_{\rm flux}$. The period map has no
eigenvalue one at the unforced equilibrium. By the implicit
function theorem its nearby fixed point varies smoothly in
$\epsilon$, with first derivative given by the displayed harmonic
response. The free species recovered by the totals remain
positive by continuity. Their mean deviation product is the
displayed number times $\epsilon^2/2+O(\epsilon^3)$, hence
strictly negative for sufficiently small nonzero forcing.
Differentiating the totals restores the two free balances with
the net association input prescribed by the transfer complex
equation. Only the mass-action law for that input was discarded.

## Keeping output binding dynamic in the four-dimensional limit

Use the limiting fast nucleotide fractions of
[61](61_area.md), with transfer complex still dynamic. The three
unbound nucleotide states now move in their fixed proportions.
Write a for their combined equilibrium amount and A for their
common ratio perturbation. Use the same output equations as above,
$X=aA+hH$, $sX=C-A$. Arbitrary positive frequency is covered by
multiplying every equilibrium capacity by that frequency. Put
$e=h/(1+n)$, so $0<e<h$. A spanning choice of amplitudes is
\[
 H=1+s(a+y),\quad A=1+sy(1+es),\quad
 Y=(1+es)H-A,\quad C=A+sX .
\]
Indeed subtracting the pool equations gives
$(1+s(a+y))A=(1+sy(1+es))H$.

The same symbolic checker shows that the constant, linear and
quadratic coefficients in c of
$\Re((X+cC)\overline{(U+cC)})$ are bounded below respectively by
\[
                      h^2y^2,\qquad -ehy,\qquad h^2 .
\]
For the last two coefficients it first removes respectively
$a(1-ey)^2$ and $(1+a^2)(1-ey)^2$, then checks the remaining
inequalities by nonnegative coefficients after $h=e+b$.
Thus the product is at least
$h^2 y^2-cehy+c^2h^2>0$.
This linear calculation allows arbitrary binding residence on
the output side. The corresponding nonlinear sign and its
compatibility with the second sign at finite transfer rates remain
to be proved.
