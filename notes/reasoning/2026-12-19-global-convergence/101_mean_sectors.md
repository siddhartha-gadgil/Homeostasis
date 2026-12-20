# Four averaged binding inequalities leave a periodic path for every closed positive equilibrium

The [weighted area proof](100_weighted_exchange.md) takes three
rates large. To retain all residence times one might use the signs
of both association laws in an integral quadratic constraint, as
in [feedback gain analysis](https://arxiv.org/abs/2211.09434).
There is a universal obstruction to a particular such relaxation.
It applies even if one also checks the exact mean fluxes.

**Proposition.** Fix arbitrary positive rates and a closed class
with a positive equilibrium. Allow the two forward association
fluxes to be independently prescribed positive functions. Retain
all other balances, both totals, the two mass-action laws in
period average, and the four averaged inequalities below. There
exist nonconstant positive periodic paths arbitrarily close to
equilibrium satisfying all these requirements, with every inequality
strict. This holds also at sufficiently small positive growth for
the same rates and target totals.

This is a limitation of an approach to the proof. The paths do
not satisfy the instantaneous association laws. In particular
this gives no autonomous counterexample.

## Relaxation

Use [04](04_execution_trace.md) and deviations from equilibrium
denoted by $\Delta$. Write $P=\Delta p,\ R_1=\Delta r,\ Y=\Delta y$,
$C_1=\Delta c,\ H=\Delta h$. The two association flux deviations are
\[
 L_c=C_1'+(I+J+m)C_1,\qquad L_h=H'+(N+O+m)H .
\]
Write brackets for a period average. The four necessary inequalities
for a periodic orbit are
\[
 \begin{aligned}
 [P(L_c-bp_* R_1)]&\ge0,&[R_1(L_c-br_*P)]&\ge0,\\
 [\Delta a(L_h-ka_*Y)]&\ge0,&[Y(L_h-ky_*\Delta a)]&\ge0 .
 \end{aligned}                                                   \tag{1}
\]
For example the first integrand equals $brP^2$ under the full
equations. The last equals $kaY^2$. Each inequality uses one
reactant as a time-varying nonnegative gain and the equilibrium
value of the other in the complementary term.

## A single harmonic

First put $m=0$. Use the same deviation symbols for complex
amplitudes, so the physical harmonic is the real part after
multiplication by $e^{i\omega t}$. Take $s=i\omega$ and set
\[
 H=1,\qquad Y=-M+iO/(2\omega),\qquad
 C_1=\frac{O/2+s(1-M)}J.
\]
Then $s(Y+H)=JC_1-OH$. Determine the nucleotide amplitudes by
\[
 (s+A)\Delta a=B\Delta z-sH,\quad
 (s+B+C)\Delta z=A\Delta a+D\Delta t+JC_1,\quad
 (s+D+F)\Delta t=C\Delta z .
\]
This block is invertible near zero since at zero one successively
recovers $F\Delta t=JC_1$, then $\Delta z,\Delta a$.
Recover $P=-\Delta a-\Delta z-\Delta t-H-C_1$ and
$R_1=-Y-H-C_1$. The two totals restore the other balances.

At fixed M the nucleotide amplitudes tend to strictly positive
real values independent of M as $\omega\downarrow0$.
Put $\eta=O/2$, $a_0=(\Delta a)(0)$ and $P_0=P(0)<-1$.
For any analytic amplitude T here with real Taylor coefficients
$T_0,T_1,\ldots$ in s,
\[
 \lim_{\omega\downarrow0}\Re(\overline Y T)=-M T_0+\eta T_1 .
\]
The first-order coefficient of $C_1$ has slope $-1/J$
in M. The corresponding slopes for the three nucleotide
amplitudes are their constant terms times $-1/\eta$, by linearity
in the input $JC_1$ and independence of H from M. For P the
slope is $-(P_0+1)/\eta$ since H is constant. Hence the limits
of $\Re(\overline{R_1}P)$, $\Re(\overline{R_1}L_c)$ and
$\Re(\overline Y\Delta a)$ have respective slopes
$2P_0+1,2(I+J)\eta/J,-2a_0$.
Twice the first three averages in (1) therefore have limits
affine in M with strictly positive slopes
\[
 -bp_*(2P_0+1),\quad 2(I+J)\eta/J-br_*(2P_0+1),\quad 2ka_*a_0 .
\]

For the fourth use $\alpha,\beta,\tau$ from 04 and
\[
 T=(1+\alpha)\Delta a+\Delta z+\tau\Delta t+(\alpha+\beta)H .
\]
The same differentiation as in the shifted integrator, leaving
the association flux free, gives
$\beta(L_h-ky_*\Delta a)=s(T-Y)$ since $k\beta y_*=A\alpha$.
Thus twice the fourth average tends to $\eta T_0/\beta>0$.
Choose M sufficiently large and then fix $\omega>0$ sufficiently
small. All signs are strict.

## Restoring the mean laws

Multiply this harmonic by $\epsilon>0$. Add constant deviations
solving the retained linear balances. They are parameterized by
$C_1$ and Y at frequency zero, with $H=JC_1/O$.
Impose the two scalar conditions
\[
 [L_c-b(p_* R_1+r_*P+P R_1)]=0,\quad
 [L_h-k(a_*Y+y_*\Delta a+\Delta a\,Y)]=0 .
\]
The derivative with respect to the two constant parameters is
invertible at zero. A kernel element would be a fixed-class zero
eigenvector of the full equilibrium linearization, excluded by
[local stability](../2026-12-19-growth-stability/05_final_manuscript.md).
The implicit function theorem supplies corrections of order
$\epsilon^2$ because the harmonic has mean zero. Their contribution
to (1) is only of order $\epsilon^4$. All concentrations and both
prescribed fluxes stay positive for sufficiently small amplitude.

The equilibrium and this construction continue to small positive m.
Use $s+m$ in place of s in the homogeneous deviation balances,
solving $(s+m)(Y+H)=JC_1-OH$ for $C_1$ in the harmonic and for
H in the constant correction. Invertibility and the strict harmonic
signs persist by continuity.

Thus even a single frequency defeats a nonnegative combination of
the four tests. A further attack must retain additional information,
for instance the size of the gains relative to the other species,
or correlations of the association residuals with the state.

The [symbolic check](computations/verify_mean_sectors.py) verifies
the shifted identity and the limiting harmonic products.
