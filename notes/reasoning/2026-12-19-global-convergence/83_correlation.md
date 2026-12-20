# Free regulator and phosphorylated sensor at zero output

This gives a replacement for the transfer graph in the first
frequency test of [44](44_fast_limits.md). It allows the
mass-action transfer reaction to retain its dynamics. The zero
output in the title refers to a limiting trajectory with free
OmpR-P equal to zero. Its dephosphorylation complex can have
positive concentration and its phosphorylation flux can be
positive.

## Correlation lemma

Use absolute deviations divided by a common scale. Write
$P,L,H,U$ for deviations of free phosphorylated sensor, free
regulator, dephosphorylation complex and transfer flux $j=Jc$.
Assume bounded Lipschitz whole-line solutions with the linear
balances and totals in 44, free output deviation zero and
transfer residence time $\lambda=1/J\ge0$. Thus the transfer
complex deviation is $\lambda U$. Here the limit $\lambda=0$
is allowed. With $\alpha=O+m$,
\[
                H'=U-\alpha H,\qquad L=-H-\lambda U .
\]
In place of the static transfer graph assume
\[
 d\big((\rho_*+\nu L)P+\kappa p_*L\big)=U+\tau U',\qquad
                0\le\tau\le\lambda,\quad d>0 .                \tag{1}
\]
Here $\rho_*>0$, $\kappa,\nu,p_*,h_*\ge0$,
$d p_*\rho_*=\alpha h_*$, and
$\kappa h_*+\nu H\ge0$. Assume $\rho=\rho_*+\nu L$ is bounded
away from zero. In the application $\kappa=1/R$,
$\nu=M/R$ for deviation scale M, $\rho=r/R$,
$\tau=1/(I+J+m)$ and $d=bRJ/(I+J+m)$, all taken in the limit.
The formula includes the linearized case $M\to0$ and $\kappa=0$
when the total regulator diverges.

**Conclusion.** Every such trajectory has all deviations zero.

## Nonlinear sign

First take $\lambda>0$. Put
\[
 c_0=1+\lambda\alpha,\quad
 \gamma=(1-\tau/\lambda)/\lambda,\quad
 A_0=\alpha-\gamma c_0,\quad B_0=\gamma+d\kappa p_* .
\]
Elimination of U in (1) gives
\[
 L=-c_0 H-\lambda H',\qquad
 d\,P L=\frac{(A_0 H-B_0L)L}{\rho_*+\nu L}
                 -\frac{\tau}{\lambda}\frac{LL'}{\rho_*+\nu L}.
\]
The last term is a derivative of a bounded primitive in L.
At fixed H the first fraction, regarded as a function of L,
is concave on the interval from $L_0=-c_0H$ to L. Indeed
$\rho_0=\rho_*+\nu L_0$ is bounded away from zero since
$\rho_0+(\lambda/c_0)\rho_0'=\rho$ and the bounded past
solution is a probability average. The second derivative at x is
\[
 -2\rho_* (B_0\rho_*+\nu A_0 H)/(\rho_*+\nu x)^3,\qquad
 B_0\rho_*+\nu A_0 H=
       \gamma\rho_0+\alpha(\kappa h_*+\nu H)\ge0 .
\]
In the tangent upper bound at $L_0$ the linear term is a function
of H times $-\lambda H'$, again a derivative of a bounded primitive.
The value at the tangent point is
\[
              -\frac{c_0(\alpha+d\kappa p_* c_0)H^2}{\rho_0}.
\]
When $\lambda=0$, $L=-H,\tau=0$ and the same conclusion follows
directly from (1), with $c_0=1$ and derivative term $-HH'/\rho$.
Consequently there are a continuous bounded primitive B depending
on H,L and a constant $b_0>0$ such that
\[
                       P L\le B'-b_0 H^2 .                    \tag{2}
\]
This argument adapts the tangent method of [12](12_large_enzyme.md)
to the opposite binding reaction. The [symbolic checks](computations/verify_correlation.py)
verify the identities.

## Linear sign

The linear sensor subsystem on $a,z,t$ is transient with inputs
$-H'$ into a and U into z, and $H=(\partial+\alpha)^{-1}U$.
Thus P and L are proper stable filters of U by the totals.
Their real cross product is nonnegative at every frequency.
Indeed the first sign in 44 is for $(sP)(sL)$, $s=m+\partial$.
Divide its symbol by $m^2+\omega^2$ off zero and apply continuity
at zero. For zero residence use the [specialized check](computations/verify_switch_barrier.py)
in 81. The sign requires no assumption on a transfer graph.

Truncate U to $[-T,T]$. Plancherel gives nonnegative integral of
the two filtered outputs multiplied together. Compared with the
integral of PL over this interval, the error is bounded uniformly
by exponential memory and boundedness of the signals, including
the output tail to the right. Thus (2) implies $H\in L^2(\mathbb R)$.
Uniform continuity gives $H\to0$ at both ends. Also $H'\to0$
by uniform continuity of $H'=U-\alpha H$, so U and all filtered
outputs tend to zero. The truncation errors now tend to zero by
the same exponential bounds, and the endpoints of B agree in
the limit. Repeating the inequality gives $\int H^2=0$, which
forces U and every remaining deviation to vanish.
