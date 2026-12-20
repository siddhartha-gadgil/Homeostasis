# A dynamic square-root law and the cost of slow modulation

Use [154](154_periodic_threshold.md) and put $\gamma=Yv$.
Fix positive baseline rates and E. Write
\[
 m=\epsilon^2,\quad R=S+\epsilon\delta,\quad
 k_t=k+\epsilon\kappa(t),\quad b_t=b+O(\epsilon).
\]
The detuning $\delta$, the T-periodic waveform $\kappa$ and the
scaled T-periodic changes of b are uniformly bounded.

**Theorem.** On the attracting response, uniformly in time and period,
\[
 y(t)=R-\epsilon Z(\epsilon t)+O(\epsilon^2),\qquad
 X(t)=\epsilon v Z(\epsilon t)/\gamma+O(\epsilon^2),
\]
where Z is the unique positive $\epsilon T$-periodic solution of
\[
 Z'=\gamma(E+S)+\beta v_a Z
            (k\delta+S\kappa(\tau/\epsilon)-k Z)
\]
in slow time $\tau=\epsilon t$. At unit rates and $E=1$,
$v_a=4/21,\gamma=8/21$ by normalizing
$(1,1,1/2,1/2,1/2,1)$, in coordinate order $(a,z,t,h,c,r)$.
Thus $Z'=2(8+Z(\delta+\kappa-Z))/21$ with the same time argument.
With no forcing and zero detuning the deficit coefficient is $2\sqrt2$.

**Proof.** At either extremum of u the identity of 154 is
\[
 0=\epsilon^2(E+R)-\epsilon^2u+
       \beta q_a u (O(\epsilon)-k_t uYq).
\]
Since $q=v+o(1)$, the positive root is between fixed positive
multiples of $\epsilon$. Hence $m/u=O(\epsilon)$ and the stable
convolution of 154 improves to $q=v+O(\epsilon)$. Substitute
$\widetilde Z=\gamma u/\epsilon$ in the u equation. Its slow-time
derivative equals the stated right side at $\widetilde Z$ plus
$O(\epsilon)$ with no derivative of a waveform. Write the right
side as $A_0+gZ-B_0 Z^2$ with $A_0,B_0>0$. Small and large
positive constants trap a periodic solution. The logarithmic
derivative $A_0/Z+g-B_0 Z$ has derivative in $\log Z$ at most
$-2\sqrt{A_0 B_0}$. This proves uniqueness and, at extrema of the
periodic log ratio, $\log(\widetilde Z/Z)=O(\epsilon)$. The two
expansions follow.

## Dependence on frequency

**Theorem.** Set $\kappa(t)=K(\omega\epsilon t)$ with K a fixed
nonconstant smooth function of period one. In phase $s=\omega\tau$
write $g(s)=\beta v_a(k\delta+SK(s))$. The mean of Z decreases
strictly with $\omega>0$, with limits
\[
 \lim_{\omega\downarrow0}\langle Z\rangle=\langle r(g)\rangle,
 \qquad
 \lim_{\omega\to\infty}\langle Z\rangle=r(\langle g\rangle),
 \qquad r(g)=\frac{g+\sqrt{g^2+4A_0B_0}}{2B_0}.
\]
Thus a slower waveform produces a larger leading mean loss of free
OmpR-P. This compares the leading coefficients, and gives a strict
ordering at sufficiently small growth for any two distinct fixed
scaled frequencies. Rapid changes in b alone have no first-order
effect in this scaling, nor do slow ones.

**Proof.** Apply the symmetric periodic matrix idea of
[Liu, Lou and Song](https://doi.org/10.1137/20M1320973).
Here is a direct two-dimensional verification. Put
$c_0=\sqrt{A_0B_0}$ and
\[
 H(s)=\begin{pmatrix}g(s)&c_0\\ c_0&0\end{pmatrix}.
\]
Let p and q be positive periodic columns satisfying
$\omega p'=Hp-\lambda p$ and $-\omega q'=Hq-\lambda q$,
$q^\top p=1$. These follow from the simple Perron eigenvalue of
the positive period matrix and its left and right vectors, propagating
q backwards. Smooth dependence follows by simplicity. Taking a ratio
gives $Z=\sqrt{A_0/B_0}\,p_1/p_2$ and integrating the logarithmic
second equation for p gives $\lambda=B_0\langle Z\rangle$.

Differentiate the p equation in frequency, pair with q and integrate
by parts. With $V_i=p_i q_i$, $w_i=\log(p_i/q_i)$ this gives
\[
 \lambda'=-\langle q^\top p'\rangle
 =\tfrac12\langle V_1'(w_1-w_2)\rangle
 =\frac{c_0}{2\omega}\left\langle
 (p_2q_1-p_1q_2)\log\frac{p_1q_2}{p_2q_1}\right\rangle\le0.
\]
Equality would make p and q proportional pointwise, so the forward
and backward ratio equations force their common ratio to be constant,
impossible for nonconstant g. As frequency increases without bound,
the phase derivative of Z is $O(1/\omega)$ and averaging gives the
second limit. As frequency decreases to zero the instantaneous root
has slow-time log derivative $O(\omega)$, so the log ratio estimate
above gives the first limit.
