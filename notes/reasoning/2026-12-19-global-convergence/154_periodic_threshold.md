# A periodic threshold theorem without rate restrictions

**Theorem.** Fix any positive reaction rates and E, and let S be
the closed set point. For $|R-S|$, growth $m\ge0$ and the sup norms
of T-periodic perturbations of b and k sufficiently small, uniformly
over periods and smooth waveforms, the following hold.

* At positive growth there is a unique positive T-periodic response
  attracting every nonnegative start.
* At zero growth prescribe the totals. Linearize on the class at
  the stationary all-phosphorylated point. If its principal Floquet
  exponent is nonpositive every start converges to that point.
  If positive, a unique positive T-periodic response attracts every
  other start.

This allows periodic changes of the associations at the threshold
where [153](153_periodic.md) loses its local contraction argument.
The test at zero growth concerns amplification of a rare active
fraction over a full cycle.

## Ordering and shape estimates

Write $X=(a,z,t,h,c,r)$ on prescribed totals, $u=WX$ as in
[04](04_execution_trace.md), $K$ the unperturbed closed threshold
matrix at zero. Thus $WK=0$ and $K$ is irreducible Metzler.
Write v for its positive null vector with $Wv=1$. All nonnegative
whole solutions on the prescribed class have $u=o(1)$ uniformly
as the perturbations, growth and distance to threshold tend to
zero. Otherwise translations and compactness give a nonzero whole
solution at the limiting threshold, excluded in 04. This applies
in particular to limits from unprescribed initial totals at positive
growth.

For two whole solutions of the same equation, variation of constants
on the stable space $\ker W$ gives
\[
                  |\Delta X|\le C|\Delta u|.
\]
Indeed the difference solves $K\Delta X+o(1)\Delta X$ as its
derivative. As in 04, weight its past by $\exp(\gamma t)$ for
$t\le0$ with $\gamma$ below the stable decay rate. Integrate the
u difference backwards from zero and the stable component forwards
from minus infinity. The weighted supremum is bounded by
$C|\Delta u(0)|$ plus $o(1)$ times itself. Translate the estimate
to any time. Distinct solutions therefore stay strictly ordered in
u, and $|(\Delta u)'|\le o(1)|\Delta u|$.

For $u>0$ put $q=X/u$, $Yq=q_r+q_c+q_h$, and write $k_t$ for
the modulated association constant. The exact drift is
\[
 d=(\log u)'=\frac{m(E+R)}u-m+
           \beta q_a(k_t R-kS-k_t uYq).
\]
Here $m/u=o(1)$ since $u'\ge m(E+R)-o(1)u$ integrated from the
past gives this bound. Thus $d=o(1)$. The shape q lies in a fixed
compact simplex and satisfies
\[
 q'=Kq+G(t,q,u,m/u).
\]
In fact substitute $uq$ into the quadratic field, divide by u and
subtract $dq$. The constant source gives $(m/u)(E e_z+R e_r)$.
Consequently G and its q derivative are uniformly small there at
these arguments, and its derivatives in the last two arguments are
bounded. Integrating on $\ker W$ gives $q=v+o(1)$.

For two positive whole solutions the same convolution yields
\[
       |\Delta q|\le C\left(1+\frac m{u_1u_2}\right)|\Delta u|.
\]
Indeed the forcing difference is bounded by $o(1)|\Delta q|$
plus a constant times the displayed right side. That right side
grows backwards at most as $\exp(o(1)|t|)$ relative to its current
value by the bounds on d and $(\Delta u)'$. The weighted supremum
argument absorbs the first term. At zero growth include also the
solution $u=0$ with q given by the normalized principal periodic
direction of the boundary linearization. Its period map before
normalization is strictly positive by the fixed irreducible reaction
graph. Put $m/u=m/(u_1u_2)=0$ in this comparison. Its value of d
is the logarithmic derivative of the W amplitude of the linear
solution, with mean the principal Floquet exponent.

The exact drift now implies, for $u_2>u_1$ and some fixed $c_0>0$,
\[
 d_2-d_1\le -c_0\left(1+\frac m{u_1u_2}\right)(u_2-u_1).
\]
Indeed the direct loss coefficients are $E+R$ for the reciprocal
term and $\beta k_t q_a Yq$ for the linear term, both bounded
below. The shape correction is $o(1)|\Delta q|$.

## Period map

Two distinct positive periodic solutions are impossible by integration.
At zero growth a positive periodic solution requires positive boundary
exponent by the same comparison. Conversely, if that exponent is
positive, no nonexceptional start can tend to the boundary point.
Otherwise q approaches the normalized principal direction. On the
tail both shapes solve the same normalized linear equation up to
a vanishing forcing from u. The stable convolution for their
difference on $\ker W$ absorbs the small Lipschitz term, giving
zero limiting difference. Hence the mean logarithmic growth tends
to the positive exponent, a contradiction.

The omega set sampled at multiples of T lies on prescribed totals,
and the period map acts on it bijectively, preserving strict order
in u by the whole-solution estimate. Its minimum and maximum are
therefore fixed. At positive growth both are positive, hence equal.
At zero growth only the case of zero minimum and positive maximum
needs discussion. Every intermediate point of this set strictly
increases in u in one period by the logarithmic comparison with
the maximum solution. Thus for any level strictly between the two
extremes the compact portion at or above that level maps strictly
above it. By compactness the sampled trajectory once sufficiently
late cannot cross that level downwards, contradicting the two
extremes. This proves convergence at sampled times and hence at
every phase by continuous dependence.
