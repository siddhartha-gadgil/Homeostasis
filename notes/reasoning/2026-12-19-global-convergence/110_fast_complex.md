# Fast transfer complex kinetics and a bounded parameter region

**Theorem.** In [physical notation](04_execution_trace.md) fix a
compact positive range for $N/F$. There exist $\epsilon>0$ and
$K<\infty$ such that for $A/F,B/F,C/F,D/F,O/F$ within $\epsilon$
of one, global convergence holds if
\[
                    \max(J/F,I/F,bE/F)\ge K .
\]
There is no restriction on k, R or dilution. Use the closed boundary
convention of 04.

This allows the complex to form rapidly while releasing phosphate
slowly, or to turn over rapidly while forming slowly. Loss of free
reactants can make a large bimolecular constant alone misleading.
The proof controls variational relaxation even at depletion.

**Corollary.** In this neighbourhood normalize $E=F=1$.
Any failure requires $k,R,J,b$ in compact positive intervals
and $m,I$ bounded above. Indeed [107](107_regulator_excess.md)
bounds k and R on both sides and bounds $J,bJ/(I+J)$ below.
Use [40](40_diameter.md) for m. These compactness conclusions
give no numerical parameter box.

## The five slow rows

Use $d,X,t,h,P$ of [108](108_rapid_area.md). In this section all
five denote tangent entries, in the displayed order. At the six
equal rates the generator with dilution and binding corrections
removed is
\[
 A_0=\begin{pmatrix}
 0&0&1&-1&0\\
 -3&-3&0&0&2\\
 1&1&-2&0&-1\\
 0&0&0&-1&0\\
 0&0&1&0&0
 \end{pmatrix}.
\]
Add $-m\,{\rm Id}$ and nonnegative multiples of $S_i-{\rm Id}$,
where the five maps $S_i$ separately replace
\[
     h\gets-d-X-t,\quad h\gets d-P,\quad h\gets0,\quad
     P\gets0,\quad P\gets d .
\]
The first three rates are $ky,ka,N$ at actual concentrations.
The last two rates, denoted g,v, will come from eliminating c.
We claim uniform exponential decay on the exterior square for
**any** measurable coefficients in a bounded nonnegative interval.

Use the norm whose ball is the symmetric convex hull of the 646
integer vectors in the [data](computations/fast_complex.json), in
lexicographic pair order. The [exact checker](computations/verify_fast_complex.py)
verifies full dimension and invariance under all five $\wedge^2 S_i$
and $\mathrm{Id}+A_0^{[2]}/5$. To find the vectors we started with
the coordinate basis and three times the neutral area of
[109](109_release_reset.md) in these coordinates, including reset
images. We adjoined images outside the current symmetric hull and
pruned redundant generators. Only the final integer data and the
supports of convex representations enter the check. For each of
2270 distinct nonzero images the checker recovers rational weights
and checks every coordinate, nonnegativity and sum at most one.

In particular $e^{u A_0^{[2]}}$ is nonexpanding for $u\ge0$
by the exponential series after shifting by $5\,{\rm Id}$.
It tends to zero since the characteristic polynomial of $A_0$ is
\[
             x(x+1)(x^3+5x^2+6x+1)
\]
with simple zero and all other roots strictly in the left half-plane.
Choose L so its norm is at most $1/2$ at L.
On areas the reset terms are their rates times
$\wedge^2 S_i-{\rm Id}$ by rank one. Drop the scalar dilution loss.
Expand by variation of constants using the base semigroup times
the exponential of minus the integrated sum of rates, iterating
the remaining positive-rate reset terms. The scalar weights sum
to one by the same expansion with all operators replaced by one.
Every product is nonexpanding. The term without resets has weight
at least $e^{-ML}$ when M bounds the sum of rates. Thus on each
interval of length L we gain a factor at most $1-e^{-ML}/2$.
This proves the claim.

## Applying the area estimate

Take putative failures with ratios approaching equality and the
maximum in the theorem diverging. Normalize $E=F=1$. Use the
bounds of 107 and 40 and the compact invariant sets of 36 as in
108. Take subsequences throughout. Write $D_c=I+J$.
The five slow tangent rows at the actual rates are the first
three reset system above with an additional $-J\delta c$ in
the P row and a uniformly vanishing matrix perturbation, by
the balances of 108. Here we restore delta signs for variations.
Exactly
\[
 (\partial+m)\delta P=\delta t-J\delta c,\qquad
 (\partial+m)\delta c=br\delta P+bp(\delta P-\delta d)
                  -(D_c+b(p+r))\delta c .
\]
We compare maps on any fixed interval $[0,T]$ on unit initial
variations. All errors below are uniform on the invariant sets.

### Bounded J

We have $\inf(D_c+b(p+r))\to\infty$. This is immediate for
diverging I. Otherwise take bounded I and diverging b. The
absolute trajectories have uniformly Lipschitz $P,W,d,X,t,h$,
where $W=r+c$, because j is bounded. Also
$\int pr=O(1/b)$ on unit intervals by the c equation, and
$\min(p,r)$ has bounded upward speed by the two free balances.
Thus $\min(p,r)\to0$ uniformly as in 108. In particular
$c=\min(P,W)+o(1)$, so all concentrations have locally uniform
translate limits. In these limits a point with $p=r=t=h=0$
is impossible. Indeed t at its minimum forces $z=0$, and z
then forces $a=c=m=0$ by the positive lower bound on J.
This violates the sensor total. Thus when $p+r$ is sufficiently
small, $t+Oh$ is uniformly positive. At a minimum of $p+r$
on the compact set,
\[
            2bpr=t+Oh+mR+2Ic-m(p+r).
\]
If the minimum tends to zero this forces $b(p+r)$ to diverge
there, proving the assertion.

Let $\lambda,\eta$ be the outputs of the scalar filter
$\partial+D_c+m+b(p+r)$ inverted from zero on inputs br and bp.
They are nonnegative with sum at most one. Then
\[
 \delta c=\lambda\delta P+\eta(\delta P-\delta d)+e .
\]
All entries are bounded on the fixed interval by comparison in
the c row and Gronwall in the five slow rows, whose derivatives
are consequently bounded. The error e has the same scalar loss
and bounded forcing from the slow derivatives. Thus it vanishes
in integral norm and at T. Substitution gives the claimed slow
system with $g=J\lambda,v=J\eta$ up to vanishing integral errors.

### Diverging J

By [108](108_rapid_area.md) we can take $bJ/D_c$ bounded.
Set $q=J/D_c$ and use $U=\delta P-q\delta c$ to account for
the initial complex. Then
\[
 (\partial+m)U=\delta t-qbr(\delta P-\delta c)
                         -qbp(\delta P-\delta d-\delta c).
\]
With $\delta P=U+q\delta c$ the c row has loss at least $D_c$
and inputs $br U+bp(U-\delta d)$. Their coefficients divided by
$D_c$ are $O(1/J)$. Thus on any initial subinterval the c entry
is bounded by the decaying initial value plus $O(1/J)$ times the
running slow supremum. Gronwall in the slow rows including U
gives uniform bounds. The c entry vanishes in integral and at T.
The limiting comparison uses U as fifth entry and $g=qbr,v=qbp$,
again bounded.

### Conclusion

In both cases Gronwall gives the full time-T tangent map up to
$o(1)$ in operator norm as a bounded initial projection, the five
row evolution and a bounded final reconstruction. The end map
bounds are independent of T. Exactly as in 108 choose T large by
the area estimate, then go sufficiently far along the sequence.
The resulting strict uniform contraction on areas contradicts
[36](36_transverse.md).
