# Fast nucleotide exchange without an upper comparison on transfer

**Theorem.** In [116](116_overlap.md) replace the overlap assumption by
\[
                            O\le I+J .
\]
Thus for fixed compact positive ranges of $B/A,C/D,F,J,O$, all
sufficiently large $\min(A,D)$ give global convergence at every
growth rate and every abundance under this single comparison,
uniformly in $b,k,N>0$ and $I>0$ satisfying it. Keep the closed
boundary convention of [04](04_execution_trace.md).

The transfer complex may deliver phosphate faster than the entire
chemical exit rate of the removal complex. In particular $J\ge O$
allows both dissociation rates to be arbitrarily small. As in 116
the threshold on nucleotide exchange may depend on the fixed
ranges. The comparison concerns chemical rates before dilution.

## Three norms for the four-row problem

When $J\le O$ use 116 directly. Take $J\ge O$ and retain all
its coordinates and scalings with $d=J,\lambda=1$. Thus
$S=-\delta c$, and put $t=f/J,\ o=O/J$. In the limit $t>0$
and $0<o\le1$. After separating common dilution, use the base
matrix
\[
         B(t,o)(X,U,H,S)=(-S-t(X-H),-S-oH,-oH,-S).
\]
Besides this base the only operations in (1) of 116 are
replacements $H\gets X,U,0$ and $S\gets X,U,0$. The two extra
replacements by zero account for $N/J,I/J$. No lower bound on
either ratio is used.

Write $||\cdot||_i$ for the maximum of the absolute values of
the forms in list i of the [certificate](computations/transfer_faster.json)
on pair determinants in order $XU,XH,XS,UH,US,HS$. Use the
following tests. Vertices are ordered as $(t,o)$.

| List | Vertices | Step h | Forms | Distinct images |
|---|---|---|---:|---:|
| 1 | $(0,0),(1/2,0),(1,1),(0,1)$ | $1/4$ | 20 | 124 |
| 2 | $(1/2,0),(1,0),(2/3,1/3)$ | $1/2$ | 33 | 194 |
| 3 | $(1,0),(0,1)$ | $1/2$ | 17 | 58 |

The [checker](computations/verify_transfer_faster.py) establishes
full rank in each case. For each form it composes with the exterior
square of each replacement and with
$\mathrm{Id}+h B(t,o)^{[2]}$ at each listed vertex, where the
superscript denotes the additive compound. In list 3 include also
$X\gets H$. Each image is in the symmetric convex hull of the forms.
Linear programming proposes combinations and rational arithmetic
verifies nonnegativity, total weight at most one and exact equality
of all six coordinates. The unused weight multiplies zero.

Consequently the indicated norms are nonexpanding under the base
flow by convexity and the small-step product formula throughout
the corresponding convex hulls. The third test also covers every
$t\ge1-o$, since the extra term is a nonnegative multiple of
the generator for $X\gets H$. The first hull covers $2t\le1+o$
in the strip $0\le o\le1,t\ge0$. If both comparisons fail,
$0\le o<1/3$ and $(1+o)/2<t<1-o$, inside the second triangle.

## Strictness and passage to the original model

Keep the fixed rates, including the two excess losses, and suppress
the four binding replacements. Then S and H decay, X decays
since $t>0$, and U stays bounded. Thus the area evolution tends
to zero. The no-replacement argument of 116 gives strict contraction
on a sufficiently long terminal interval. For the constrained
system $S=X$ use the nonexpansive projection $S\gets X$ after
each short step as there. Suppressing the H binding replacements
again gives decay of H and X, hence decay of areas.

Use the contradiction proof of 116 without changing the concentration
estimates. In the bounded $kQ$ case take a subsequence of convergent
rates and choose the norm for the **limiting** point in the strip.
This fixed norm can be used in the record construction regardless
of which regions the approximating parameters belong to.
The four-row limit or its constrained projection would have a
nonzero terminal maximum, excluded by strict contraction.
The divergent $kQ$ proof uses neither rate comparison. This
completes the proof.

For reproducibility, the middle list was found by starting with
integer forms bounded on the images of the first coordinate area
under short products of the tested maps. Repeatedly remove forms
with images outside the current symmetric hull and then remove
redundant forms while retaining all inclusions. The finite certificate
suffices independently of that search.
