# A peak-dependent supply estimate up to one fiftieth

**Theorem.** In [148](148_supply.md) replace $1/300$ by $1/50$,
possibly decreasing the neighbourhood. In particular no abundance,
binding, growth or dissociation assumption is needed at the seven
equal rates for $J\le1/50$.

The key is to retain the unknown maximum free OmpR-P throughout
the supply estimate. A moderate peak limits sequestration in the
removal complex, so the supply can rise only slowly. A much larger
peak requires a larger instantaneous binding flux at the peak.
We use complementary estimates for these two effects.

## A uniform envelope

Use the proof and notation of 148, in particular $k=1$,
$m\in(0,1/8]$, $E>6/7$, and assume for contradiction $Y\ge2$.
Again $q\ge-J\ge-1/50$. In the first comparison replace $1/300$
by $1/50$, obtaining
\[
 \frac{x}{j}\le2.25+1.08H,\qquad
 \frac{z}{j}\le\frac{3.25+1.08H}{1.47},\qquad
 \frac{t}{j}\le0.51\max(z/j).
\]
Indeed the first comparison equilibrium has first component
$(247500+117550 H)/110249$ by direct inversion of
$-C-1/50$; the bounds only need its two coefficients below
$2.25,1.08$.

At a positive maximum of $B/j$ use $B/50$ in place of $B/300$.
If $y\ge1$ then $M\le1.15/0.13$. Otherwise
\[
 0.387h+0.172z+0.097t\le(1.4875+0.162H)j .
\]
Consequently $M\le\max(8.85,1.62(1.4875+0.162H))$. At a maximum
of $h/j$ either $0.625H\le M$ or $1.98H\le2.25+0.08H$ as in
148. These give $H\le14.2$ and $M\le8.85$.

## Sharpening at a candidate peak

For an upper endpoint $U\ge Y$ set
\[
 n=1.98,\quad r=1-(1+U/n)/50,\quad D=(n-1/n)r-1,\quad
 H_U=\begin{cases}\min(14.2,U/(nD))&D>0,\\14.2&D\le0.\end{cases}
\]
Then $H\le H_U$. For $D>0$ use the four cumulative coordinates
of [147](147_block_area.md) divided by j. Replace y by U,
replace the loss $m+q$ by $-1/50$ and use constant input one.
The comparison equilibrium in the original order $a,z,t,h$
is
\[
                     (1,r,r/n,U/n)/D.
\]
All entries are positive. The cumulative matrix is irreducible
Metzler with a positive vector sent to a nonpositive nonzero
vector, so it is Hurwitz. Comparison from the infinite past
proves the claim.

By the peak estimate of 147, $Y\ge2$ requires
$1/E<8.5(m+J)$. Also $H_U\ge2.4$, whence $t/j\le H_U$
by the uniform bounds with $H\le H_U$. We have
\[
 m(y+h)/j\le 1/E+m(8.85+0.375H_U).
\]
Apply the maximum argument for q in 148. For all times,
\[
          m+q\le (H_U+0.17)/50+5m/3.
\]
Indeed the coefficient on m can be taken to be
$1+(8.5+8.85+1.375\cdot14.2)/50<5/3$.

## A first moment in the backward test

Use the [integer checker](computations/verify_peak_envelope.py)
for $2\le Y\le80$. Its 37 intervals use discount
$d=\lceil800(H_U+0.17)/50\rceil/800$. As in 148 construct b
for this discount, now on $[0,16]$ with mesh $1/1600$ on the
first unit and $1/80$ afterwards. The signs, segment endpoint
inequalities and final nonnegativity are identical in form.
We check
\[
 N=\int b_z>1,\qquad \int \tau b_z(\tau)\,d\tau\le8N .
\]
The first moment uses the right endpoint time times each exact
segment mass as an upper bound. The smallest N is
$32406703575668/32000000000000$.

Differentiate $e^{(d-m)\tau} b^\top X(-\tau)$ as in 148.
The new supply estimate and Jensen's inequality give
\[
 \frac{Ya(0)-h(0)}{j(0)}
 \ge\int e^{-5m\tau/3} b_z(\tau)\,d\tau
 \ge N e^{-40m/3}>\frac1{1+50m}\ge\frac{Jc(0)}{j(0)} .
\]
Here $\log(1+50m)\ge40m/3$ by concavity and the endpoint
test at $m=1/8$. This contradicts the peak equation.

For $Y\ge80$ take $d=0.288+5m/3$ and use the large peak
construction of 148. There $T_0\le1/27$ so the downward jump
can now be to $(0.65,0.65,0,0.65)^\top$. Its tail integral is
\[
 e^{-dT_0}\frac{0.65(1+1/(1+d))}{2+d-1/(2+d)-1/(1+d)} .
\]
For $m\le0.01$ use $d\le0.305$ to bound this strictly above
one. For $m\ge0.01$ use $d\le0.5$ to bound it strictly above
$2/3\ge1/(1+50m)$. Both lower bounds follow using
$e^{-dT_0}\ge1-d/27$. This gives the same contradiction.
The area and neighbourhood arguments at the end of 148
apply unchanged since $1/50<1/20$.
