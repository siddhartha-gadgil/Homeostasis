# Three frequency tests for two simultaneously fast binding reactions

The purpose is to deal with arbitrary rates as **both** protein totals
grow, without assuming \(m>0\) stays away from zero. The tests below
are for whole-line limiting trajectories. The passage to the limit is
in [45](45_two_pools.md). A fast mass-action step gives a static graph
whose two free reactants move in opposite directions. In the limit of
a very sharp switch this includes the complementary positive and negative
parts of a common scalar. See also the piecewise-linear stability approach
of [Hassibi and Boyd](https://stanford.edu/~boyd/papers/pdf/p_lin_acc.pdf).
Here we use frequency multipliers on the graph rather than separate
quadratic forms in each region.

## Flux coordinates for deviations

Use [physical rates](04_execution_trace.md), denoted in this paragraph
by $A_b,B_b,C_b,D_b,F_b,b,I,J,k,N,O$ in reaction order.
Choose positive reference capacities (not necessarily equilibrium amounts)
\[
 t=1/F_b,\quad z=(D_b+F_b)t/C_b,\quad
 q=B_b z,\quad a=q/A_b,\quad c=1/J,\quad h=1/O,\quad
 d=D_b/F_b,\quad u=t/(1+d).
\]
Write signed concentration deviations divided by a common positive
scale in the order
\[
                     a A,\ z Z,\ t T,\ P,\ R,\ c C,\ Y,\ h H .
\]
Here R is a signed free regulator deviation. Put $s=m+\partial_t$.
Consider bounded Lipschitz signals on the entire real line satisfying
the linear balances almost everywhere,
\[
\begin{aligned}
 s(aA+hH)&=q(Z-A),& z s Z&=q(A-Z)+C-Z+d(T-Z),&
 Z&=(1+us)T,\\
 sP&=T-(1+cs)C,& sR&=H-(1+cs)C,&
 sY&=C-(1+hs)H,\\
 P&=-aA-zZ-tT-cC-hH,& R&=-cC-Y-hH .
\end{aligned}                                                    \tag{1}
\]
Assume $aA,Y$ are respectively nondecreasing and nonincreasing
Lipschitz functions of $aA-Y$, vanishing at argument zero.
Assume the same of $P,R$ as functions of $P-R$.
Then $AY, PR, P'R'\le0$ (the last almost everywhere), and $AY'$
is a total derivative with bounded primitive. Indeed if
$A=f(v),Y=g(v)$ take $\int_0^v f(b)g'(b)\,db$ as primitive.
The chain rule holds almost everywhere by one-dimensional change of
variables, including on preimages of exceptional values where $v'=0$
almost everywhere. Alternatively approximate the line integral by sums
on intervals of a Lipschitz path, using that the error of replacing f
by its value at the left endpoint is bounded by a constant times the
square of each interval length.

## Statement

In each row of the following table let the named signal vanish identically.
The product in the second column has a strictly positive real Fourier
quadratic form on all nonzero frequencies of the signal C.

| Vanishing signal | Product |
|---|---|
| $Y$ | $(sP)(sR)$ |
| $P$ | $A(sY)$ |
| $R$ | $AY'$ |

The product has an integral over any finite interval bounded **above**
independently of that interval. In the first row expand it as
$P'R'+m(PR)'+m^2 PR$ and in the other two use the primitive above.
In particular, if every constant trajectory allowed in the closure
of the translates of the given trajectory is zero, then the trajectory
is zero. In the first row the graph assumptions themselves exclude
nonzero constants. Indeed at $m=0$ we have $A=Z=T=C=H$ and the two
totals give $P,R$ with the same strict sign unless all vanish.
At $m>0$, $H=C/(1+mh)$ and $T/C<1$ by the formulas below for
$C\ne0$, so again $PR>0$. If $C=0$ the stable filters and totals
give zero.

## Exact frequency calculation

For the frequency calculation alone set
\[
 M=1+cs,\quad G=1+hs,\quad Z_0=1+us,\quad L=q+as,\quad
 B=(1+zs)Z_0+dus,\quad K=BL+qas Z_0 .
\]
From (1)
\[
      KT=LC-qshH,\qquad KA=qZ_0 C-sh(B+qZ_0)H.
\]
The denominators are stable. For K use
$K/(L Z_0)=1+zs+dus/(1+us)+qas/(q+as)$,
which has positive real part for $\Re s\ge0$.

* If $Y=0$, $H=C/G$. After clearing the common denominator $KG$,
  the multipliers for $-sP,-sR$ are
  $MKG-(LG-qhs)$ and $K(GM-1)$.
* If $P=0$, $T=MC$. Set
  $X=zZ_0M+u(1+d)M+c$ and $V=q Z_0 M+sX$.
  Then $q A=VC$, $hH=-aA-XC$. The multipliers for
  $q A,hq sY$ are $V,hq+G(aV+qX)$.
* If $R=0$, $H=MC$. The multipliers for $KA,KY'$ are
  $q Z_0-shM(B+q Z_0)$ and $-\mathrm i\omega(c+hM)K$.

At any frequency $\omega>0$ divide $s=m+\mathrm i\omega$ by
$\omega$, and multiply $a,z,u,c,h$ by $\omega$. This gives the same
signs at frequency one, with dilution $m/\omega$. In the second row X
and h are multiplied by $\omega$ while V is unchanged. Thus the second polynomial in
that row is multiplied by the positive factor $\omega$.
The [exact checker](computations/verify_large_limits.py) expands the
real part of the first multiplier times the conjugate of the second.
The polynomials have respectively 1484, 496 and 305 monomials.
In the first and last rows the checker subtracts 14 and 4 nonnegative
squares by pairing monomials at equal offsets from a negative term.
Explicitly, for $i+j=2n$ it uses
$D_i X^i + D_j X^j \ge 2\sqrt{D_iD_j} X^n$ on nonnegative inputs.
Each residual has nonnegative coefficients and a strictly positive
term independent of m. Conjugation gives the result at negative
frequencies, and continuity gives nonnegativity at zero.

## From the frequency sign to complete trajectories

Here are details to avoid assuming periodicity or recurrence of the
normalised limiting orbit. In each row the product is the pairing of
two stable rational operators on C, permitting polynomial parts.
In the middle row C has bounded derivatives through order four.
Indeed $T=MC$ gives its first extra derivative, $Z=Z_0 T$ the next,
then the Z equation and Lipschitz A give the rest. Equivalently,
$V C=qA$ is a third-order equation with Lipschitz right hand side.
The last row requires two derivatives, available since $H=MC$ is
Lipschitz. In the first row one derivative suffices.

Let $Q(\omega)$ be the real rational quadratic form **before**
clearing denominators, on the actual pair of signals. It dominates
$\epsilon |(\mathrm i\omega)^j/(1+\mathrm i\omega)^k|^2$ for
some integers $k>j>0$ and $\epsilon>0$, by positivity off zero
and finite orders at zero and infinity. Apply Plancherel to C
multiplied by a smooth cutoff equal to one on $[-T,T]$ with transitions
of length one and with uniformly bounded derivatives. The filtered
pairing differs from the uncut integral on $[-T,T]$ by a bounded
quantity. Polynomial parts give errors only on the two transitions,
and the strictly proper parts have exponentially decaying kernels,
so the integrated errors from the past cutoff and the future tail
are uniformly bounded. Thus the filtered signal
$\partial_t^j(1+\partial_t)^{-k} C$ belongs to $L^2(\mathbb R)$
by Fatou's lemma. It is uniformly continuous and vanishes at both
ends of time.

On every limit of translates towards either end the filter output
is identically zero, so C is constant by boundedness. All the other
signals are then constant by the stable equations and totals.
If these constant limits are zero, compactness of translates gives
decay at both ends. Now the cutoff errors tend to zero. To justify
this also for polynomial parts, the derivatives of C below the highest
required order vanish at both ends by uniform continuity and decay
of C. In the last row the order-two term is paired with A, which
vanishes, and in the middle row the order-four term is paired with
A, which also vanishes. In the first row both factors may contain
$C'$. When $Y=0$ we have $C$ determined by the static pair $P,R$
and the two totals. More explicitly $(P-R)'=T-H-m(P-R)$ tends to
zero, so $P',R'$ tend uniformly to zero in essential supremum on the
tails. The P balance gives the same for $C'$.
Finally the endpoint terms in the integral upper bounds tend to zero
since the primitives are continuous and both endpoints tend to zero.
Repeating Plancherel and Fatou gives zero filtered output on the
entire line. Hence all signals are constant and zero.
