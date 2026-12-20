# Constant offsets and three compulsory fluctuations at large totals

Use the notation and rescaling of [45](45_two_pools.md) with rates
in a compact positive set. Consider any sequence of failures with both
totals diverging. By 45 they are comparable. Pass to subsequences so
the rates, $m$, $R/E$ and $M/E$ converge. Here M is the maximum
absolute deviation on the chosen compact interior omega set.
The normalised trajectories are differences from equilibrium divided
by M. The absolute scaled trajectories are concentrations divided by E.
Both have subsequential limits on compact time intervals, by 45.
All statements about constant limits include limits of time translates
by diagonal extraction.

**Claim.** Every constant normalised limit is zero. In particular
\[
 \liminf \frac1M \min_{x=p,r,y}\max_{\text{set}}|x-x_*|>0 .
\]
Indeed otherwise take nonzero normalised limits through maximizers of
the overall deviation and apply the corresponding row of
[44](44_fast_limits.md). The new case here is free r even at comparable
totals and positive limiting dilution.

## Positive limiting dilution

Denote deviations in physical coordinates in the limit by hats. Use
the limiting rate constants, with m now strictly positive. Set
\[
 U=CF/(D+F+m),\quad K=B+C+m-CD/(D+F+m)>B+U,
 \quad D_0=A+m-BA/K>0,\quad L=BJ/K-mJ/(O+m).
\]
From the linear steady balances on constant limits,
\[
\begin{aligned}
 K\hat z &= A\hat a+J\hat c,&
 (O+m)\hat h &=J\hat c-m\hat y,\\
 D_0\hat a &= L\hat c + m^2\hat y/(O+m),\\
 m\hat p&=(UA/K)\hat a-(J+m-UJ/K)\hat c,&
 \hat r&=-(1+J/(O+m))\hat c-O\hat y/(O+m).
\end{aligned}
\]
The graph conditions are $\hat a\hat y,\hat p\hat r\le0$.
If $L<0$ and $\hat c>0$, the middle equation forces $\hat a\le0$
and $\hat y\ge0$. Then both $\hat p,\hat r$ are strictly negative,
impossible. Reverse signs for $\hat c<0$. At $\hat c=0$ the middle
equation and the graph condition force both $\hat a,\hat y$ to vanish,
and all other coordinates follow.

If $L\ge0$, the middle equation for **absolute** constant limits
has the extra term $Bm/K$ on the right, coming from the z source.
This applies both to the scaled equilibrium and the scaled trajectory
since the latter is the former plus the constant normalised limit times
$\lim M/E$. Thus actual a and equilibrium a are both bounded below by
positive multiples of E at any fixed time. The equilibrium product
$a_*y_*=O(E)$ gives $y_*=O(1)$. By the graph estimate of 45,
$\phi=a+o(M)$ and $|\phi-a_*|=O(M)$, so
$|(\phi-D_1)-y_*|=y_*|\phi-a_*|/\phi=o(M)$. Thus $\hat y=0$.
For $\hat c>0$ we get $\hat r<0,\hat a\ge0$.
Also $\hat p=-\hat a-\hat z-\hat t-\hat c-\hat h<0$.
Again either sign contradicts the graph and zero gives only zero.

## Zero limiting dilution

Here $a_*$ has order E and $y_*=O(1)$ by 45. In a constant absolute
limit, if scaled a vanishes, the $a+h,t,z,y+h$ equations successively
force scaled $z,t,c,h$ to vanish. Then scaled p is one, hence scaled
r is zero by complementarity. This violates $W\ge R-S$ after division
by E. Therefore a is of order E at the selected times, and the same
graph estimate gives $\hat y=0$. The first row of 44 excludes nonzero
constants in this case.

## Oscillations, including constant offsets

In fact the maximum absolute deviations in the claim can be replaced
by oscillations (maximum less minimum). A constant value of one of
$\hat y,\hat p,\hat r$ on a limiting trajectory suffices to force the
whole trajectory to vanish. Here are details since an offset cannot
simply be discarded from the two graph conditions.

Take a constant solution of the linear balances with that fixed value,
by subsequential time averaging. Subtract it to apply the frequency
calculation in 44. In the third row the primitive for $AY'$ still
exists after any constant translation of A and Y. The same is true
of the second row at $m=0$, and in the first row at $m=0$ only the
derivative product is needed. For the two remaining cases choose the
constant solution more carefully.

* At positive m with $\hat y$ fixed, the constant solutions of the
  linear equations include a line whose $(\hat p,\hat r)$ projections
  move strictly in the same direction. Its direction is obtained by
  setting $Y=0,C=1$ in the first row of 44 at $s=m$, solving for H,
  T, Z, A and using the totals. Indeed $H=1/(1+mh)<1$, $T<1$,
  so both P and the free regulator deviation are strictly negative.
* At positive m with $\hat p$ fixed use $P=0,C=1$ in the second row.
  Then A and Y are both strictly positive. These solutions satisfy all
  the linear equations by substitution, including the totals.

In each case choose a point of the line on the remaining graph.
Indeed if the graph is $(f(d),f(d)-d)$, the signed discrepancy of
$(u,v)$ is $u-f(u-v)$, between $\min(u,v)$ and $\max(u,v)$ since
$f(0)=0$ with slopes in $[0,1]$. It is continuous and changes sign
along the line. After subtraction the remaining graph passes through
the origin and retains its slope bounds.

In all rows the first cutoff argument in 44 now gives constant limits
of translates towards either end of time. Adding the offsets back,
these are constant limits of original trajectories, hence zero by
the claim above. Thus the supposedly constant coordinate was zero.
Apply 44 directly to the original limit to conclude. Taking a trajectory
through a maximizer of the overall deviation proves the oscillation
assertion.

Consequently along any sequence of failures
\[
                  \min a/E,\quad \min p/E,\quad \min r/E\to0 ,
\]
with separate minima. Indeed if a reactant u is always at least
$\epsilon E$, then $\phi\ge\epsilon E/2$ by 45. The oscillation of
its partner v is $o(M)$ because $v=u_*v_*/\phi+o(M)$, the product
is $O(E)$ and the oscillation of $\phi$ is $O(M)$. This contradicts
the oscillation result for each of the three indicated reactants.
