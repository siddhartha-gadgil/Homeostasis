# 192. Two first-order filters on compact invariant sets

[EnvZFilterPair](../../../LeanTheory/Design/EnvZFilterPair.lean) proves
Filters.track and Filters.collapse. For m>0 and nonnegative gains consider

    u' = −m u − v − w
    |v' + L v − a u| ≤ L B,    4a ≤ L²
    |w' + K w − b u| ≤ K C,    4b ≤ K².

Write U,V,W for peak absolute values on a compact core. If
B+C≤κ(V+W) with 4κ<1 then U=V=W=0. Indeed maxima give V≤aU/L+B
and |v−au/L|≤B+max|u'|/4, and likewise for w. At a maximum of |u|,
the two discrepancies sum in absolute value to at least (m+a/L+b/K)U.
Since max|u'|≤mU+V+W the result follows. This gives an elementary
alternative to the invariant-measure argument of 71.

## Proposed application still to formalize

Use physical notation 04. Let u=Δ(y+h), v=−JΔc and w=OΔh. In the
first filter use L=bp*+I+J+m and gain Jbp*, in the second use
K=ka*+N+O+m and gain Oka*. The errors are bounded after division
by the respective rates by JbR max|Δp|/L and OkR max|Δa|/K.
The gain conditions should follow by AM–GM.

To bound the errors by V+W, take maxima X,Z,T of the absolute
displacements of a+h,z,t. The candidate inequalities are

    A X ≤ B Z + A W/O
    (B+C) Z ≤ A X + A W/O + D T + V
    (D+F) T ≤ C Z.

Together they should control X,Z,T by constants times V+W.
Conservation then bounds the two free species. Use Jb/L≤J/p*.
When m is bounded above, steady fluxes should bound E in terms of
p*+R by using Ft*=m p*+(m+J)c*, then the equations for t* and a*+h*.
This would cover small R at E bounded below, uniformly in b.

For large m try a direct maximum argument on the displacements of
a+h,z,t,p+c,y+h,c,h. The c and h equations drive each toward
a weighted average of two of the first five, with damping. The
first five have bounded coefficients independent of b,k,E,R.
Combine with 191 to aim at one threshold for min(E,R).
