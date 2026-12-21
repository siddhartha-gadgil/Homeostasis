# 190. Pointwise propagation of deficits

[EnvZCopyDeficit](../../../LeanTheory/Design/EnvZCopyDeficit.lean) proves
three auxiliary estimates in Critical.Copy.Center. The question is inspired
by [Harnack inequalities for cooperative systems](https://users.ece.utexas.edu/~ari/Papers/199901.pdf).
The arguments here use only extrema on compact sets carrying two-sided paths.

Take nonnegative scalar readings u,v on such a set with u≤M.
Assume J,ε≥0 and L,M>0. Pair.upstream states that

    u'≤C,   v'≥a u−Jv−ε,   La≥2C+JM+1
    imply u²≤Lv+MLε.

Pair.downstream states that for C≥0, n a≥J+2, n≥1 an integer,

    u'≤−a u+Cv+ε,   v'≥−Jv−ε,   L≥n M^(n−1) C
    imply u^n≤Lv+(n M^(n−1)+L)ε.

Both estimates follow by maximizing the difference on the left after
moving Lv across. Thus smallness can propagate in either direction
without requiring simultaneous extrema.

Weights.drain gives a common weighted decay inequality for the Z,A,T,H
rows of 189. For deficits q,z,r,t,h relative to 1,1,1,1,θ, let
D=z+b₁ r+c₁ t+d₁ h where

    b₁ A=B+Bα/4,   c₁(D_rate+F)=Cτ+Bα/4,   d₁ K=b₁ks+Bα/8.

The copying part of the derivative is at most
Bα q−Bα D/(8(1+b₁+c₁+d₁)) for θ≤1 and nonnegative deficits.

## Remaining argument to investigate

For θ in a compact subinterval of (0,1), normalize the centered rows by
their maximum absolute value, with H weighted by θ. Choose the sign
so an active row is positive. When m and E are small, use upstream
to force q small at an active Z,A,T or H. At active V the derivative
forces Q or T near 1 since H≤θ<1 and I>0. Then use downstream with
u=D,v=q to make h small. The output identity should give a strictly
positive signed output displacement, forcing the common term negative
at the active row. This step and uniformity at the endpoints remain open.
