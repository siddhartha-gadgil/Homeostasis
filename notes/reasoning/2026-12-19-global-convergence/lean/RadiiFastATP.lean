import RadiiContrast
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d : ℝ} {x p : Species} {S : Set Species}

theorem fast_atp (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (h : Area.Support k m E R S) (hp : Growth.PositiveSteady k m E R p)
    (fast : k 3+k 4 ≤ k 0) {a L : ℝ} (nl : 0 ≤ L)
    (low : ∀ z ∈ S, a*(node (z-p) 1-node (z-p) 3) ≤ L)
    (high : ∀ z ∈ S, a*(z 7-p 7) ≤ L)
    (hx : x ∈ S) : -(a*(x 2-p 2)) ≤ 2*L := by
  obtain ⟨v,hv,mv,dv⟩ := h.peak (fun z => (-a)*z 2) (by fun_prop)
    (fun _ _ hd => (hasDerivAt_pi.mp hd 2).const_mul (-a))
  let T := -(a*(v 2-p 2))
  have top (y) (hy : y ∈ S) : -(a*(y 2-p 2)) ≤ T := by unfold T; linarith only [mv y hy]
  let f (y : Species) := a*(k 2*stock y-k 1*y 2)
  obtain ⟨z,hz,best,dz⟩ := h.peak f (by unfold f stock; fun_prop)
    (fun _ _ hd => ((((hasDerivAt_pi.mp hd 0).add (hasDerivAt_pi.mp hd 7)).const_mul
      (k 2)).sub ((hasDerivAt_pi.mp hd 2).const_mul (k 1))).const_mul a)
  have row (y : Species) : f (velocity k m E R y) =
      k 2*k 0*(a*y 7)-k 1*(k 0-k 3-k 4)*(a*y 2)-(m+k 0)*f y := by
    simp [f,stock,velocity,envz_field]
    ring
  have dp := row p
  rw [show velocity k m E R p = 0 from funext hp.2] at dp
  have dr := row z
  rw [dz] at dr
  have eq : (m+k 0)*f (z-p) =
      k 2*k 0*(a*(z 7-p 7))+k 1*(k 0-k 3-k 4)*(-(a*(z 2-p 2))) := by
    simp only [f,stock,Pi.sub_apply,Pi.zero_apply] at dp dr ⊢
    linarith only [dp,dr]
  have u : f (v-p) ≤ f (z-p) := by
    have b := best v hv
    simp only [f,stock,Pi.sub_apply] at b ⊢
    linarith only [b]
  have te : (k 1+k 2+k 3+k 4+m)*T =
      k 2*(a*(node (v-p) 1-node (v-p) 3))+f (v-p) := by
    have tx := congrFun ((h.totals _ hv).trans (Critical.equilibrium_totals hm p hp.2).symm) 0
    have vp := hp.2 2
    change (-a)*velocity k m E R v 2 = 0 at dv
    simp [velocity,envz_field] at dv
    simp [envzCons,envz_field,f,stock,node,coord,T] at tx vp ⊢
    rcases dv with az|az
    · simp [az]
    linarith only [congrArg (fun t => a*t) az,congrArg (fun t => a*t) vp,
      congrArg (fun t => a*k 2*t) tx]
  apply (top x hx).trans
  by_contra! gt
  have pt : 0 < T := by linarith
  have q := add_pos hm (hk 0)
  have r : (m+k 0)*f (v-p) ≤ (m+k 0)*(k 2*L+k 1*T) := by
    linarith only [eq,mul_le_mul_of_nonneg_left u q.le,
      mul_le_mul_of_nonneg_left (high z hz) (mul_pos (hk 2) (hk 0)).le,
      mul_le_mul_of_nonneg_left (top z hz) (mul_nonneg (hk 1).le (show 0 ≤ k 0-k 3-k 4 by linarith only [fast])),
      mul_nonneg (mul_pos hm (hk 2)).le nl,
      mul_pos (mul_pos (hk 1) (add_pos (add_pos hm (hk 3)) (hk 4))) pt]
  linarith only [te,le_of_mul_le_mul_left r q,mul_le_mul_of_nonneg_left (low v hv) (hk 2).le,
    mul_lt_mul_of_pos_left gt (hk 2),mul_pos (add_pos (add_pos (hk 3) (hk 4)) hm) pt]

#print axioms fast_atp
end
end GlobalEnvZ.Width.Radii
