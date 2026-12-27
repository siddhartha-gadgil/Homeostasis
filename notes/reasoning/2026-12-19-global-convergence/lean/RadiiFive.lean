import RadiiContrast
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d : ℝ} {x p : Species} {S : Set Species}

theorem mixed_peak (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (h : Area.Support k m E R S) (hp : Growth.PositiveSteady k m E R p)
    {s : ℝ} (ns : 0 ≤ s) (a : ℝ)
    {l : ℝ} (ll : l ≤ 1) (rel : l = 1 ∨ k 0 ≤ k 3+k 4)
    (front : ∀ z ∈ S, a*(node (z-p) 3-(node (z-p) 1+l*(node (z-p) 0-node (z-p) 1))) ≤ s)
    (box : ∀ z ∈ S, a*(node (z-p) 3-node (z-p) 5) ≤ s)
    (y : Species) (hy : y ∈ S) :
    a*stock (y-p) ≤ s ∧ a*(y 7-p 7) ≤ s ∧ (0 < s → a*(y 7-p 7) < s) ∧
    (m+k 0+k 1)*(a*stock (y-p)) ≤ (k 0+k 1)*s ∧
    (0 < s → (m+k 0+k 1)*(a*stock (y-p)) < (k 0+k 1)*s) := by
  obtain ⟨x,hx,mx,dx⟩ := h.peak (fun z => a*stock z) (by unfold stock; fun_prop)
    (fun _ _ hd => ((hasDerivAt_pi.mp hd 0).add (hasDerivAt_pi.mp hd 7)).const_mul a)
  obtain ⟨z,hz,mz,dz⟩ := h.peak (fun z => a*z 7) (by fun_prop)
    (fun _ _ hd => (hasDerivAt_pi.mp hd 7).const_mul a)
  let X := a*stock (x-p)
  let H := a*(z 7-p 7)
  have top (v) (hv : v ∈ S) : a*stock (v-p) ≤ X := by
    unfold X stock
    have q := mx v hv
    unfold stock at q
    simp only [Pi.sub_apply]
    linarith only [q]
  have high (v) (hv : v ∈ S) : a*(v 7-p 7) ≤ H := by unfold H; linarith only [mz v hv]
  have tx := (h.totals _ hx).trans (Critical.equilibrium_totals hm p hp.2).symm
  have row := stock_row (k := k) (m := m) (E := E) (R := R) tx
  rw [show velocity k m E R p = 0 from funext hp.2,sub_zero] at row
  have e : node (x-p) 4-node (x-p) 5 = x 7-p 7 := by simp [node,coord]
  rw [e] at row
  have ex : (m+k 0+k 1)*X ≤ k 1*s+k 0*H ∨ (m+k 0)*X ≤ k 0*H := by
    by_cases good : a*(node (x-p) 3-node (x-p) 0) ≤ s
    · left
      unfold X
      linarith only [dx,congrArg (fun t => a*t) row,
        mul_le_mul_of_nonneg_left good (hk 1).le,
        mul_le_mul_of_nonneg_left (high x hx) (hk 0).le]
    have bad := front x hx
    rcases rel with same|le
    · simp [same] at bad
      exact (good bad).elim
    right
    apply contrast_peak hk hm h hp le top high hx rfl
    have t : node (x-p) 0-node (x-p) 1 = x 2-p 2 := by simp [node,coord]
    by_contra! pos
    linarith only [bad,lt_of_not_ge good,mul_le_mul_of_nonneg_right ll pos.le,
      congrArg (fun z => a*z) t,congrArg (fun z => a*l*z) t]
  have ez : (k 8*z 0+k 8*p 6+(k 9+k 10+m))*H ≤ k 8*z 0*s+k 8*p 6*X := by
    have eq := hp.2 7
    norm_num [velocity,envz_field] at eq
    have w : (k 8*z 0+k 8*p 6+(k 9+k 10+m))*H =
        k 8*z 0*(a*(node (z-p) 3-node (z-p) 5))+k 8*p 6*(a*stock (z-p)) := by
      unfold H
      simp [node,coord,stock]
      change a*velocity k m E R z 7 = 0 at dz
      simp [velocity,envz_field] at dz
      rcases dz with az|az
      · simp [az]
      linarith only [congrArg (fun t => a*t) az,congrArg (fun t => a*t) eq]
    rw [w]
    exact add_le_add (mul_le_mul_of_nonneg_left (box z hz) (mul_nonneg (hk 8).le (h.nn _ hz 0)))
      (mul_le_mul_of_nonneg_left (top z hz) (mul_pos (hk 8) (hp.1 6)).le)
  have strict (gt : s ≤ H) (ph : 0 < H) : False := by
    have u : X < H := by
      rcases ex with ex|ex
      · apply lt_of_mul_lt_mul_left _ (add_pos (add_pos hm (hk 0)) (hk 1)).le
        linarith only [ex,mul_le_mul_of_nonneg_left gt (hk 1).le,mul_pos hm ph]
      apply lt_of_mul_lt_mul_left _ (add_pos hm (hk 0)).le
      linarith only [ex,mul_pos hm ph]
    linarith only [ez,mul_nonneg (mul_nonneg (hk 8).le (h.nn _ hz 0)) (sub_nonneg.mpr gt),
      mul_lt_mul_of_pos_left u (mul_pos (hk 8) (hp.1 6)),
      mul_pos (add_pos (add_pos (hk 9) (hk 10)) hm) ph]
  have hh : H ≤ s := le_of_not_gt (fun gt => strict gt.le (ns.trans_lt gt))
  have b := mul_le_mul_of_nonneg_left hh (hk 0).le
  have l := add_pos (add_pos hm (hk 0)) (hk 1)
  have xx : X ≤ s := by
    rcases ex with ex|ex
    · apply le_of_mul_le_mul_left _ l
      linarith only [ex,b,mul_nonneg hm.le ns]
    apply le_of_mul_le_mul_left _ (add_pos hm (hk 0))
    linarith only [ex,b,mul_nonneg hm.le ns]
  have ex' : (m+k 0+k 1)*X ≤ k 1*s+k 0*H := ex.elim id (fun z => by
    linarith only [z,mul_le_mul_of_nonneg_left xx (hk 1).le])
  refine ⟨(top y hy).trans ?_,(high y hy).trans hh,fun ps => (high y hy).trans_lt (lt_of_not_ge (fun ge => strict ge (ps.trans_le ge))),?_,?_⟩
  · exact xx
  · linarith only [ex',b,mul_le_mul_of_nonneg_left (top y hy) l.le]
  intro ps
  have lt : H < s := lt_of_not_ge (fun ge => strict ge (ps.trans_le ge))
  linarith only [ex',mul_lt_mul_of_pos_left lt (hk 0),mul_le_mul_of_nonneg_left (top y hy) l.le]

theorem stock_peak (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (h : Area.Support k m E R S) (hp : Growth.PositiveSteady k m E R p)
    {s : ℝ} (ns : 0 ≤ s) (a : ℝ)
    (box : ∀ z ∈ S, ∀ j ∈ ({0,5} : Set (Fin 6)), a*(node (z-p) 3-node (z-p) j) ≤ s)
    (y : Species) (hy : y ∈ S) :
    a*stock (y-p) ≤ s ∧ a*(y 7-p 7) ≤ s ∧ (0 < s → a*(y 7-p 7) < s) ∧
    (m+k 0+k 1)*(a*stock (y-p)) ≤ (k 0+k 1)*s ∧
    (0 < s → (m+k 0+k 1)*(a*stock (y-p)) < (k 0+k 1)*s) := by
  apply mixed_peak hk hm h hp ns a (le_refl 1) (.inl rfl) _ (fun z hz => box z hz 5 (by simp)) y hy
  intro z hz
  simpa using box z hz 0 (by simp)

#print axioms mixed_peak
#print axioms stock_peak
end
end GlobalEnvZ.Width.Radii
