import RadiiFastATP
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d : ℝ} {x p : Species} {S : Set Species}
variable {b : ℝ}

theorem fast_peak (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (h : Area.Support k m E R S) (hp : Growth.PositiveSteady k m E R p)
    {s : ℝ} (ns : 0 ≤ s) (a : ℝ)
    (ub : b ≤ 1) (fast : k 3+k 4 ≤ k 0)
    (occ : (2*(1-b)*k 1-m)*p 7 < (m+k 0+k 1)*p 0)
    (front : ∀ z ∈ S, a*(node (z-p) 3-(node (z-p) 1+b*(node (z-p) 0-node (z-p) 1))) ≤ s)
    (low : ∀ z ∈ S, a*(node (z-p) 1-node (z-p) 3) ≤ s)
    (box : ∀ z ∈ S, a*(node (z-p) 3-node (z-p) 5) ≤ s)
    (y : Species) (hy : y ∈ S) :
    a*(y 7-p 7) ≤ s ∧
    (m+k 0+k 1)*(a*stock (y-p)) ≤ (k 0+k 1+2*(1-b)*k 1)*s ∧
    (0 < s → (m+k 0+k 1)*(a*stock (y-p)) < (k 0+k 1+2*(1-b)*k 1)*s) := by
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
  have ex (L : ℝ) (lo : s ≤ L) (hi : H ≤ L) :
      (m+k 0+k 1)*X ≤ k 1*s+k 0*H+2*(1-b)*k 1*L := by
    have atp := fast_atp hk hm h hp fast (ns.trans lo)
      (fun v hv => (low v hv).trans lo) (fun v hv => (high v hv).trans hi) hx
    have t : node (x-p) 0-node (x-p) 1 = x 2-p 2 := by simp [node,coord]
    rw [← t] at atp
    unfold X
    linarith only [dx,congrArg (fun w => a*w) row,
      mul_le_mul_of_nonneg_left (front x hx) (hk 1).le,
      mul_le_mul_of_nonneg_left (high x hx) (hk 0).le,
      mul_le_mul_of_nonneg_left atp (mul_nonneg (sub_nonneg.mpr ub) (hk 1).le)]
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
    have e := hp.2 7
    norm_num [velocity,envz_field] at e
    have q := add_pos (add_pos (hk 9) (hk 10)) hm
    have r : p 0*H ≤ p 7*(X-H) := by
      apply le_of_mul_le_mul_left _ q
      linarith only [mul_le_mul_of_nonneg_left ez (hp.1 0).le,
        congrArg (fun w => w*(X-H)) e,
        mul_nonneg (mul_nonneg (mul_pos (hp.1 0) (hk 8)).le (h.nn _ hz 0)) (sub_nonneg.mpr gt)]
    linarith only [mul_le_mul_of_nonneg_left r (add_pos (add_pos hm (hk 0)) (hk 1)).le,
      mul_lt_mul_of_pos_right occ ph,mul_le_mul_of_nonneg_left (ex H gt le_rfl) (hp.1 7).le,
      mul_le_mul_of_nonneg_left gt (mul_pos (hp.1 7) (hk 1)).le]
  have hh : H ≤ s := le_of_not_gt (fun gt => strict gt.le (ns.trans_lt gt))
  have t := mul_le_mul_of_nonneg_left (top y hy) (add_pos (add_pos hm (hk 0)) (hk 1)).le
  refine ⟨(high y hy).trans hh,?_,?_⟩
  · linarith only [ex s le_rfl hh,t,mul_le_mul_of_nonneg_left hh (hk 0).le]
  intro ps
  have lt : H < s := lt_of_not_ge (fun ge => strict ge (ps.trans_le ge))
  linarith only [ex s le_rfl hh,t,mul_lt_mul_of_pos_left lt (hk 0)]

#print axioms fast_peak
end
end GlobalEnvZ.Width.Radii
