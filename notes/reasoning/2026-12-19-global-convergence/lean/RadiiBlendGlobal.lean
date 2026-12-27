import RadiiBlend
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d : ℝ} {x p : Species} {S : Set Species}

theorem weighted_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) {q : ℝ} (pq : 0 < q) (uq : q ≤ 1)
    (cancel : q*(k 9+k 10+k 8*p 6) = k 10)
    {b : ℝ} (pb : 0 < b) {P : ℝ} (pp : 0 < P)
    (peaks : ∀ {S : Set Species}, Area.Support k m E R S → ∀ {s : ℝ}, 0 ≤ s → ∀ a : ℝ,
      (∀ z ∈ S, a*(node (z-p) 3-(node (z-p) 1+b*(node (z-p) 0-node (z-p) 1))) ≤ s) →
      (∀ z ∈ S, a*(node (z-p) 1-node (z-p) 3) ≤ s) →
      (∀ z ∈ S, a*(node (z-p) 3-node (z-p) 5) ≤ s) →
      ∀ y ∈ S, a*(y 7-p 7) ≤ s ∧ (m+k 0+k 1)*(a*stock (y-p)) ≤ P*s ∧
        (0 < s → (m+k 0+k 1)*(a*stock (y-p)) < P*s))
    (kin : k 4 ≤ b*(k 3+k 4+k 2*(1-b)))
    (cost : (b*k 2+q*(k 8*p 6))*(P/(m+k 0+k 1)) ≤ m) : Robust.good (k,m,E,R) := by
  apply Robust.good_of_isolated (show Robust.valid (k,m,E,R) from ⟨hk,hm,he,hr⟩)
  intro S hc v hv w hw
  have h := Area.of_core hc ⟨v,hv⟩
  let f (ij : Fin 6 × Fin 6) (y : Species) := blend q b (node (y-p)) ij.1-blend q b (node (y-p)) ij.2
  have c (q : Fin 6 × Fin 6) : Continuous (f q) := by unfold f blend node coord; split_ifs <;> fun_prop
  choose y hy best using fun q => h.compact.exists_isMaxOn h.ne (c q).continuousOn
  obtain ⟨⟨i,j⟩,hq⟩ := Finite.exists_max (fun q => f q (y q))
  let x := y (i,j)
  have hx : x ∈ S := hy _
  let s := blend q b (node (x-p)) i-blend q b (node (x-p)) j
  have box (z) (hz : z ∈ S) (a j : Fin 6) : blend q b (node (z-p)) a-blend q b (node (z-p)) j ≤ s :=
    (best (a,j) hz).trans (hq (a,j))
  have ns : 0 ≤ s := by simpa using box x hx i i
  have upper := peaks h ns 1
    (fun z hz => by simpa [blend] using box z hz 3 0)
    (fun z hz => by simpa [blend] using box z hz 1 3)
    (fun z hz => by simpa [blend] using box z hz 3 5)
  have lower := peaks h ns (-1)
    (fun z hz => by simpa [blend] using box z hz 0 3)
    (fun z hz => by simpa [blend] using box z hz 3 1)
    (fun z hz => by simpa [blend] using box z hz 5 3)
  have tx (z) (hz : z ∈ S) := (h.totals _ hz).trans (Critical.equilibrium_totals hm p hp.2).symm
  suffices small : s ≤ 0 by
    suffices all : ∀ z ∈ S, z = p from (all v hv).trans (all w hw).symm
    intro z hz
    have u := upper z hz
    have l := lower z hz
    have zero := mul_nonpos_of_nonneg_of_nonpos pp.le small
    apply equal (tx z hz) (by
      apply mul_left_cancel₀ (add_pos (add_pos hm (hk 0)) (hk 1)).ne'
      linarith only [u.2.1,l.2.1,zero])
    have rep (a : Fin 6) : node (z-p) a = blend q b (node (z-p)) a := by
      by_cases q0 : a = 0
      · have r := box z hz 0 1
        have t := box z hz 1 0
        simp [blend] at r t
        have e : node (z-p) 0 = node (z-p) 1 := by
          apply mul_left_cancel₀ pb.ne'
          linarith only [r,t,small]
        simp [blend,q0,e]
      by_cases qa : a = 4
      · have e : z 7-p 7 = 0 := by linarith only [u.1,l.1,small]
        simp [qa,blend,node,coord,e]
      simp [blend,qa,q0]
    intro a b
    rw [rep a,rep b]
    exact (box z hz a b).trans small
  by_contra! ps
  have cp := add_pos (add_pos hm (hk 0)) (hk 1)
  let t := P/(m+k 0+k 1)*s
  have pt : 0 < t := mul_pos (div_pos pp cp) ps
  have te : (m+k 0+k 1)*t = P*s := by unfold t; rw [← mul_assoc,mul_div_cancel₀ _ cp.ne']
  have xs : |stock (x-p)| < t := by
    rw [abs_lt]
    constructor <;> apply lt_of_mul_lt_mul_left _ cp.le <;>
      linarith only [te,(upper x hx).2.2 ps,(lower x hx).2.2 ps]
  have money : (b*k 2+q*(k 8*p 6))*t ≤ m*s := by
    unfold t
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right cost ns
  have xp : 0 ≤ p := fun a => (hp.1 a).le
  let r := (frame hk hm).rates (h.nn _ hx) xp
  have gap := blend_gap hk r _ ps pt xs pq uq (mul_pos (hk 8) (hp.1 6)) pb kin cancel money i j (box x hx) rfl
  obtain ⟨z,hz,hd,stay⟩ := h.curve x hx
  have peak : IsLocalMax (fun l => blend q b (node (z l-p)) i-blend q b (node (z l-p)) j) 0 := by
    filter_upwards [stay] with l hl
    change blend q b (node (z l-p)) i-blend q b (node (z l-p)) j ≤
      blend q b (node (z 0-p)) i-blend q b (node (z 0-p)) j
    rw [hz]
    exact box _ hl i j
  have diff := hasDerivAt_pi.mp (coord_deriv hd p 1)
  have bd (a : Fin 6) : HasDerivAt (fun l => blend q b (node (z l-p)) a)
      (blend q b (node (velocity k m E R x)) a) 0 := by
    unfold blend
    split_ifs
    · exact (diff (1 : Fin 6).castSucc).add (((diff (0 : Fin 6).castSucc).sub
        (diff (1 : Fin 6).castSucc)).const_mul b)
    · exact (diff (5 : Fin 6).castSucc).add (((diff (4 : Fin 6).castSucc).sub
        (diff (5 : Fin 6).castSucc)).const_mul q)
    exact diff a.castSucc
  have e := peak.hasDerivAt_eq_zero ((bd i).sub (bd j))
  have rows := (frame hk hm).rows (E := E) (R := R) (h.nn _ hx) xp (tx _ hx)
  simp only [show velocity k m E R p = 0 from funext hp.2,sub_zero] at rows
  have br (a : Fin 6) : blend q b (node (velocity k m E R x)) a =
      blend q b (flow k r (node (x-p)) (stock (x-p))) a - m*blend q b (node (x-p)) a - k 4*(x 2-p 2) := by
    unfold blend r
    split_ifs
    · rw [rows 0,rows 1]; ring
    · rw [rows 4,rows 5]; ring
    exact rows a
  unfold s at gap
  linarith only [gap,e,br i,br j]

theorem mixed_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) {q : ℝ} (pq : 0 < q) (uq : q ≤ 1)
    (cancel : q*(k 9+k 10+k 8*p 6) = k 10)
    {b : ℝ} (pb : 0 < b) (ub : b ≤ 1) (rel : b = 1 ∨ k 0 ≤ k 3+k 4)
    (kin : k 4 ≤ b*(k 3+k 4+k 2*(1-b)))
    (cost : (b*k 2+q*(k 8*p 6))*((k 0+k 1)/(m+k 0+k 1)) ≤ m) : Robust.good (k,m,E,R) := by
  apply weighted_global hk hm he hr hp pq uq cancel pb (add_pos (hk 0) (hk 1)) _ kin cost
  intro S h s ns a front _ box y hy
  have p := mixed_peak hk hm h hp ns a ub rel front box y hy
  exact ⟨p.2.1,p.2.2.2⟩

#print axioms weighted_global

theorem blend_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) {q : ℝ} (pq : 0 < q) (uq : q ≤ 1)
    (cancel : q*(k 9+k 10+k 8*p 6) = k 10)
    (cost : (k 2+q*(k 8*p 6))*((k 0+k 1)/(m+k 0+k 1)) ≤ m) : Robust.good (k,m,E,R) := by
  apply mixed_global hk hm he hr hp pq uq cancel one_pos le_rfl (.inl rfl)
  · simp; linarith only [hk 3]
  simpa using cost

#print axioms mixed_global
#print axioms blend_global
end
end GlobalEnvZ.Width.Radii
