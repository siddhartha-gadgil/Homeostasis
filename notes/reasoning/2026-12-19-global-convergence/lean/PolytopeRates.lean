import PolytopeWeights

/-! # From finitely many generators to all paired rates -/

namespace GlobalEnvZ.Ball

noncomputable section

abbrev X := State ℝ

/-- Twice the physical base generator when B,D,O,J,L are doubled. -/
def base (B D O J L : ℝ) (x : X) : X :=
  let a := x 0
  let z := x 1
  let t := x 2
  let h := x 3
  let c := x 4
  ![B*z-(2+L)*a+2*O*h,2*a+D*t+J*c-2*B*z,B*z-2*D*t,L*a-2*O*h,-(D+J)*c,O*h+D*c]

def Valid (B D O J L : ℝ) : Prop :=
  ∀ x ∈ K, x + (26:ℝ)⁻¹ • base B D O J L x ∈ K

private theorem of_int {B D O J L : ℤ}
    (h : ∀ x ∈ K, step (Gen.base B D O J L) x ∈ K) :
    Valid B D O J L := h

private theorem mix {B D O J L B' D' O' J' L' a b : ℝ}
    (h : Valid B D O J L) (h' : Valid B' D' O' J' L')
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 1) :
    Valid (a*B+b*B') (a*D+b*D') (a*O+b*O') (a*J+b*J') (a*L+b*L') := by
  intro x hx
  have ht := (convex_convexHull ℝ _) (h x hx) (h' x hx) ha hb hs
  refine (show x + _ = a • (x + (26:ℝ)⁻¹ • base B D O J L x) +
    b • (x + (26:ℝ)⁻¹ • base B' D' O' J' L' x) from ?_).symm ▸ ht
  have he : b = 1-a := by linarith
  subst b
  ext i
  fin_cases i <;> simp [base] <;> ring!

private theorem weights {a b t : ℝ} (hab : a < b) (ha : a ≤ t) (hb : t ≤ b) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v = 1 ∧ u*a+v*b = t := by
  have hp := sub_pos.mpr hab
  refine ⟨(b-t)/(b-a),(t-a)/(b-a),div_nonneg (sub_nonneg.mpr hb) hp.le,
    div_nonneg (sub_nonneg.mpr ha) hp.le,?_,?_⟩
  · field_simp
    ring
  · field_simp
    ring

private theorem same {u v : ℝ} (h : u+v = 1) (x : ℝ) : u*x+v*x = x := by
  rw [← add_mul,h,one_mul]

private theorem varyJ {B D O J L : ℝ} (hB : 0 < B) (hj : 0 ≤ J) (hj' : J ≤ B)
    (h : Valid B D O 0 L) (h' : Valid B D O B L) : Valid B D O J L := by
  obtain ⟨u,v,hu,hv,hs,ht⟩ := weights hB hj hj'
  simpa only [same hs,ht] using mix h h' hu hv hs

private theorem varyL {B D O J L : ℝ} (hl : 0 ≤ L) (hl' : L ≤ 2)
    (h : Valid B D O J 0) (h' : Valid B D O J 2) : Valid B D O J L := by
  obtain ⟨u,v,hu,hv,hs,ht⟩ := weights (by norm_num : (0:ℝ)<2) hl hl'
  simpa only [same hs,ht] using mix h h' hu hv hs

private theorem varyDO {B D O J L : ℝ} (ho : 2 ≤ O) (ho' : O ≤ 3)
    (hd : O ≤ D) (hd' : D ≤ 12)
    (h : Valid B 2 2 J L) (h' : Valid B 12 2 J L)
    (h'' : Valid B 12 3 J L) (h''' : Valid B 3 3 J L) : Valid B D O J L := by
  obtain ⟨u,v,hu,hv,hs,ht⟩ := weights (by norm_num : (2:ℝ)<3) ho ho'
  have left : Valid B O O J L := by simpa only [same hs,ht] using mix h h''' hu hv hs
  have right : Valid B 12 O J L := by simpa only [same hs,ht] using mix h' h'' hu hv hs
  obtain ⟨w,z,hw,hz,h₀,h₁⟩ := weights (by linarith : O < 12) hd hd'
  simpa only [same h₀,h₁] using mix left right hw hz h₀


/-- Paired rate family on the doubled scale, allowing the closed endpoints. -/
theorem all_rates {B D O J L : ℝ} (hb : 1 ≤ B) (hb' : B ≤ 2)
    (ho : 2 ≤ O) (ho' : O ≤ 3) (hd : O ≤ D) (hd' : D ≤ 12)
    (hj : 0 ≤ J) (hj' : J ≤ B) (hl : 0 ≤ L) (hl' : L ≤ 2) :
    Valid B D O J L := by
  have endpoints : ∀ b : ℝ, b = 1 ∨ b = 2 → ∀ j : ℝ, j = 0 ∨ j = b → Valid b D O j L := by
    intro b h₁ j h₂
    rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl
    · apply varyDO ho ho' hd hd'
      · apply varyL hl hl'
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint4
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint6
      · apply varyL hl hl'
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint8
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint10
      · apply varyL hl hl'
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint12
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint14
      · apply varyL hl hl'
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint16
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint18
    · apply varyDO ho ho' hd hd'
      · apply varyL hl hl'
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint5
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint7
      · apply varyL hl hl'
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint9
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint11
      · apply varyL hl hl'
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint13
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint15
      · apply varyL hl hl'
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint17
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint19
    · apply varyDO ho ho' hd hd'
      · apply varyL hl hl'
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint20
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint22
      · apply varyL hl hl'
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint24
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint26
      · apply varyL hl hl'
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint28
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint30
      · apply varyL hl hl'
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint32
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint34
    · apply varyDO ho ho' hd hd'
      · apply varyL hl hl'
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint21
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint23
      · apply varyL hl hl'
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint25
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint27
      · apply varyL hl hl'
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint29
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint31
      · apply varyL hl hl'
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint33
        · simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one] using of_int endpoint35

  obtain ⟨u,v,hu,hv,hs,ht⟩ := weights (by norm_num : (1:ℝ)<2) hb hb'
  apply varyJ (by linarith) hj hj'
  · simpa only [same hs,ht] using mix (endpoints 1 (.inl rfl) 0 (.inl rfl))
      (endpoints 2 (.inr rfl) 0 (.inl rfl)) hu hv hs
  · simpa only [same hs,ht] using mix (endpoints 1 (.inl rfl) 1 (.inr rfl))
      (endpoints 2 (.inr rfl) 2 (.inr rfl)) hu hv hs

#print axioms all_rates
end
end GlobalEnvZ.Ball
