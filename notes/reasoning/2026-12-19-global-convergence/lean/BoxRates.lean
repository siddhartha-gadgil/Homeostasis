import LeanTheory.Design.EnvZFlow

/-! # Dilution and the moving polytope near equal first-order rates -/

namespace GlobalEnvZ.Box
open LeanTheory.CRN.Design
noncomputable section

abbrev Kinetics := Fin 11 → ℝ
def Near (x : ℝ) := |x-1| ≤ 1/10000

structure Rates (k : Kinetics) : Prop where
  pos : ∀ i, 0 < k i
  a : k 0 = 1
  b : Near (k 1)
  c : Near (k 2)
  d : Near (k 3)
  f : Near (k 4)
  u : Near (k 6)
  j : Near (k 7)
  n : Near (k 9)
  o : Near (k 10)

def θ (k : Kinetics) := k 3/(k 3+k 4)
def β (k : Kinetics) := k 10/(k 9+k 10)
def α (k : Kinetics) := k 2*(1-θ k)/k 1
def cap (k : Kinetics) := α k/β k

theorem Near.bounds {x : ℝ} (h : Near x) : 9999/10000 ≤ x ∧ x ≤ 10001/10000 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  constructor <;> linarith

theorem ratio {a b : ℝ} (ha : Near a) (hb : Near b) :
    |a/(a+b)-1/2| ≤ 1/20000 := by
  obtain ⟨al,au⟩ := ha.bounds
  obtain ⟨bl,bu⟩ := hb.bounds
  have hp : 0 < a+b := by linarith
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hp]
    linarith
  · rw [sub_le_iff_le_add,div_le_iff₀ hp]
    linarith

variable {k : Kinetics}

theorem theta (h : Rates k) : |θ k-1/2| ≤ 1/20000 := ratio h.d h.f
theorem beta (h : Rates k) : |β k-1/2| ≤ 1/20000 := by
  unfold β
  rw [add_comm (k 9)]
  exact ratio h.o h.n

theorem alpha (h : Rates k) : |α k-1/2| ≤ 16/100000 := by
  obtain ⟨tl,tu⟩ := abs_le.mp (theta h)
  obtain ⟨bl,bu⟩ := h.b.bounds
  obtain ⟨cl,cu⟩ := h.c.bounds
  unfold α
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ (h.pos 1)]
    nlinarith
  · rw [sub_le_iff_le_add,div_le_iff₀ (h.pos 1)]
    nlinarith

theorem cap_error (h : Rates k) : |cap k-1| ≤ 5/10000 := by
  obtain ⟨al,au⟩ := abs_le.mp (alpha h)
  obtain ⟨bl,bu⟩ := abs_le.mp (beta h)
  have hp : 0 < β k := by linarith
  unfold cap
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hp]
    linarith
  · rw [sub_le_iff_le_add,div_le_iff₀ hp]
    linarith

/-- A sufficient pair of comparisons controlling dilution for all m.
Only the linear and quadratic terms need a lower bound. -/
theorem margin {D J O a b m : ℝ} (hd : 0 < D) (hj : 0 < J)
    (ho : 0 < O) (hm : 0 ≤ m)
    (hl : a+b+O ≤ 1+(1/D+1/J)*O) (hq : b ≤ 1/D+1/J) :
    a*m+(1+m)*(O+b*m) ≤ (1+m/D)*(1+m/J)*(O+m) := by
  have h1 := mul_le_mul_of_nonneg_right hl hm
  have h2 := mul_le_mul_of_nonneg_right hq (sq_nonneg m)
  have h3 : 0 ≤ m/D*(m/J)*(O+m) := by positivity
  simp only [div_eq_mul_inv] at *
  linarith only [h1,h2,h3]

theorem box_margin (h : Rates k) {m : ℝ} (hm : 0 ≤ m) :
    α k*m+(1+m)*(k 10+β k*m) ≤
      (1+m/(k 3+k 4))*(1+m/k 7)*(k 10+m) := by
  have hd := add_pos (h.pos 3) (h.pos 4)
  have h1 : 2/5 ≤ 1/(k 3+k 4) := by
    rw [le_div_iff₀ hd]
    linarith [h.d.bounds.2,h.f.bounds.2]
  have h2 : 9/10 ≤ 1/k 7 := by
    rw [le_div_iff₀ (h.pos 7)]
    linarith [h.j.bounds.2]
  apply margin hd (h.pos 7) (h.pos 10) hm
  · linarith [(abs_le.mp (alpha h)).2,(abs_le.mp (beta h)).2,h.o.bounds.1,
      mul_le_mul_of_nonneg_right (add_le_add h1 h2) (h.pos 10).le]
  · linarith [(abs_le.mp (beta h)).2]


theorem identities (h : Rates k) :
    α k*k 1 = k 2*(1-θ k) ∧ θ k*(k 3+k 4) = k 3 ∧
      β k*(k 9+k 10) = k 10 ∧ β k*cap k = α k := by
  have hb : 0 < β k := div_pos (h.pos 10) (add_pos (h.pos 9) (h.pos 10))
  exact ⟨div_mul_cancel₀ _ (h.pos 1).ne',div_mul_cancel₀ _ (add_pos (h.pos 3) (h.pos 4)).ne',
    div_mul_cancel₀ _ (add_pos (h.pos 9) (h.pos 10)).ne',mul_div_cancel₀ _ hb.ne'⟩

theorem capture (h : Rates k) {m E R : ℝ} (hm : 0 ≤ m) {x : Fin 8 → ℝ}
    (hx : Growth.PositiveSteady k m E R x) : k 8*x 6 ≤ cap k := by
  have he := hx.2
  unfold Growth.Steady at he
  rw [envz_field] at he
  have e0 := he 0
  have e2 := he 2
  have e3 := he 3
  have e5 := he 5
  have e6 := he 6
  have e7 := he 7
  simp [h.a] at e0 e2 e3 e5 e6 e7
  have pos := hx.1
  have hc : (k 10+m)*x 7 ≤ k 7*x 5 := by
    linarith only [e6,e7,mul_nonneg hm (pos 6).le]
  have hc' : (k 10+m)*x 7/k 7 ≤ x 5 := (div_le_iff₀ (h.pos 7)).mpr (by rwa [mul_comm (x 5)])
  have ht : (1+m/k 7)*(k 10+m)*x 7 ≤ k 4*x 2 := by
    have h' := mul_le_mul_of_nonneg_left hc' hm
    simp only [div_eq_mul_inv] at h' ⊢
    linarith only [hc,h',e3,e5,mul_nonneg hm (pos 3).le]
  obtain ⟨ha,hd,hb,_⟩ := identities h
  have hd' := add_pos (h.pos 3) (h.pos 4)
  have hθ : 1-θ k = k 4/(k 3+k 4) := by
    rw [eq_div_iff hd'.ne']
    linarith only [hd]
  have hz : α k*((1+m)*x 0+m*x 7) = (1+m/(k 3+k 4))*(k 4*x 2) := by
    rw [show (1+m)*x 0+m*x 7 = k 1*x 1 by linarith only [e0,e7],
      ← mul_assoc,ha,hθ,mul_right_comm,show k 2*x 1 = (k 3+k 4+m)*x 2 by linarith only [e2]]
    field_simp
  have ht' := mul_le_mul_of_nonneg_left ht (show 0 ≤ 1+m/(k 3+k 4) by positivity)
  have hi : (1+m)*(k 10+β k*m)*x 7 ≤ α k*(1+m)*x 0 := by
    linarith only [ht',hz,mul_le_mul_of_nonneg_right (box_margin h hm) (pos 7).le]
  have hl : (k 10+β k*m)*x 7 ≤ α k*x 0 := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+m by positivity)
    linarith only [hi]
  have ho : 0 < β k := div_pos (h.pos 10) (add_pos (h.pos 9) (h.pos 10))
  unfold cap
  rw [le_div_iff₀ ho]
  apply le_of_mul_le_mul_right _ (pos 0)
  linarith only [hl,congrArg (fun z : ℝ => β k*z) e7,congrArg (fun z : ℝ => z*x 7) hb]

#print axioms capture
#print axioms cap_error
end
end GlobalEnvZ.Box
