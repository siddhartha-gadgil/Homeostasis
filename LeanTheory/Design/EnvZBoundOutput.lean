/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZOptimum

/-! # Free and complex-bound OmpR-P have different abundance trade-offs -/
@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Growth.BoundOutput

abbrev unit : Fin 11 → ℝ := fun _ => 1
theorem rates (i : Fin 11) : 0 < unit i := zero_lt_one

/-- Count free OmpR-P and the dephosphorylation complex. In the transfer complex
the phosphate is still on EnvZ. -/
def value (x : Fin 8 → ℝ) := x 6+x 7

variable {I E y s : ℝ} {x : Fin 8 → ℝ}

theorem bound (hx : PositiveSteady unit 1 E I x) :
    3*value x = I+x 6-x 4 ∧ 3*value x < I := by
  have heq : x = ![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7] := by funext i; fin_cases i <;> rfl
  have hs := hx.2
  rw [heq,balances zero_lt_one] at hs
  simp only [unit] at hs
  obtain ⟨h7,h1,h2,h5,h4,h3,_,hi⟩ := hs
  have h0 := hx.1 0
  have hp := hx.1 3
  have hy := hx.1 6
  have hh := hx.1 7
  have hlt : x 3 < x 0 := by linarith
  have hr : x 6 < x 4 := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith [mul_lt_mul_of_pos_right hlt hy]
  unfold value
  constructor <;> linarith

theorem coeffs (y : ℝ) :
    ca unit 1 y = y*f unit 1 y ∧ cb unit 1 y = 4*f unit 1 y+3 ∧
    cc unit 1 y = 2*y+2*y*f unit 1 y+2*f unit 1 y := by
  simp only [ca,cb,cc,n,g,b,H,unit]
  constructor
  · ring
  · constructor <;> ring

theorem near (hy : 0 < y) (hsmall : y < 1 / 4) (hI : 20 * y < I) :
    ∃ E x, PositiveSteady unit 1 E I x ∧ I-12*y < 3*value x := by
  have hd : 1/3 < D unit 1 y := by
    unfold D J H g unit
    linarith
  have hd' : 0 < D unit 1 y := by linarith
  have hf : 0 < f unit 1 y := div_pos (by positivity) hd'
  have hle : f unit 1 y < 3*y := by
    rw [f,div_lt_iff₀ hd']
    linarith [mul_lt_mul_of_pos_left hd hy]
  obtain ⟨ha,hb,hc⟩ := coeffs y
  let P := fun s => ca unit 1 y + (cc unit 1 y-I)*s+cb unit 1 y*s^2
  have h0 : 0 < P 0 := by simpa [P,ha] using mul_pos hy hf
  have h1 : P y < 0 := by
    have h : f unit 1 y+(2*y+2*y*f unit 1 y+2*f unit 1 y-I)+(4*f unit 1 y+3)*y < 0 := by
      nlinarith
    unfold P
    rw [ha,hb,hc]
    linarith [mul_neg_of_pos_of_neg hy h]
  obtain ⟨s,⟨hs,hsy⟩,heq⟩ := intermediate_value_Icc' hy.le
    (show ContinuousOn P _ by unfold P; fun_prop) ⟨h1.le,h0.le⟩
  have hp := hs.lt_of_ne (by rintro rfl; linarith)
  have hr : I = regulator unit 1 y s := by
    unfold regulator cost
    unfold P at heq
    field_simp
    linarith
  have hx := (totals rates zero_lt_one hy hp hd').mpr ⟨rfl,hr⟩
  refine ⟨_,_,hx,?_⟩
  rw [(bound hx).1]
  have h4 : state unit 1 y s 4 = 2*f unit 1 y*(1+2*s)+3*s := by
    change n unit 1*(b unit 1*adp unit 1 y s*y+1*y/unit 7)/(y/s) = _
    unfold n b adp g H unit
    field_simp
    ring
  rw [h4,show state unit 1 y s 6 = y from rfl]
  nlinarith [mul_le_mul_of_nonneg_left hsy hf.le]

/-- At unit rates and dilution, the supremum of the combined output is I/3.
It is never attained, even though free output has a unique optimum. -/
theorem sharp (hi : 0 < I) :
    (∀ E x, PositiveSteady unit 1 E I x → value x < I / 3) ∧
    ∀ w, w < I / 3 → ∃ E x, PositiveSteady unit 1 E I x ∧ w < value x := by
  refine ⟨fun E x hx => by linarith [(bound hx).2],?_⟩
  intro w hw
  let y := min (1/8) (min (I/40) ((I-3*w)/24))
  have hp : 0 < y := by
    unfold y
    have : 0 < I-3*w := by linarith
    positivity
  have h : y ≤ 1/8 := min_le_left _ _
  have h' : y ≤ I/40 := (min_le_right _ _).trans (min_le_left _ _)
  have h'' : y ≤ (I-3*w)/24 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨E,x,hx,he⟩ := near (I := I) hp (by linarith) (by linarith)
  exact ⟨E,x,hx,by linarith⟩

end LeanTheory.CRN.Design.Growth.BoundOutput
