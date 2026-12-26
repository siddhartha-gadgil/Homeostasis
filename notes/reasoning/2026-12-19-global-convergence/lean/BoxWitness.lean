import BoxBall
import BoxWeights

namespace GlobalEnvZ.Box
open GlobalEnvZ.Ball
noncomputable section

variable {k : Kinetics} {n l j : ℕ}

theorem col_bound (h : Rates k) (hn : n < 86) :
    gauge (body k) (lift (row n).u) ≤ radius k n := by
  apply gauge_le_of_mem (positive h hn).le
  exact ⟨point k n,vertex_mem k hn,smul_inv_smul₀ (positive h hn).ne' _⟩

theorem signed_bound (h : Rates k) (hn : n < 124) :
    gauge (body k) (lift (col n)) ≤ 2501/2500 := by
  by_cases ht : n < 62
  · rw [col,ite_eq_left ht]
    exact (col_bound h (by omega : n < 86)).trans (bounds h (by omega)).2
  have hh : n-62 < 86 := by omega
  rw [col,ite_eq_right ht,show lift (-(row (n-62)).u) = -lift (row (n-62)).u by ext; simp [lift],
    gauge_neg (fun _ => neg_mem)]
  exact (col_bound h hh).trans (bounds h hh).2

theorem sum_bound (h : Rates k) (c : Bool) (w : Weights)
    (hw : ∀ p ∈ w, p.1 < 124 ∧ (c = true → p.1 < 62 ∧ onFace p.1 = true)) :
    gauge (body k) (lift (sumCols w)) ≤
      if c then -W k (lift (sumCols w))/96000 else 2501/2500*mass w := by
  induction w with
  | nil => simp [sumCols,mass,W,show lift 0 = 0 by ext; simp [lift]]
  | cons p w ih =>
    obtain ⟨i,a⟩ := p
    specialize ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
    obtain ⟨hi,ha⟩ := hw (i,a) List.mem_cons_self
    have he : lift (sumCols ((i,a)::w)) = (a:ℝ) • lift (col i) + lift (sumCols w) := by
      ext t
      simp [lift,sumCols]
    rw [he]
    refine (gauge_add_le (convex k) (absorbs h) _ _).trans ?_
    rw [gauge_smul_of_nonneg (Nat.cast_nonneg a),smul_eq_mul]
    cases c
    · simp only [Bool.false_eq_true,ite_false,mass,Nat.cast_add] at ih ⊢
      linarith only [ih,mul_le_mul_of_nonneg_left (signed_bound h hi) (Nat.cast_nonneg (α := ℝ) a)]
    · obtain ⟨hl,hf⟩ := ha rfl
      simp only [ite_true] at ih ⊢
      have hu : i < 62 := hl
      rw [col,ite_eq_left hu]
      have he' : ∀ (y z : X), W k ((a:ℝ) • y + z) = a*W k y + W k z := by
        intros
        simp [W]
        ring
      rw [he',face k hf]
      linarith only [ih,mul_le_mul_of_nonneg_left (col_bound h (by omega : i < 86))
        (Nat.cast_nonneg (α := ℝ) a)]

def budget (k : Kinetics) (n : ℕ) (c : Bool) (x : X) : ℝ :=
  if c then -W k x/96000 else radius k n

theorem witness (h : Rates k) (hn : n < 86) {w : Witness} {c : Bool}
    (hw : good n l j c w = true) :
    gauge (body k) ((100000:ℝ)⁻¹ • lift (target n l j)) ≤
      budget k n c ((100000:ℝ)⁻¹ • lift (target n l j)) := by
  unfold good at hw
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
    Nat.blt_eq, Nat.ble_eq, beq_iff_eq] at hw
  obtain ⟨⟨⟨hp,hw⟩,hm⟩,he⟩ := hw
  have hs := sum_bound h c w.2 (fun p h' =>
    ⟨(hw p h').1,fun hc => (hw p h').2.resolve_left (by simp [hc])⟩)
  have ht : lift (sumCols w.2) = (w.1:ℝ) • ((100000:ℝ)⁻¹ • lift (target n l j)) := by
    ext i
    have hi : 100000*lift (sumCols w.2) i = (w.1:ℝ)*lift (target n l j) i := by
      unfold lift
      exact_mod_cast he i (by fin_cases i <;> simp)
    simp only [Pi.smul_apply,smul_eq_mul]
    linarith only [hi]
  have hd : 0 < (w.1:ℝ) := by exact_mod_cast hp
  rw [ht,gauge_smul_of_nonneg hd.le,smul_eq_mul] at hs
  apply le_of_mul_le_mul_left _ hd
  refine hs.trans ?_
  cases c
  · have h' : 2501*(mass w.2:ℝ) ≤ 2499*w.1 := by exact_mod_cast hm.resolve_left (by simp)
    simp only [budget,Bool.false_eq_true,ite_false]
    linarith only [h',mul_le_mul_of_nonneg_left (bounds h hn).1 hd.le]
  · simp [budget,W]
    exact le_of_eq (by ring)

#print axioms witness
end
end GlobalEnvZ.Box
