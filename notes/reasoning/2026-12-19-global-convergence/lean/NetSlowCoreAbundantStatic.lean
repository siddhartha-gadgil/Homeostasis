import NetSlowCoreAbundantClosedLink
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {c p r z y l a t : ℝ}

variable {e h Y P U s : ℝ}


variable {p : ℕ → AbundantPath P} {f : Filter ℕ} {q : Fin 11 → ℝ}

theorem box_positive (pw : 1 ≤ P) (h : q ∈ rateBox P L) :
    0 < q 0 ∧ 0 < q 1 ∧ 0 < q 2 ∧ 0 < q 3 ∧ 0 < q 4 ∧ 0 < q 10 := by
  obtain ⟨_,a,b,c,d,r,o,_⟩ := h
  have pp := zero_lt_one.trans_le pw
  have pos (x : ℝ) (e : 1 ≤ P*x) : 0 < x :=
    pos_of_mul_pos_right (zero_lt_one.trans_le e) pp.le
  exact ⟨pos _ a,pos _ b,pos _ c,pos_of_mul_pos_right ((pos _ c).trans_le d) pp.le,pos _ r,pos _ o⟩

theorem static_donor (pw : 1 ≤ P) (h : q ∈ rateBox P L)
    (st : ∀ i, poolDrive q u 0 i = 0) (t : 0 ≤ u 2) :
    0 ≤ donorPool u ∧ 0 ≤ q 4*u 2-q 9*donorPool u ∧
    (u 2 = 0 → donorPool u = 0 ∧ u 5 = 0) := by
  have pf := (box_positive pw h).2.2.2.2.1
  have a := (h.1 5).1
  have b := (h.1 6).1
  have m := (h.1 9).1
  have id : q 5*q 7*q 8 = q 6 := h.2.2.2.2.2.2.2.2.2
  let j := q 4*u 2-q 9*donorPool u
  have e : donorPool u = q 5*(1+q 6*q 9)*j := by
    have l := st 3
    have r := st 4
    simp [poolDrive] at l r
    unfold j
    linarith only [congrArg (fun x => (1+q 6*q 9)*x) l,
      congrArg (fun x => q 5*q 7*q 9*x) r,congrArg (fun x => q 9*donorPool u*x) id]
  have g : (1+q 9*(q 5*(1+q 6*q 9)))*j = q 4*u 2 := by
    have k : j = q 4*u 2-q 9*donorPool u := rfl
    linarith only [k,congrArg (fun x => q 9*x) e]
  have p : 0 < 1+q 9*(q 5*(1+q 6*q 9)) := by positivity
  have nj : 0 ≤ j := nonneg_of_mul_nonneg_right (g.symm ▸ mul_nonneg pf.le t) p
  refine ⟨e.symm ▸ mul_nonneg (by positivity) nj,nj,?_⟩
  intro z
  rw [z,mul_zero] at g
  rw [(mul_eq_zero.mp g).resolve_left p.ne',mul_zero] at e
  refine ⟨e,?_⟩
  have r := st 4
  simp [poolDrive,e] at r
  apply (mul_eq_zero.mp (show (1+q 9*q 6)*u 5 = 0 by linarith only [r])).resolve_left
  positivity

#print axioms box_positive
#print axioms static_donor
end
end GlobalEnvZ.Crossing.Net.SlowCore
