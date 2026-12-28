import NetSlowCoreAbundantFiniteRouting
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


namespace FiniteBinding
variable {u : AbundantPath P} {v : Fin 11 → ℝ} {q : Fin 11 → ℝ} {f : Filter ℕ}
variable {p : ℕ → AbundantPath P}

namespace Circuit
variable {U V : ℝ}

variable (g : Gains q U V)

theorem chain (pw : 1 ≤ P) (h : q ∈ rateBox P L) (i : Fin 4) :
    0 < weights g i.succ i.castSucc := by
  obtain ⟨pa,_,pc,_,pf,_⟩ := box_positive pw h
  fin_cases i
  · exact pa
  · exact mul_pos pc g.pz
  · exact mul_pos pf g.pt
  exact g.pi

theorem descent {n : ℕ} {w : Fin (n+1) → Fin (n+1) → ℝ}
    (nw : ∀ i j, 0 ≤ w i j) (edge : ∀ i : Fin n, 0 < w i.succ i.castSucc)
    (u : Fin (n+1) → ℝ) (i : Fin (n+1)) (mn : ∀ j, u i ≤ u j)
    (eq : ∀ j, j ≠ 0 → u j = u i → outgoing w u j = 0) :
    u 0 = u i := by
  suffices ∀ j, u j = u i → u 0 = u i from this i rfl
  intro j
  induction j using Fin.induction with
  | zero => exact id
  | succ j ih =>
    intro e
    apply ih
    have a := eq _ (Fin.succ_ne_zero j) e
    by_contra ne
    have lt : u j.succ < u j.castSucc := by rw [e]; exact (mn _).lt_of_ne (Ne.symm ne)
    have neg : outgoing w u j.succ < 0 := by
      apply Finset.sum_neg'
      · intro k _
        exact mul_nonpos_of_nonneg_of_nonpos (nw _ _) (sub_nonpos.mpr (e.le.trans (mn k)))
      exact ⟨j.castSucc,Finset.mem_univ _,mul_neg_of_pos_of_neg (edge j) (sub_neg.mpr lt)⟩
    exact neg.ne a

theorem stationary_min {w : Species} {c : ℝ} {u d : Species → ℝ}
    (hx : x ∈ pathBox P) (hw : w ∈ hull x) (hc : 0 ≤ c)
    (cu : Continuous u) (cd : Continuous d)
    (row : ∀ t, HasDerivAt (fun s => c*u (x s)) (d (x t)) t)
    (mn : ∀ z ∈ hull x, u w ≤ u z) : d w = 0 := by
  obtain ⟨y,eq,tr⟩ := translate hx hw
  have loc : IsLocalMin (fun s => c*u (y s)) 0 :=
    Eventually.of_forall fun s => mul_le_mul_of_nonneg_left
      (by rw [eq]; exact mn _ (tr.mem s)) hc
  rw [← eq]
  exact loc.hasDerivAt_eq_zero (tr.rows _ _ (continuous_const.mul cu) cd row 0)

end Circuit
#print axioms Circuit.descent
#print axioms Circuit.stationary_min
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
