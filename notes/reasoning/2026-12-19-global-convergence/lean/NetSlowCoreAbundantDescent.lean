import NetSlowCoreAbundantStorage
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


namespace Instant
variable {A B O g f r o m Z T a d : ℝ}

theorem descent {V D : Species → ℝ} (hc : IsCompact S) (mem : ∀ s, x s ∈ S)
    (cv : Continuous V) (cd : Continuous D)
    (diff : ∀ s, HasDerivAt (fun t => V (x t)) (-D (x s)) s)
    (vn : ∀ z, 0 ≤ V z) (dn : ∀ z, 0 ≤ D z) (zero : ∀ z, D z = 0 → V z = 0)
    (t : ℝ) : D (x t) = 0 := by
  have c : Continuous (fun s => V (x s)) :=
    continuous_iff_continuousAt.mpr fun s => (diff s).continuousAt
  have mono (a b : ℝ) (h : a ≤ b) : V (x b) ≤ V (x a) := by
    rcases h.eq_or_lt with eq|lt
    · exact eq ▸ le_rfl
    obtain ⟨s,_,e⟩ := exists_hasDerivAt_eq_slope _ _ lt c.continuousOn (fun s _ => diff s)
    have d := (eq_div_iff (sub_pos.mpr lt).ne').mp e
    linarith only [d,mul_nonneg (dn (x s)) (sub_nonneg.mpr h)]
  have flat (b : ℝ) : V (x b) = 0 := by
    by_contra ne
    have pb := (vn _).lt_of_ne (Ne.symm ne)
    have kp := hc.inter_right (isClosed_le (continuous_const (y := V (x b))) cv)
    obtain ⟨z,hz,minD⟩ := kp.exists_isMinOn ⟨x b,mem b,show V (x b) ≤ V (x b) from le_rfl⟩ cd.continuousOn
    obtain ⟨w,_,maxV⟩ := hc.exists_isMaxOn ⟨x b,mem b⟩ cv.continuousOn
    have pz : 0 < D z := (dn _).lt_of_ne (fun e => (pb.trans_le hz.2).ne' (zero z e.symm))
    let a := b-(V w+1)/D z
    have lt : a < b := sub_lt_self _ (div_pos (by linarith only [vn w]) pz)
    obtain ⟨s,hs,e⟩ := exists_hasDerivAt_eq_slope _ _ lt c.continuousOn (fun s _ => diff s)
    have d := (eq_div_iff (sub_pos.mpr lt).ne').mp e
    have l : D z ≤ D (x s) := minD ⟨mem s,mono s b hs.2.le⟩
    have u : V (x a) ≤ V w := maxV (mem a)
    have eq : (b-a)*D z = V w+1 := by unfold a; rw [sub_sub_cancel,div_mul_cancel₀ _ pz.ne']
    linarith only [d,eq,u,pb,mul_le_mul_of_nonneg_right l (sub_pos.mpr lt).le]
  have h := diff t
  rw [show (fun s => V (x s)) = (fun _ : ℝ => (0:ℝ)) from funext flat] at h
  exact neg_eq_zero.mp (h.unique (hasDerivAt_const _ _))

#print axioms descent
end Instant
end
end GlobalEnvZ.Crossing.Net.SlowCore
