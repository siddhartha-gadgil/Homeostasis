import NetSlowCoreAbundantFiniteLimits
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

variable {y : ℝ → Species} {w : Species}

theorem System.constant_zero (h : System P L q v x) (pw : 1 ≤ P) (tr : Translate x y)
    (fixed : ∀ s, y s = y 0) (t : ℝ) : y t = 0 := by
  have a (U V : Species → ℝ) (cu : Continuous U) (cv : Continuous V)
      (d : ∀ r, HasDerivAt (fun s => U (x s)) (V (x r)) r) : V (y t) = 0 := by
    have r := tr.rows U V cu cv d t
    rw [show (fun s => U (y s)) = (fun _ : ℝ => U (y 0)) from
      funext fun s => congrArg U (fixed s)] at r
    exact r.unique (hasDerivAt_const _ _)
  have st (i) : poolDrive q (y t) 0 i = 0 :=
    a (fun z => poolRead q z i) (fun z => poolDrive q z 0 i)
      ((pool_read_cont i).comp (continuous_const.prodMk continuous_id))
      ((pool_drive_cont i).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      (fun s => h.rows s i)
  have b := a (fun z => z 7) (reaction q v) (continuous_apply 7)
    (by unfold reaction; fun_prop) h.binding
  have cl : IsClosed {z : Species | balanced z ∧ 0 ≤ v 6+v 10*z 6} := by
    simp only [balanced,ofPred_and]
    exact ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)).inter (isClosed_le continuous_const (by fun_prop))
  have g : balanced (y t) ∧ 0 ≤ v 6+v 10*y t 6 := by
    apply closure_minimal _ cl (tr.mem t)
    rintro _ ⟨s,rfl⟩
    exact ⟨h.totals s,h.physical s 6 (by decide)⟩
  obtain ⟨_,_,_,_,_,po⟩ := box_positive pw h.rates
  have hl : 0 < v 9+q 10+q 9 := add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos (h.nonneg 9) po) (h.rates.1 9).1
  exact binding_zero g.2 h.adp hl pw h.rates st g.1 (sub_eq_zero.mp b)

theorem System.exclude (h : System P L q v x) (pw : 1 ≤ P)
    {η : ℝ} (sign : firstSign η x)
    {V D : Species → ℝ} (cv : ContinuousOn V (hull x)) (cd : ContinuousOn D (hull x))
    (nn : ∀ z ∈ hull x, 0 ≤ D z)
    (opp : ∀ t, ∃ p, HasDerivAt (fun s => V (x s)) p t ∧
      p+D (x t) ≤ (x t 0+η*deriv (fun s => x s 0) t)*deriv (fun s => x s 6) t)
    (rigid : ∀ y, Translate x y → (∀ t, D (y t) = 0) → ∀ s, y s = y 0) : False := by
  obtain ⟨W,cw,dw⟩ := sign
  have up : Ends.rises (W-V) D x := by
    intro t
    obtain ⟨a,l,da⟩ := dw t
    obtain ⟨b,db,e⟩ := opp t
    exact ⟨a-b,by linarith only [e,l],da.sub db⟩
  have eq := Ends.collapse h.box (cw.sub cv) cd nn up
    (fun y tr z => h.constant_zero pw tr (rigid y tr z))
  obtain ⟨i,b⟩ := h.box.1
  simp [eq] at b

#print axioms System.constant_zero
#print axioms System.exclude
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
