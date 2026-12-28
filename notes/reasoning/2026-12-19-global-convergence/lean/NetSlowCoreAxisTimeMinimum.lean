import NetSlowCoreAxisTimeSmall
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


open Critical.Copy Critical.Copy.Passage
variable {δ : ℝ}

theorem time_minimum {f : ℝ → ℝ} (ht : t ∈ Icc (-T) T) (lt : -T < t)
    (m : IsMinOn f (Icc (-T) T) t) (h : HasDerivAt f d t) : d ≤ 0 := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp h).1
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds lt)]
    with s hs hl
  have a : s < t := hs
  have b : -T < s := hl
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (m ⟨b.le,a.le.trans ht.2⟩))
    (sub_nonpos.mpr a.le)

theorem time_floor {F G : ℝ → Copy.Rows} (pe : 0 < ε)
    (cf : ∀ i, Continuous (fun t => F t i))
    (df : ∀ t ∈ Icc (-T) T, ∀ i, HasDerivAt (fun s => F s i) (G t i) t)
    (init : ∀ i, 4*T*ε ≤ F (-T) i)
    (drift : ∀ t ∈ Icc (-T) T, ∀ i, (∀ j, F t i ≤ F t j) → -ε ≤ G t i)
    (t : ℝ) (ht : t ∈ Icc (-T) T) (i : Copy.Row) : 0 ≤ F t i := by
  let A := fun i s => F s i+2*ε*s
  have cont (j) : Continuous (A j) := (cf j).add (continuous_const.mul continuous_id)
  choose w hw mx using fun j => isCompact_Icc.exists_isMinOn
    (show (Icc (-T) T).Nonempty from ⟨t,ht⟩) (cont j).continuousOn
  obtain ⟨j,hj⟩ := Finite.exists_min (fun i => A i (w i))
  have top (l) (s) (hs : s ∈ Icc (-T) T) : A j (w j) ≤ A l s :=
    (hj l).trans (mx l hs)
  have b := top i t ht
  rcases (hw j).1.eq_or_lt with e|e
  · unfold A at b
    rw [← e] at b
    linarith only [b,init j,mul_le_mul_of_nonneg_left ht.2 pe.le]
  have h := time_minimum (hw j) e (mx j) ((df _ (hw j) j).add
    ((hasDerivAt_id' (w j)).const_mul (2*ε)))
  have d := drift _ (hw j) j (fun l => by
    have a := top l _ (hw j)
    unfold A at a
    linarith only [a])
  linarith only [d,h,pe]

#print axioms time_minimum
#print axioms time_floor
end
end GlobalEnvZ.Crossing.Net.SlowCore
