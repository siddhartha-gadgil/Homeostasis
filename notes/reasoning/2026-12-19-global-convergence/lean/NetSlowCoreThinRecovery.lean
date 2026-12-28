import NetSlowCoreThinDrift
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


def driftWeight (k : Nine.Rates) (m : ℝ) (v : Species) :=
  m+k 8*Critical.β k*v 0

set_option maxHeartbeats 1800000 in
theorem drift_recovery (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (bd : ∀ z ∈ S, ∀ i : Fin 6, i ≤ 3 → |six (z-v) i| ≤ D)
    (err : ∀ z ∈ S, (IsMinOn (Critical.W k) S z ∨ IsMaxOn (Critical.W k) S z) →
      |k 8*Critical.β k*(z 0-v 0)*(z 6-Growth.Y k)| ≤ B)
    (hu : u ∈ S) :
    driftWeight k m v * mag5 (u-v) ≤ driftWeight k m v * ((9+2*Cut.factor k)*D)+B := by
  obtain ⟨a,ha,mn⟩ := hs.compact.exists_isMinOn ⟨u,hu⟩ (continuous_W k).continuousOn
  obtain ⟨b,hb,mx⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩ (continuous_W k).continuousOn
  have pd : 0 < driftWeight k m v := add_pos_of_nonneg_of_pos hm
    (mul_pos (Critical.coeff hk).2.2.2 (hp.1 0))
  have ca := drift_extreme hk hm hs ha hp tp (bd a ha) (err a ha (.inl mn)) (.inl mn)
  have cb := drift_extreme hk hm hs hb hp tp (bd b hb) (err b hb (.inr mx)) (.inr mx)
  have cw : driftWeight k m v*|Critical.W k u-Critical.W k v| ≤
      driftWeight k m v*((1+Cut.factor k)*D)+B := by
    rcases le_total (Critical.W k u) (Critical.W k v) with h|h
    · apply le_trans _ ca
      apply mul_le_mul_of_nonneg_left _ pd.le
      rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr
        (le_trans (show Critical.W k a ≤ Critical.W k u from mn hu) h))]
      linarith only [show Critical.W k a ≤ Critical.W k u from mn hu]
    apply le_trans _ cb
    apply mul_le_mul_of_nonneg_left _ pd.le
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr
      (le_trans h (show Critical.W k u ≤ Critical.W k b from mx hu)))]
    exact sub_le_sub (mx hu) le_rfl
  have y := critical_compare hk (hs.totals u hu) tp (bd u hu)
  have yc : |(u-v) 6| ≤ (1+Cut.factor k)*D+|Critical.W k u-Critical.W k v| := by
    simpa using (abs_sub ((Critical.W k u-Critical.W k v)+(u-v) 6)
      (Critical.W k u-Critical.W k v)).trans (add_le_add y le_rfl)
  have h : |(u-v) 7| ≤ D := bd u hu 0 (by decide)
  have x : |(u-v) 0+(u-v) 7| ≤ D := bd u hu 1 (by decide)
  have z : |(u-v) 0+(u-v) 7+(u-v) 1| ≤ D := bd u hu 2 (by decide)
  have t : |(u-v) 0+(u-v) 1+(u-v) 2+(u-v) 7| ≤ D := bd u hu 3 (by decide)
  have rows : |(u-v) 0| ≤ 2*D ∧ |(u-v) 1| ≤ 2*D ∧ |(u-v) 2| ≤ 2*D := by
    repeat' apply And.intro
    all_goals apply abs_le.mpr; constructor <;> linarith only [abs_le.mp h,abs_le.mp x,abs_le.mp z,abs_le.mp t]

  have l : mag5 (u-v) ≤ (9+2*Cut.factor k)*D+
      |Critical.W k u-Critical.W k v|-(1+Cut.factor k)*D := by
    unfold mag5 size
    linarith only [rows,h,yc]
  linarith only [cw,mul_le_mul_of_nonneg_left l pd.le]

#print axioms drift_recovery
end
end GlobalEnvZ.Crossing.Net.SlowCore
