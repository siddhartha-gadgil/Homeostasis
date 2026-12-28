import NetSlowCoreAxisPairPeak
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


open Critical.Copy
variable {ν δ : ℝ}

theorem frame_of_bound (pm : 0 < M) (pp : 0 < p)
    (bd : ∀ j, ∀ u ∈ S, ∀ v ∈ S, pairScore k p ν B j (u-v) ≤ M) :
    PairFrame k p ν B M S := by
  refine ⟨pm,?_⟩
  intro u hu v hv
  have r := pair_radius_pos pm p (Copy.D k (u-v))
  have h (i) : |pairRead k ν B i (u-v)| ≤ normScale k M p (u-v) := by
    apply le_of_sq_le_sq _ r.le
    rw [sq_abs,radius_sq pm]
    exact sub_le_iff_le_add.mp (bd i u hu v hv)
  exact ⟨r,radius_scalar pm pp _,fun i j => (le_abs_self _).trans (h (.inl (i,j))),
    fun i => h (.inr i)⟩

theorem pair_hit {i : PairIndex} (pm : 0 < M)
    (eq : pairScore k p ν B i u = M) (n : 0 ≤ pairRead k ν B i u) :
    pairRead k ν B i u = normScale k M p u := by
  have b : pairRead k ν B i u ^ 2 = normScale k M p u ^ 2 := by
    unfold normScale
    rw [radius_sq pm]
    exact sub_eq_iff_eq_add.mp eq
  exact (sq_eq_sq₀ n (pair_radius_pos pm p _).le).mp b

theorem sensor_rescale (ν B r : ℝ) (z : Species) (i : Fin 3) :
    sensorRows ν (1/B/r) z i = sensorRows ν (1/B) z i/r := by
  fin_cases i <;> norm_num [sensorRows] <;> ring

#print axioms frame_of_bound
#print axioms pair_hit
#print axioms sensor_rescale
end
end GlobalEnvZ.Crossing.Net.SlowCore
