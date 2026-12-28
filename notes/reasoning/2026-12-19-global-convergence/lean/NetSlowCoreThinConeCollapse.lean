import NetSlowCoreThinConeForces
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


variable {ω : ℝ}

set_option maxHeartbeats 1800000 in
theorem cone_collapse (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (hs : Core k m E R S) (pm : 0 < m) (pp : 1 ≤ P) (pq : 0 < q) (pw : 0 < ω)
    (force : ∀ x ∈ S, ∀ y ∈ S, ConeForces (coneWeights P) ω t 0 m q (x-y) (vel k m E R x y)) :
    S.Subsingleton := by
  apply SlowCore.collapse hk he hr pm.le (L := 1+7*coneTop P*|t|+|t|/ω) hs _
    (fun h => False.elim (pm.ne' h))
  intro x hx y hy i
  have pr (j) := zero_lt_one.trans_le (cone_weights pp j).1
  have bd (j) : |coneRow ω (x-y) j| ≤ coneWeights P j*|t*Cut.total (x-y)| := by
    have b := cone_projection hs pm.le pq pr force hx hy j
    unfold coneGap at b
    rw [zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at b
    rw [mul_comm,← div_le_iff₀ (pr j),← sq_le_sq₀ (div_nonneg (abs_nonneg _) (pr j).le)
      (abs_nonneg _),div_pow,sq_abs,sq_abs,← div_pow]
    exact sub_nonpos.mp b
  have ca := cone_size pp (abs_nonneg _) bd
  rw [abs_mul,Cut.total_sub,← mul_assoc] at ca
  have c : |ω*(x-y) 5| ≤ 1*|t*Cut.total (x-y)| := bd 4
  rw [one_mul,abs_mul,abs_mul,abs_of_pos pw,Pi.sub_apply,Cut.total_sub] at c
  have cc : |x 5-y 5| ≤ |t|/ω*|Cut.total x-Cut.total y| := by
    rwa [div_mul_eq_mul_div,le_div_iff₀ pw,mul_comm |x 5-y 5|]
  apply le_trans _ (show |Cut.total x-Cut.total y|+size (x-y)+|x 5-y 5| ≤ _ by
    rw [add_mul,add_mul,one_mul]
    gcongr)
  have e (z : Species) (hz : z ∈ S) : z 0+z 1+z 2+z 3+z 5+z 7 = E :=
    congrFun (hs.totals z hz) 0
  have r (z : Species) (hz : z ∈ S) : z 4+z 5+z 6+z 7 = R :=
    congrFun (hs.totals z hz) 1
  have v (j : Fin 8) := abs_le.mp (le_refl |x j-y j|)
  have u := abs_le.mp (le_refl |Cut.total x-Cut.total y|)
  simp only [size,Pi.sub_apply,Cut.total] at u ⊢
  fin_cases i <;> simp <;> try positivity
  all_goals apply abs_le.mpr; constructor <;>
    linarith only [v 0,v 1,v 2,v 5,v 7,u,e x hx,e y hy,r x hx,r y hy]


#print axioms cone_collapse
end
end GlobalEnvZ.Crossing.Net.SlowCore
