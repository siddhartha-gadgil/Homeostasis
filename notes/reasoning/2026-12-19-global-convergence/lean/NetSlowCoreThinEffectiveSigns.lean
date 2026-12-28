import NetSlowCoreThinEffective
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


variable {K : ℝ}
set_option maxHeartbeats 1800000 in
theorem effective_signs {s : ℝ} (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m)
    (hs : Core k m E R S) (pb : 0 < b) (pg : 0 < g) (pd : 0 < d)
    (eb : β = Critical.β k) (pβ : 0 < β) (one : β ≤ 1)
    (hd : k 0*d=1) (hg : k 2*g=k 1*d) (hb : k 4*b=k 3*g) (be : β*(k 9+k 10)=k 10)
    (scale : ∀ x ∈ S, Scale (effectiveRates k) m A C H x) (proj : PlaneBound S (K*k 7))
    (ps : 0 ≤ s) (ks : K ≤ s) (ss : K+shiftCost A H K (b+g+d) ≤ s)
    (small : s*k 7 ≤ 1/2) (cost : ∀ x ∈ S, ∀ p ∈ S, 2*(k 5*(x 4+p 3))*s ≤ 1/2)
    (err : errorCost A C H K (b+g+d) (k 10)*k 7 ≤ 1/8) :
    Signs k m E R b g d β S := by
  intro x hx p hp v c
  have l := proj x hx p hp
  have a := shift_change (effective_pos hk) pb pg pd (hs.nonneg x hx) (hs.nonneg p hp) (scale x hx) (scale p hp) l zero_lt_one le_rfl
  change |(corrected (effectiveRates k) b g d 1 x-corrected (effectiveRates k) b g d 1 p)-
      (Cut.total x-Cut.total p)| ≤ shiftCost A H K (b+g+d)*k 7*distance x p at a
  have n : 0 ≤ distance x p := by unfold distance; positivity
  have w : |v-(Cut.total x-Cut.total p)| ≤ s*k 7*distance x p := by
    have eq : v-(Cut.total x-Cut.total p) = (1-β)*(x 7-p 7)+
        ((corrected (effectiveRates k) b g d 1 x-corrected (effectiveRates k) b g d 1 p)-
          (Cut.total x-Cut.total p)) := by
      have e : effectiveRates k 8 = β*k 8 := by rw [eb]; rfl
      unfold v corrected
      rw [e]
      ring
    rw [eq]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr one)]
    have h : |x 7-p 7| ≤ K*k 7*distance x p := (paired x p).2.trans l
    linarith only [a,h,mul_nonneg pβ.le (abs_nonneg (x 7-p 7)),
      mul_le_mul_of_nonneg_right ss (mul_nonneg (hk 7).le n)]
  have z := w.trans (mul_le_mul_of_nonneg_right small n)
  refine ⟨(compare_plane (le_refl (1/2:ℝ)) z).1,?_,?_⟩
  · intro h
    refine flux_u hk he hm hs hx hp pb pg pβ hd hg hb be z ?_ (sub_nonneg.mp h)
    have e (z : Species) : remainder (effectiveRates k) m b g d z = β*remainder k m b g d z := by
      change Critical.β k*k 8 * (z 0*z 7-pooled k m z*lag b g d z) = _
      rw [eb]
      unfold remainder
      ring
    have r := rem_change (effective_pos hk) pb pg pd (hs.nonneg x hx) (hs.nonneg p hp)
      (scale x hx) (scale p hp) l hm
    rw [e,e,← mul_sub] at r
    change |β*(remainder k m b g d x-remainder k m b g d p)| ≤
      errorCost A C H K (b+g+d) (k 10)*k 7^2*distance x p at r
    apply r.trans
    linarith only [mul_le_mul_of_nonneg_right err (mul_nonneg (hk 7).le n)]
  intro h
  exact flux_c hk he hr hm hs hx hp ps w (l.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ks (hk 7).le) n)) small (cost x hx p hp) (sub_nonneg.mp h)

#print axioms effective_signs

end
end GlobalEnvZ.Crossing.Net.SlowCore
