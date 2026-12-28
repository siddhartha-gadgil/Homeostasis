import NetSlowCoreThinLocal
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


theorem local_exit (pp : 1 ≤ P) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k P → k 10 ≤ P →
      0 < E → 0 < R → 0 < m → speed k E R < δ → ¬ Cut.ClassGlobal k m E R →
      k 6+k 7 < 2*exitSlope P*speed k E R ∧ k 5*E < captureSlope P*speed k E R ∧
      ∀ S, Core k m E R S → ∀ z ∈ S,
        ∃ V, Core k m E R V ∧ z ∈ V ∧ ∃ u ∈ V, k 5*u 4 ≤ 2*exitSlope P*speed k E R := by
  obtain ⟨a,pa,fa⟩ := free_global pp
  obtain ⟨b,pb,fb⟩ := cone_global pp
  refine ⟨min a b,lt_min pa pb,?_⟩
  intro k m E R hk w o he hr pm s bad
  obtain ⟨sa,sb⟩ := lt_min_iff.mp s
  have ex : k 6+k 7 < 2*exitSlope P*speed k E R :=
    lt_of_not_ge fun h => bad (fa hk w o he hr pm sa (.inl h))
  refine ⟨ex,lt_of_not_ge (fun h => bad (fa hk w o he hr pm sa (.inr h))),?_⟩
  intro S hs z hz
  by_cases e : speed k E R = k 7
  · have low : ¬ ∀ V, Core k m E R V → ∀ u ∈ V,
        2*exitSlope P*speed k E R ≤ k 5*(u 4+u 3) :=
      fun h => bad (fb hk w o he hr pm sb (.inr ⟨e,h⟩))
    push Not at low
    obtain ⟨V,hv,u,hu,l⟩ := low
    refine ⟨S ∪ V,union_core hs hv,Or.inl hz,u,Or.inr hu,?_⟩
    linarith only [l,mul_nonneg (hk 5).le (hv.nonneg u hu 3)]
  refine ⟨S,hs,hz,z,hz,?_⟩
  have l : k 5*(R+E) ≤ k 6+k 7 := by
    by_contra! h
    apply e
    unfold speed
    apply min_eq_left
    rw [le_div_iff₀ (add_pos (hk 6) (hk 7))]
    linarith only [mul_le_mul_of_nonneg_right h.le (hk 7).le]
  have r : z 4+z 5+z 6+z 7 = R := congrFun (hs.totals z hz) 1
  have n := hs.nonneg z hz
  have a : z 4 ≤ R+E := by linarith only [r,n 5,n 6,n 7,he]
  exact (mul_le_mul_of_nonneg_left a (hk 5).le).trans (l.trans ex.le)

#print axioms local_exit
end
end GlobalEnvZ.Crossing.Net.SlowCore
