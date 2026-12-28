import NetSlowCoreAbundantEnvelope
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



theorem abundant_projection (pw : 1 ≤ P) :
    ∃ A ≥ (1:ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ B > 0,
    ∀ {k : Nine.Rates} {m E R M : ℝ} {v : Species} {S : Set Species},
      (∀ i, 0 < k i) → ExchangeWindow k P → driftWindow k m P →
      0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) → A*E ≤ R →
      ¬ Cut.ClassGlobal k m E R → B < k 8*E →
      Growth.PositiveSteady k m E R v → envzCons v = ![E,R] →
      Core k m E R S → (m = 0 → ∀ z ∈ S, 0 < Critical.W k z) →
      0 < M → (∀ u ∈ S, ∀ i, |u i-v i| ≤ M) →
      ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ Monotone φ ∧
        (∀ r s, r ≤ s → φ s-φ r ≤ s-r) ∧
        ∀ u ∈ S, let d := (splitCoord u-splitCoord v)/M
                 |(u 0-v 0)/M-φ d| ≤ ε ∧ |(u 6-v 6)/M-(φ d-d)| ≤ ε := by
  obtain ⟨L,pL,reduce⟩ := abundant_reduction pw
  obtain ⟨A,pa,run⟩ := reduce (1/2) (by norm_num)
  refine ⟨A,pa,?_⟩
  intro ε pe se
  have pp := zero_lt_one.trans_le pw
  let q := 40*P/ε^2
  refine ⟨inventoryLimit P L*((1+P*q)*q),by unfold inventoryLimit q; positivity,?_⟩
  intro k m E R M v S hk w d he hr hm hy big bad binding hp tp hs hw pm bd
  have o := d.2.2.2.2.2.2.2
  obtain ⟨_,_,lag,_,bound⟩ := run hk w o he hr hm hy big bad
  have hs' := core_with hs hp tp
  have hv := mem_insert v S
  have res : R/2 ≤ v 4 := by
    linarith only [(bound _ hs' (stock_insert hk hp hw) v hv).1]
  have high : 40*P < ε^2*(k 8*(v 0+v 6)) :=
    (div_lt_iff₀' (sq_pos_of_pos pe)).mp (split_scale hk hm hr w d hp tp res lag binding)
  have bd' : ∀ u ∈ insert v S, ∀ i, |u i-v i| ≤ M := by
    rintro u (rfl|h) i
    · simpa using pm.le
    exact bd u h i
  obtain ⟨f,zero,mono,lip,b⟩ := split_envelope hs'.compact hv
    (fun _ hu _ hz => drift_graph hk hm d hs' hp bd' hu hz pe se high)
  refine ⟨fun r => f (r*M)/M,by simp [zero],?_,?_,?_⟩
  · intro r s le
    exact div_le_div_of_nonneg_right (mono (mul_le_mul_of_nonneg_right le pm.le)) pm.le
  · intro r s le
    dsimp only
    rw [← sub_div,div_le_iff₀ pm,sub_mul]
    exact lip _ _ (mul_le_mul_of_nonneg_right le pm.le)
  intro u hu
  dsimp only
  rw [div_mul_cancel₀ _ pm.ne']
  have h : |(u 0-v 0)/M-f (splitCoord u-splitCoord v)/M| ≤ ε := by
    rw [← sub_div,abs_div,abs_of_pos pm,div_le_iff₀ pm]
    exact b u (mem_insert_of_mem v hu)
  refine ⟨h,?_⟩
  convert h using 2
  unfold splitCoord
  ring

#print axioms abundant_projection
end
end GlobalEnvZ.Crossing.Net.SlowCore
