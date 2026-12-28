import NetSlowCoreAbundantTrial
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



variable {D₀ : AbundantTrial P → Prop}

def escapes (P : ℝ) (D₀ : AbundantTrial P → Prop) : Prop :=
  ∀ A B : ℝ, ∃ p : AbundantTrial P, D₀ p ∧ A*p.sensor ≤ p.regulator ∧ B < p.rates 8*p.sensor

theorem escaping_path (pw : 1 ≤ P) (esc : escapes P D₀) (n : ℕ) :
    ∃ p : AbundantPath P, ∃ φ ∈ splitFamily,
      D₀ p.toAbundantTrial ∧ (n:ℝ)*p.sensor ≤ p.regulator ∧ (n:ℝ) < p.rates 8*p.sensor ∧
      ∀ t, |p.deviation t 0-φ (splitCoord (p.deviation t))| ≤ 1/((n:ℝ)+1) := by
  obtain ⟨A,_,proj⟩ := abundant_projection pw
  have pn : 0 < (n:ℝ)+1 := by positivity
  obtain ⟨B,_,test⟩ := proj (1/((n:ℝ)+1)) (by positivity)
    ((div_le_one pn).mpr (by simp))
  obtain ⟨p,inside,large,big⟩ := esc (max A n) (max B n)
  obtain ⟨u,rfl⟩ := p.realize
  have a := (mul_le_mul_of_nonneg_right (le_max_left _ _) u.he.le).trans large
  have b := lt_of_le_of_lt (le_max_left _ _) big
  obtain ⟨φ,z,mono,lip,est⟩ := test u.positive u.exchange u.drift u.he u.hr u.hm u.threshold
    a u.failure b u.steady u.totals u.invariant u.admissible u.pos u.bound
  refine ⟨u,φ,⟨z,fun r s l => ⟨mono l,lip r s l⟩⟩,
    inside,(mul_le_mul_of_nonneg_right (le_max_right _ _) u.he.le).trans large,
    lt_of_le_of_lt (le_max_right _ _) big,?_⟩
  intro t
  have d : splitCoord (u.deviation t) = (splitCoord (u.path t)-splitCoord u.ref)/u.scale := by
    unfold splitCoord AbundantPath.deviation
    ring
  rw [d]
  exact (est _ (u.mem t)).1

theorem escaping_limit (pw : 1 ≤ P) (esc : escapes P D₀) :
    ∃ p : ℕ → AbundantPath P,
      (∀ n : ℕ, D₀ (p n).toAbundantTrial ∧ (n:ℝ)*(p n).sensor ≤ (p n).regulator ∧ (n:ℝ) < (p n).rates 8*(p n).sensor) ∧
      ∃ y ∈ pathBox P, ∃ φ ∈ splitFamily, (∀ t, y t 0 = φ (splitCoord (y t))) ∧
      ∃ f : Filter ℕ, f.NeBot ∧ f ≤ atTop ∧
        ∀ t i, Tendsto (fun n => (p n).deviation t i) f (𝓝 (y t i)) := by
  choose p Φ h using escaping_path pw esc
  refine ⟨p,fun n => ⟨(h n).2.1,(h n).2.2.1,(h n).2.2.2.1⟩,?_⟩
  apply split_limit (Φ := Φ) (X := fun n => (p n).deviation)
    (e := fun n : ℕ => 1/((n:ℝ)+1))
  · exact tendsto_one_div_add_atTop_nhds_zero_nat
  exact Eventually.of_forall fun n => ⟨(p n).box,(h n).1,(h n).2.2.2.2⟩

#print axioms escaping_path
#print axioms escaping_limit
end
end GlobalEnvZ.Crossing.Net.SlowCore
