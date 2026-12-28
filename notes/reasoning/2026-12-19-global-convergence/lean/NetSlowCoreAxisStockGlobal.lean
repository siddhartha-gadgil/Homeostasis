import NetSlowCoreAxisStockCore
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



theorem stock_insert (hk : ∀ i, 0 < k i) (hp : Growth.PositiveSteady k m E R v)
    (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z) :
    m = 0 → ∀ z ∈ insert v S, 0 < Critical.W k z := by
  have nv (i) := (hp.1 i).le
  intro e z hz
  rcases hz with rfl|hz
  · obtain ⟨_,ht,_,_⟩ := Critical.coeff hk
    apply lt_of_lt_of_le _ (Critical.lower hk _ nv).2
    linarith only [hp.1 0,nv 1,nv 4,nv 5,nv 7,mul_nonneg ht.le (nv 2)]
  exact hw e z hz

#print axioms stock_insert

theorem mobile_obstruction (pw : 1 ≤ W) :
    ∃ ε > 0, ∀ {k : Nine.Rates} {m E R : ℝ} {v : Species},
      (∀ i, 0 < k i) → ExchangeWindow k W → k 10 ≤ W →
      0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) →
      ¬ Cut.ClassGlobal k m E R → Growth.PositiveSteady k m E R v → envzCons v = ![E,R] →
      ∀ S, Core k m E R S → (m = 0 → ∀ z ∈ S, 0 < Critical.W k z) →
      (∃ u ∈ S, u ≠ v) → ∃ z ∈ insert v S, ε*(k 9+k 10) < k 8*mobile z := by
  obtain ⟨ε,pε,collapse⟩ := stock_core pw
  refine ⟨ε,pε,?_⟩
  intro k m E R v hk w o he hr hm hy bad hp tp S hs hw h
  obtain ⟨u,hu,ne⟩ := h
  have hw' := stock_insert hk hp hw
  have c : Continuous mobile := by unfold mobile; fun_prop
  obtain ⟨z,hz,mx⟩ := (hs.compact.insert v).exists_isMaxOn ⟨v,mem_insert _ _⟩ c.continuousOn
  refine ⟨z,hz,lt_of_not_ge fun dose => ?_⟩
  have one := collapse hk w o he hr hm hy bad hp tp (core_with hs hp tp) hw'
    (mem_insert v S) (fun _ h => mx h) dose
  exact ne (one (mem_insert_of_mem v hu) (mem_insert v S))

theorem mobile_global (pw : 1 ≤ W) :
    ∃ ε > 0, ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k W → k 10 ≤ W →
      0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) →
      (∀ S, Core k m E R S → (m = 0 → ∀ z ∈ S, 0 < Critical.W k z) →
        ¬ S.Subsingleton → ∀ z ∈ S, k 8*mobile z ≤ ε*(k 9+k 10)) →
      Cut.ClassGlobal k m E R := by
  obtain ⟨ε,pε,collapse⟩ := stock_core pw
  refine ⟨ε,pε,?_⟩
  intro k m E R hk w o he hr hm hy bound
  by_contra bad
  obtain ⟨v,hp,tp⟩ := positive_reference hk he hr hm hy
  apply bad
  apply Cut.class_global hk he hr hm hy
  intro S hs hw
  by_contra many
  have hw' := stock_insert hk hp hw
  have hs' := core_with hs hp tp
  have ne : ¬ (insert v S).Subsingleton := by
    intro h
    apply many
    intro i hi j hj
    exact h (mem_insert_of_mem v hi) (mem_insert_of_mem v hj)
  have c : Continuous mobile := by unfold mobile; fun_prop
  obtain ⟨z,hz,mx⟩ := hs'.compact.exists_isMaxOn ⟨v,mem_insert _ _⟩ c.continuousOn
  exact ne (collapse hk w o he hr hm hy bad hp tp hs' hw' (mem_insert v S)
    (fun _ h => mx h) (bound _ hs' hw' ne z hz))

#print axioms mobile_obstruction
#print axioms mobile_global
end
end GlobalEnvZ.Crossing.Net.SlowCore
