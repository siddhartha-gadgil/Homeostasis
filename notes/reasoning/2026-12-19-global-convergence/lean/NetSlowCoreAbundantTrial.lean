import NetSlowCoreAbundantLimit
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



structure AbundantTrial (P : ℝ) where
  rates : Nine.Rates
  growth : ℝ
  sensor : ℝ
  regulator : ℝ
  positive : ∀ i, 0 < rates i
  exchange : ExchangeWindow rates P
  drift : driftWindow rates growth P
  he : 0 < sensor
  hr : 0 < regulator
  hm : 0 ≤ growth
  threshold : growth = 0 → Growth.Y rates < regulator
  failure : ¬ Cut.ClassGlobal rates growth sensor regulator

structure AbundantPath (P : ℝ) extends AbundantTrial P where
  ref : Species
  steady : Growth.PositiveSteady rates growth sensor regulator ref
  totals : envzCons ref = ![sensor,regulator]
  core : Set Species
  invariant : Core rates growth sensor regulator core
  admissible : growth = 0 → ∀ z ∈ core, 0 < Critical.W rates z
  included : ref ∈ core
  scale : ℝ
  pos : 0 < scale
  bound : ∀ z ∈ core, ∀ i, |z i-ref i| ≤ scale
  path : ℝ → Species
  mem : ∀ t, path t ∈ core
  deriv : ∀ t, HasDerivAt path (velocity rates growth sensor regulator (path t)) t
  box : (fun t i => (path t i-ref i)/scale) ∈ pathBox P

def AbundantPath.deviation (p : AbundantPath P) (t : ℝ) (i : Fin 8) :=
  (p.path t i-p.ref i)/p.scale

theorem AbundantTrial.realize (p : AbundantTrial P) :
    ∃ u : AbundantPath P, u.toAbundantTrial = p := by
  obtain ⟨v,hp,tp⟩ := positive_reference p.positive p.he p.hr p.hm p.threshold
  have existsCore : ∃ S, Core p.rates p.growth p.sensor p.regulator S ∧
      (p.growth = 0 → ∀ z ∈ S, 0 < Critical.W p.rates z) ∧ ∃ u ∈ S, u ≠ v := by
    by_contra! bad
    apply p.failure
    apply Cut.class_global p.positive p.he p.hr p.hm p.threshold
    intro S hs hw u hu z hz
    exact (bad S hs hw u hu).trans (bad S hs hw z hz).symm
  obtain ⟨S,hs,hw,u,hu,ne⟩ := existsCore
  have h := core_with hs hp tp
  obtain ⟨M,pm,bd,x,mem,dx,hit,box⟩ := drift_witness p.positive p.hm p.drift h hp
    ⟨u,mem_insert_of_mem v hu,ne⟩
  exact ⟨⟨p,v,hp,tp,insert v S,h,stock_insert p.positive hp hw,mem_insert v S,M,pm,bd,
    x,mem,dx,hit,box⟩,rfl⟩

#print axioms AbundantTrial.realize
end
end GlobalEnvZ.Crossing.Net.SlowCore
