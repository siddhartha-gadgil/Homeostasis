import NetPartitionGlobal
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace Partition
open Coupled Coupled.Wide Profile Cube

def center (q : ℝ) : Species := ![1,2,5,10,800*(1-q)-3,3,800*q-1,1]

def target (E R s q : ℝ) : Species :=
  ![s,2*s,5*s,E-12*s,R*(1-q)-3*s,3*s,R*q-s,s]

theorem center_near : ∀ᶠ q in 𝓝 (1/4 : ℝ),
    (∀ j, 0 < center q j) ∧ tests (center q) 0 ∧ boxes (center q) := by
  have e : center (1/4) = sample := by
    ext j
    fin_cases j <;> norm_num [center,sample]
  have c : Continuous center := by
    apply continuous_pi
    intro j
    fin_cases j <;> simp [center] <;> fun_prop
  have h : Tendsto center (𝓝 (1/4)) (𝓝 sample) := e ▸ c.continuousAt (x := 1/4)
  exact h.eventually (near_pos.and (nearby.and around))

theorem identify (E R q : ℝ) (hs : 0 < s) :
    s • stretch (center q) (R/(800*s)) (E/s-12) = target E R s q := by
  ext j
  fin_cases j <;> simp [stretch,center,target] <;> field_simp

def Supports (q : ℝ) :=
  ∀ E R m s : ℝ, 0 < E → 0 < R → 0 < m → 0 < s → s ≤ RatioCube.unit E R →
    let p := target E R s q
    (∀ j, 0 < p j) ∧ envzCons p = ![E,R] ∧ V p/R = q ∧ p 5+p 7 = 4*s ∧
    (∀ k, (∀ i, 0 < k i) → Growth.PositiveSteady k m E R p → Robust.good (k,m,E,R)) ∧
    ∀ A D I N O : ℝ, 0 < A → 0 < D → 0 < I → 0 < N → 0 < O →
      let k := build p m A D I N O
      (∀ j, 0 < k j) ∧ Growth.PositiveSteady k m E R p ∧ Robust.good (k,m,E,R)

theorem outputs : ∃ δ : ℝ, 0 < δ ∧ ∀ q : ℝ, |q-1/4| < δ → Supports q := by
  obtain ⟨δ,pd,h⟩ := Metric.eventually_nhds_iff.mp center_near
  refine ⟨δ,pd,?_⟩
  intro q hq E R m s he hr hm hs hu
  obtain ⟨pos,ok,box⟩ := h (show dist q (1/4) < δ by rwa [Real.dist_eq])
  obtain ⟨a,c⟩ := le_min_iff.mp hu
  have hl : 1 ≤ R/(800*s) := (one_le_div (by positivity : 0 < 800*s)).mpr (by linarith)
  have hb : center q 3 ≤ E/s-12 := by
    simp [center]
    rw [le_sub_iff_add_le,le_div_iff₀ hs]
    linarith
  have pp : ∀ i, 0 < target E R s q i := by
    rw [← identify E R q hs]
    intro i
    exact mul_pos hs (stretch_pos pos hl hb i)
  have tx : envzCons (target E R s q) = ![E,R] := by
    ext j; fin_cases j <;> simp [envzCons,target] <;> ring
  have good (k : Nine.Rates) (hk : ∀ i, 0 < k i)
      (hp : Growth.PositiveSteady k m E R (target E R s q)) : Robust.good (k,m,E,R) := by
    apply stable pos ok box hl hb hk hm he hr hs
    rwa [identify E R q hs]
  refine ⟨pp,tx,?_,?_,good,?_⟩
  · simp [V,target]; field_simp
  · simp [target]; ring
  intro A D I N O ha hd hi hn ho
  obtain ⟨hk,hp⟩ := Profile.realize pp tx hm ha hd hi hn ho
  exact ⟨hk,hp,good _ hk hp⟩

#print axioms outputs
end Partition
end
end GlobalEnvZ.Crossing.Net
