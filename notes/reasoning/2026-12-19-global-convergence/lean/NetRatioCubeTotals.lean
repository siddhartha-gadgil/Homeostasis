import NetRatioCubeGlobal
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace RatioCube
open Coupled Coupled.Wide Profile Cube

/-- The smaller of the sensor and regulator scales fixes the shared complex levels. -/
def unit (E R : ℝ) := min (E/22) (R/800)

def target (E R : ℝ) : Species :=
  let u := unit E R
  ![u,2*u,5*u,E-12*u,3*R/4-3*u,3*u,R/4-u,u]

theorem levels (he : 0 < E) (hr : 0 < R) :
    (∀ j, 0 < target E R j) ∧ envzCons (target E R) = ![E,R] ∧ V (target E R)/R = 1/4 := by
  have a : 0 < unit E R := lt_min (by positivity) (by positivity)
  have b : unit E R ≤ E/22 := min_le_left _ _
  have c : unit E R ≤ R/800 := min_le_right _ _
  refine ⟨?_,?_,?_⟩
  · intro j; fin_cases j <;> simp [target] <;> linarith
  · ext j; fin_cases j <;> simp [envzCons,target] <;> ring
  · simp [V,target]; field_simp

theorem stable (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R (target E R)) :
    Robust.good (k,m,E,R) := by
  have a : 0 < unit E R := lt_min (by positivity) (by positivity)
  have b : unit E R ≤ E/22 := min_le_left _ _
  have c : unit E R ≤ R/800 := min_le_right _ _
  rcases le_total (E/22) (R/800) with eq|eq
  · have e : unit E R = E/22 := min_eq_left eq
    let L := R/(800*unit E R)
    have h : 1 ≤ L := (one_le_div (by positivity : 0 < 800*unit E R)).mpr (by linarith)
    apply high_regulator h hk hm he hr a
    have t : unit E R • base L = target E R := by
      have q : L*unit E R = R/800 := by unfold L; field_simp
      ext j; fin_cases j <;> simp [target,base] <;> linarith only [q,e]
    rwa [t]
  have e : unit E R = R/800 := min_eq_right eq
  let B := E/unit E R-12
  have h : 10 ≤ B := by
    unfold B
    rw [le_sub_iff_add_le,le_div_iff₀ a]
    linarith
  apply Cube.Excess.explicit_ray h hk hm he hr a
  have t : unit E R • (![1,2,5,B,597,3,199,1] : Species) = target E R := by
    have q : B*unit E R = E-12*unit E R := by unfold B; field_simp
    ext j; fin_cases j <;> simp [target] <;> linarith only [q,e]
  rwa [t]

theorem any_totals {A D I N O : ℝ} (he : 0 < E) (hr : 0 < R) (hm : 0 < m)
    (ha : 0 < A) (hd : 0 < D) (hi : 0 < I) (hn : 0 < N) (ho : 0 < O) :
    let p := target E R
    let k := build p m A D I N O
    (∀ j, 0 < k j) ∧ Growth.PositiveSteady k m E R p ∧
      V p/R = 1/4 ∧ Robust.good (k,m,E,R) := by
  obtain ⟨pp,tx,h⟩ := levels he hr
  obtain ⟨hk,hp⟩ := Profile.realize pp tx hm ha hd hi hn ho
  exact ⟨hk,hp,h,stable hk hm he hr hp⟩

#print axioms stable
#print axioms any_totals
end RatioCube
end
end GlobalEnvZ.Crossing.Net
