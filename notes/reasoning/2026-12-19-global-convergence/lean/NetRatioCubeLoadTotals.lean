import NetRatioCubeLoadGlobal
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace RatioCube.Load
open Coupled Coupled.Wide Profile Cube

def profile (E R s : ℝ) : Species :=
  ![s,2*s,5*s,E-12*s,3*R/4-3*s,3*s,R/4-s,s]

theorem levels (hr : 0 < R) (hs : 0 < s) (hu : s ≤ unit E R) :
    (∀ j, 0 < profile E R s j) ∧ envzCons (profile E R s) = ![E,R] ∧
    V (profile E R s)/R = 1/4 ∧ profile E R s 5+profile E R s 7 = 4*s := by
  obtain ⟨a,c⟩ := le_min_iff.mp hu
  refine ⟨?_,?_,?_,?_⟩
  · intro j; fin_cases j <;> simp [profile] <;> linarith
  · ext j; fin_cases j <;> simp [envzCons,profile] <;> ring
  · simp [V,profile]; field_simp
  · simp [profile]; ring

theorem all_scales (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hs : 0 < s) (hu : s ≤ unit E R)
    (hp : Growth.PositiveSteady k m E R (profile E R s)) :
    Robust.good (k,m,E,R) := by
  obtain ⟨a,c⟩ := le_min_iff.mp hu
  let L := R/(800*s)
  let b := E/s-12
  have hl : 1 ≤ L := (one_le_div (by positivity : 0 < 800*s)).mpr (by linarith)
  have hb : 10 ≤ b := by
    unfold b
    rw [le_sub_iff_add_le,le_div_iff₀ hs]
    linarith
  apply stable hl hb hk hm he hr hs
  have eq : s • lifted L b = profile E R s := by
    have q : L*s = R/800 := by unfold L; field_simp
    have w : b*s = E-12*s := by unfold b; field_simp
    ext j; fin_cases j <;> simp [lifted,Excess.raise,base,profile] <;> linarith only [q,w]
  rwa [eq]

theorem realize {A D I N O : ℝ} (he : 0 < E) (hr : 0 < R) (hm : 0 < m)
    (hs : 0 < s) (hu : s ≤ unit E R)
    (ha : 0 < A) (hd : 0 < D) (hi : 0 < I) (hn : 0 < N) (ho : 0 < O) :
    let p := profile E R s
    let k := build p m A D I N O
    (∀ j, 0 < k j) ∧ Growth.PositiveSteady k m E R p ∧
      V p/R = 1/4 ∧ p 5+p 7 = 4*s ∧ Robust.good (k,m,E,R) := by
  obtain ⟨pp,tx,h,q⟩ := levels hr hs hu
  obtain ⟨hk,hp⟩ := Profile.realize pp tx hm ha hd hi hn ho
  exact ⟨hk,hp,h,q,all_scales hk hm he hr hs hu hp⟩

#print axioms all_scales
#print axioms realize
end RatioCube.Load
end
end GlobalEnvZ.Crossing.Net
