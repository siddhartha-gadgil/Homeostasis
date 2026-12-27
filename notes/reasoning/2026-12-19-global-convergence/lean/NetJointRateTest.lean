import NetJointRateGlobal
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace JointRate
open Coupled Coupled.Wide Profile Cube Dose

def loading (k : Nine.Rates) (m : ℝ) := (3*k 7-k 10)/(200*m)

def test (c : ℝ) (k : Nine.Rates) (m E R : ℝ) :=
  let L := loading k m
  let s := R/(800*L)
  let B := E/s-12
  let b := build (ref s L B) m (k 0) (k 3) (k 6) (k 9) (k 10)
  1 ≤ L ∧ 10 ≤ B ∧ ∀ i ∈ ({1,2,4,5,8} : Set (Fin 11)), Within c (b i) (k i)

theorem predict {c : ℝ} (hc : 1 ≤ c) (safe : Safe c)
    (hk : ∀ j, 0 < k j) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : test c k m E R) : Robust.good (k,m,E,R) := by
  let L := loading k m
  let s := R/(800*L)
  let B := E/s-12
  let b := build (ref s L B) m (k 0) (k 3) (k 6) (k 9) (k 10)
  obtain ⟨hl,hb,t⟩ := h
  change 1 ≤ L at hl
  change 10 ≤ B at hb
  change ∀ i ∈ ({1,2,4,5,8} : Set (Fin 11)), Within c (b i) (k i) at t
  have pl : 0 < L := by linarith
  have hs : 0 < s := by unfold s; positivity
  have eq : s*(B+12) = E := by unfold B; field_simp; ring
  have er : s*(800*L) = R := by unfold s; field_simp
  have q : 200*m*L = 3*k 7-k 10 := by unfold L loading; field_simp
  have j : b 7 = k 7 := by
    simp [b,build,ref]
    field_simp
    linarith only [q,congrArg (fun z => z*s) q]
  obtain ⟨_,hp⟩ := Dose.realize hs hl hb hm (hk 0) (hk 3) (hk 6) (hk 9) (hk 10)
  rw [eq,er] at hp
  have close : ∀ i, Within c (b i) (k i) := by
    intro i
    fin_cases i
    · exact (Within.refl (hk 0)).mono hc
    · exact t 1 (by simp)
    · exact t 2 (by simp)
    · exact (Within.refl (hk 3)).mono hc
    · exact t 4 (by simp)
    · exact t 5 (by simp)
    · exact (Within.refl (hk 6)).mono hc
    · change Within c (b 7) (k 7)
      rw [j]
      exact (Within.refl (hk 7)).mono hc
    · exact t 8 (by simp)
    · exact (Within.refl (hk 9)).mono hc
    · exact (Within.refl (hk 10)).mono hc
  exact safe s L B hs hl hb b m E R hp k m E R close
    ((Within.refl hm).mono hc) ((Within.refl he).mono hc) ((Within.refl hr).mono hc)

theorem kinetic : ∃ c : ℝ, 1 < c ∧
    ∀ (k : Nine.Rates) (m E R : ℝ), (∀ j, 0 < k j) → 0 < m → 0 < E → 0 < R →
    test c k m E R → Robust.good (k,m,E,R) := by
  obtain ⟨c,hc,safe⟩ := JointRate.uniform
  exact ⟨c,hc,fun _ _ _ _ => predict hc.le safe⟩

#print axioms kinetic
end JointRate
end
end GlobalEnvZ.Crossing.Net
