import NetJointRateTest
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace ClosedProfile
open Coupled Coupled.Wide Profile Cube Partition

theorem free (hk : ∀ j, 0 < k j) (he : 0 < E) (hr : 0 < R)
    (hs : Critical.Core k 0 E R S) (hx : x ∈ S) (hw : 0 < Critical.W k x) :
    0 < x 4 := by
  have a := Critical.Core.adp hk he hs x hx hw
  have nn := hs.nonneg x hx
  have tx : x 4+x 5+x 6+x 7 = R := congrFun (hs.totals x hx) 1
  obtain ⟨g,hg,cl,dg⟩ := hs.lift x hx
  have hd (i) (hi : x i = 0) : velocity k 0 E R x i = 0 := by
    have hmin : IsLocalMin (fun t => g t i) 0 := by
      apply Eventually.of_forall
      intro t
      dsimp only
      rw [hg,hi]
      exact hs.nonneg _ (cl t) i
    simpa only [hg] using hmin.hasDerivAt_eq_zero (hasDerivAt_pi.mp (dg 0) i)
  by_contra! h
  have r := le_antisymm h (nn 4)
  have f := hd 4 r
  simp [velocity,envz_field,r] at f
  have c : x 5 = 0 := by
    by_contra ne
    linarith only [f,mul_pos (hk 6) (lt_of_le_of_ne (nn 5) (Ne.symm ne)),mul_nonneg (hk 10).le (nn 7)]
  have z : x 7 = 0 := by
    by_contra ne
    linarith only [f,c,mul_pos (hk 10) (lt_of_le_of_ne (nn 7) (Ne.symm ne)),mul_nonneg (hk 6).le (nn 5)]
  have y : 0 < x 6 := by linarith
  have e := hd 7 z
  simp [velocity,envz_field,z] at e
  exact e.elim (fun q => q.elim (hk 8).ne' a.ne') y.ne'

#print axioms free
end ClosedProfile
end
end GlobalEnvZ.Crossing.Net
