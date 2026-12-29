import NetSlowCoreBoundaryWindowCompare
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

theorem rigid (hk : ∀ j, 0 < k j) (c : Core k m E R S) (hx : x ∈ S)
    (tv : envzCons v = ![E,R]) (ev : velocity k m E R v = 0)
    {w : Six} (pw : ∀ i, 0 < w i) (test : ∀ z ∈ S, Pass k m v z w) :
    x = v := by
  choose z hz s eq sign mag mx using fun i => peak c hx v i
  let b (i) := |coord (z i-v) i| / w i
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  have lim (u) (hu : u ∈ S) (j) : |coord (u-v) j| ≤ b i*w j :=
    (mx j _ hu).trans ((div_le_iff₀ (pw j)).mp (hi j (Finset.mem_univ j)))
  have top : s i * coord (z i-v) i = b i*w i := by
    unfold b
    rw [sign,div_mul_cancel₀ _ (pw i).ne']
  obtain ⟨g,h,a,y,ph,pa,py,sp,neg⟩ := test _ (hz i) i
  have t := compare (m := m) (g := g) hk ph pa py i top
    (fun j => (mag i _).le.trans (lim _ (hz i) j))
  rw [← dynamics (c.totals _ (hz i)) tv sp,ev,sub_zero,eq,mul_zero] at t
  have n : b i ≤ 0 := le_of_not_gt fun p => (mul_neg_of_pos_of_neg p neg).not_ge t
  exact separates (c.totals _ hx) tv fun j =>
    abs_nonpos_iff.mp ((lim x hx j).trans (mul_nonpos_of_nonpos_of_nonneg n (pw j).le))

theorem global (hk : ∀ j, 0 < k j) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m)
    (hy : m = 0 → Growth.Y k < R) (tv : envzCons v = ![E,R]) (ev : velocity k m E R v = 0)
    {w : Six} (pw : ∀ i, 0 < w i)
    (test : ∀ S, Core k m E R S → (m = 0 → ∀ u ∈ S, 0 < Critical.W k u) →
      ∀ u ∈ S, Pass k m v u w) : Cut.ClassGlobal k m E R := by
  apply Cut.class_global hk he hr hm hy
  intro S c stock u hu x hx
  exact (rigid hk c hu tv ev pw (test _ c stock)).trans (rigid hk c hx tv ev pw (test _ c stock)).symm

end Window
end Rim
#print axioms Rim.Window.global
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
