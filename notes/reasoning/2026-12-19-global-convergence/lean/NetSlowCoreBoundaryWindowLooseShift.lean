import NetSlowCoreBoundaryWindowLooseFree
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace Loose
open Excess
variable {q e M : ℝ} {w : Six}

def adjust (k : Nine.Rates) (x : Species) :=
  ratio k*(x 0+x 7)-(1-τ k)*x 2
def row (k : Nine.Rates) (i : Bool) (x : Species) :=
  adjust k x-x 3-(if i then 0 else x 5)

theorem delta (k : Nine.Rates) (u v : Species) (i : Bool) :
    row k i u-row k i v = row k i (u-v) := by
  cases i <;> simp [row,adjust] <;> ring

theorem corrected (d : Data k m E R q S v) (b : Bounds S v smallW M)
    (slow : 2*(k 5*v 4) ≤ 3*q) (hu : u ∈ S) :
    |adjust k (u-v)| ≤ 27/10*M := by
  have hk := d.hk
  have tau : 0 ≤ 1-τ k := by
    rw [sub_nonneg,τ,div_le_iff₀ (add_pos (hk 3) (hk 4))]
    linarith [hk 4]
  have p := scaled (Critical.coeff hk).1.le (Fast.branch d.kin.choose_spec).1
    (b.small hu b.fifth)
  have t := scaled tau (show 1-τ k ≤ 1 by linarith [(Critical.coeff hk).2.1])
    (atp d b slow hu).le
  change |ratio k * ((u 0-v 0)+(u 7-v 7))| ≤ 1/40*(28*M) at p
  unfold adjust
  apply (abs_sub _ _).trans
  simp only [Pi.sub_apply]
  linarith only [p,t]

theorem peak_row (c : Core k m E R S) (hx : x ∈ S) (v : Species) :
    ∃ z ∈ S, ∃ i : Bool, row k i (velocity k m E R z) = 0 ∧
      ∀ u ∈ S, ∀ j, |row k j (u-v)| ≤ |row k i (z-v)| := by
  have ex (i : Bool) : ∃ z ∈ S, row k i (velocity k m E R z) = 0 ∧
      ∀ u ∈ S, |row k i (u-v)| ≤ |row k i (z-v)| := by
    have cont : Continuous (fun u => |row k i (u-v)|) := by
      cases i <;> unfold row adjust <;> simp <;> fun_prop
    obtain ⟨y,hy,mx⟩ := c.compact.exists_isMaxOn ⟨x,hx⟩ cont.continuousOn
    have rc : Continuous (row k i) := by cases i <;> unfold row adjust <;> simp <;> fun_prop
    have dr (f : ℝ → Species) (w : Species) (df : HasDerivAt f w 0) :
        HasDerivAt (fun t => row k i (f t)) (row k i w) 0 := by
      have a (j) := hasDerivAt_pi.mp df j
      have e := ((((a 0).add (a 7)).const_mul (ratio k)).sub
        ((a 2).const_mul (1-τ k))).sub (a 3)
      cases i
      · exact e.sub (a 5)
      simpa [row,adjust] using! e
    obtain ⟨z,hz,e,bd⟩ := at_extreme c hy rc dr v
    rw [delta,delta] at bd
    exact ⟨z,hz,e,fun _ hu => (mx hu).trans bd⟩
  choose z hz eq mx using ex
  obtain ⟨i,_,top⟩ := Finset.exists_max_image Finset.univ
    (fun j => |row k j (z j-v)|) Finset.univ_nonempty
  exact ⟨z i,hz i,i,eq i,fun _ hu j => (mx j _ hu).trans (top _ (Finset.mem_univ _))⟩

end Loose

end Window
end Rim
#print axioms Rim.Window.Loose.peak_row
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
