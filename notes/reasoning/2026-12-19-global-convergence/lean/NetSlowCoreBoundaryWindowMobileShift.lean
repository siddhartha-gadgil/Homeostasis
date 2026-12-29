import NetSlowCoreBoundaryWindowMobileFree
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace Mobile
open Excess Loose
variable {q M : ℝ} {w : Six}

def tilt (k : Nine.Rates) := ratio k*k 0/(k 10+ratio k*k 0)

theorem tilt_bounds (d : Data k m E R q S v) : 0 < tilt k ∧ tilt k ≤ 1/800 := by
  have p := mul_pos (Critical.coeff d.hk).1 (d.hk 0)
  have t := add_pos (d.hk 10) p
  refine ⟨div_pos p t,(div_le_iff₀ t).mpr ?_⟩
  have a := d.kin
  have h : ratio k*k 0 ≤ k 4/40 := by
    rw [ratio,div_mul_eq_mul_div,div_le_iff₀ (mul_pos (d.hk 1) (add_pos (d.hk 3) (d.hk 4)))]
    linarith only [mul_le_mul_of_nonneg_right a.select (mul_pos (d.hk 4) (d.hk 0)).le,
      mul_le_mul_of_nonneg_right a.release (mul_pos (d.hk 4) (add_pos (d.hk 3) (d.hk 4))).le]
  linarith only [h,a.phos,a.hydro,p]

def adjust (k : Nine.Rates) (x : Species) :=
  (1-tilt k)*(ratio k*(x 0+x 7)-(1-τ k)*x 2)-tilt k*(x 4-x 3)
def row (k : Nine.Rates) (i : Bool) (x : Species) :=
  adjust k x-x 3-(if i then 0 else x 5)

theorem delta (k : Nine.Rates) (u v : Species) (i : Bool) :
    row k i u-row k i v = row k i (u-v) := by
  cases i <;> simp [row,adjust] <;> ring

def share (k : Nine.Rates) := (1-tilt k)*(1-τ k)

theorem share_bounds (d : Data k m E R q S v) : share k ∈ Icc (0:ℝ) 1 := by
  have hk := d.hk
  have tau : 0 ≤ 1-τ k := by
    rw [sub_nonneg,τ,div_le_iff₀ (add_pos (hk 3) (hk 4))]
    linarith [hk 4]
  obtain ⟨a,h⟩ := tilt_bounds d
  have p : 0 ≤ 1-tilt k := by linarith
  exact ⟨mul_nonneg p tau,by unfold share; linarith only [mul_nonneg a.le tau,(Critical.coeff hk).2.1]⟩

theorem corrected (d : Data k m E R q S v) (b : Bounds S v (smallW ((q+m)/k 10)) M)
    (slow : 20*(k 5*v 4) ≤ 39*(q+k 6*(q/k 7))) (hu : u ∈ S) :
    |adjust k (u-v)| ≤ (21/20+113/20*share k)*M ∧
      ((60*k 0 ≤ k 1 ∧ 60*q ≤ k 1) → |adjust k (u-v)| ≤ 59/20*M) := by
  have p := scaled (Critical.coeff d.hk).1.le (Fast.ratio_le d.kin)
    (b.small hu b.fifth)
  change |ratio k * ((u 0-v 0)+(u 7-v 7))| ≤ 1/40*(35*M) at p
  obtain ⟨a,h⟩ := tilt_bounds d
  have f := scaled (show 0 ≤ 1-tilt k by linarith) (show 1-tilt k ≤ 1 by linarith) p
  have j := scaled a.le h (b.small hu b.third.le)
  change |tilt k*((u 4-v 4)-(u 3-v 3))| ≤ 1/800*(110*M) at j
  have t := scaled (share_bounds d).1 le_rfl (atp d b slow hu).1.le
  constructor
  · simp only [adjust,share,Pi.sub_apply] at t ⊢
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp f,abs_le.mp j,abs_le.mp t,b.pos]
  intro h
  have r := scaled (share_bounds d).1 (share_bounds d).2 ((atp d b slow hu).2 h).le
  simp only [adjust,share,Pi.sub_apply] at r ⊢
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp f,abs_le.mp j,abs_le.mp r,b.pos]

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
      have p := (((a 0).add (a 7)).const_mul (ratio k)).sub
        ((a 2).const_mul (1-τ k))
      have e := (((p.const_mul (1-tilt k)).sub (((a 4).sub (a 3)).const_mul (tilt k)))).sub (a 3)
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

end Mobile

end Window
end Rim
#print axioms Rim.Window.Mobile.peak_row
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
