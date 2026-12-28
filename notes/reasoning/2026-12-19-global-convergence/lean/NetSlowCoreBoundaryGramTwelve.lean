import NetSlowCoreBoundaryGramStrip
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
open LeanTheory.CRN Matrix Growth.Jacobian
variable (P : Robust.Form)

theorem twelve_planes (par : legal (k,m,E,R)) (pos : coercive P) {Y B L U : ℝ}
    (eb : E ≤ B) (lo : L ≤ R-E) (hi : R ≤ U)
    (cap : ceilingY k B ≤ Y)
    (test : ∀ a ∈ tips B, ∀ i ∈ ({0,U-L} : Set ℝ), ∀ j ∈ ({0,Y} : Set ℝ),
      strip a U i j ∈ regionP P k m) : safe (k,m,E,R) := by
  apply core_planes P par pos
  intro x hx high
  have h := region_convex P k m
  have he := par.2.2.1.trans_le eb
  have pd : 0 < U-L := by linarith only [lo,hi,par.2.2.1]
  have bound : x 6 ≤ Y := high.trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left eb (Cut.factor_pos par.1).le)).trans cap)
  have py := (add_pos (Growth.Y_pos par.1) (mul_pos (Cut.factor_pos par.1) he)).trans_le cap
  have nn (i) : 0 ≤ x i := hx.1 i
  have p : x 0 + x 3 ≤ B := by
    have j : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun hx.2 0
    linarith only [j,eb,nn 1,nn 2,nn 5,nn 7]

  have l : x 5+x 7 ≤ E := by
    have j : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun hx.2 0
    linarith only [j,nn 0,nn 1,nn 2,nn 3]
  have nz : 0 ≤ U-(x 4+x 6) := by
    have j : x 4+x 5+x 6+x 7 = R := congrFun hx.2 1
    linarith only [j,hi,nn 5,nn 7]
  have le : U-(x 4+x 6) ≤ U-L := by
    have j : x 4+x 5+x 6+x 7 = R := congrFun hx.2 1
    linarith only [j,lo,l]
  have eq : U-(U-(x 4+x 6))-x 6 = x 4 := by ring
  have t (a) (ha : a ∈ tips B) := strip_fill h a pd py nz le (nn 6) bound (test a ha)
  simp only [strip,eq] at t
  have d (a b : ℝ) : a • donor 1 0 + b • donor 0 1 = donor a b := by
    ext i; fin_cases i <;> simp [donor]
  have dd (a : ℝ) : donor a 0 = a • donor 1 0 := by simpa using (d a 0).symm
  have dy (a : ℝ) : donor 0 a = a • donor 0 1 := by simpa using (d 0 a).symm
  have j := triangle h (substrate (x 4) (x 6)) (donor 1 0) (donor 0 1)
    he (nn 0) (nn 3) p (by simpa [dd 0,dd B,dy B] using t (0,0) (by simp [tips]))
      (by simpa [dd 0,dd B,dy B,add_comm] using t (B,0) (by simp [tips]))
      (by simpa [dd 0,dd B,dy B,add_comm] using t (0,B) (by simp [tips]))
  rw [d,show substrate (x 4) (x 6) + donor (x 0) (x 3) = reactants x by
    ext i; fin_cases i <;> simp [substrate,donor,reactants]] at j
  exact j

end Rim
#print axioms Rim.twelve_planes
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
