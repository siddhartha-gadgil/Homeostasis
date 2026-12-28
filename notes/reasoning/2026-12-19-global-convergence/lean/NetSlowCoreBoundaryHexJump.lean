import NetSlowCoreBoundaryHexWeights
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
open Envelope
namespace Hex

def update (r : Fin 8) (u : Pair) := impulse r (Binding.C-Binding.U) u

def patch (x : Minor) (w : Column) : Minor :=
  ![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,w 0,w 1,w 2,w 3,w 4]

theorem path (u : Pair) (r : Fin 8) (t : ℝ) :
    minors (u + t • update r u) = minors u + t • (minors (u + update r u)-minors u) := by
  let e : Six := ![0,0,0,0,0,-1]
  have jump (v : Species) : coord (v r • (Binding.C-Binding.U)) = v r • e := by
    rw [coord_scale]
    congr 1
    ext j; fin_cases j <;> simp [e,Binding.C,Binding.U,coord]
  have j (s : ℝ) : minors (u + s • update r u) =
      wedge (coord u.1+s • u.1 r • e) (coord u.2+s • u.2 r • e) := by
    simp only [minors,update,impulse,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      coord_line,jump]
  have a := j 1
  rw [one_smul,one_smul,one_smul] at a
  rw [j,a]
  ext i
  fin_cases i <;> simp [minors,wedge,e,smul_eq_mul] <;> ring

theorem post_p (u : Pair) : minors (u+update 3 u) = patch (minors u) 0 := by
  ext j
  fin_cases j <;> simp [patch,minors,update,impulse,coord,wedge,Binding.C,Binding.U,smul_eq_mul]
    <;> ring

set_option maxHeartbeats 2200000 in
theorem post_r (u : Pair) :
    minors (u+update 4 u) = patch (minors u) (diffCol (minors u)) := by
  ext j
  fin_cases j <;> simp [patch,diffCol,minors,update,impulse,coord,wedge,Binding.C,Binding.U,smul_eq_mul]
    <;> ring

end Hex
end Rim
#print axioms Rim.Hex.path
#print axioms Rim.Hex.post_p
#print axioms Rim.Hex.post_r
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
