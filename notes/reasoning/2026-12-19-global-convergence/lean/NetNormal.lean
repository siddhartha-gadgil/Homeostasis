import NetPanel
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Wide
open MeasureTheory
variable {n : ℝ}
variable {z v : Species}

def work (L : Lin) (p a d g w c : ℝ) (z v : Species) :=
  p*(V z*V v)+c*(L z*L v)+w*(z 0*v 0)+p/8*(V z*V z)+
    a*(X z*X v)+d*(Y z*Y v)+g*(U z*U v)


theorem normal (band : Region k n) (row : System k n x p z v)
    (lu : 0 ≤ k 8*p 0) (uu : n*(k 8*p 0) ≤ 8) (ns : 0 ≤ k 8*x 6)
    (pd : 0 ≤ k 5*p 3) (ud : n*(k 5*p 3) ≤ 3/5*exitRate k)
    (hr : 0 < R) (hx : x ∈ pool E R) (rx : 5/8*R ≤ x 4) :
    work (pick 5) ((1/n)^2) 8 (2*(1/k 2)) (3/2*(1/k 4)) (1/25) (3*unitCost k R) z v ≤ 0 := by
  obtain ⟨d,g⟩ := residual band row
  obtain ⟨pc,nu,hi,lo,la,ua⟩ := drive band hr hx rx pd ud
  have pn : 0 < n := by linarith [band.big]
  have f := remainder band row lu uu ns 8 (by norm_num)
  have h := capture band row pd pc.le
  have q := panel (fraction band).1 (fraction band).2 nu hi lo (X z) (Y z) (U z) (z 5)
  have l := (mixed (s := 1-3*(unitCost k R*(k 5*p 3)*n)) (by linarith) (by linarith)
    (1/n*V z) (z 5) (U z)).1
  have e : n*(1/n) = 1 := by field_simp
  unfold block at q
  unfold top at f
  unfold work
  change _+3*unitCost k R*(z 5*v 5)+_+_+_+_+_ ≤ 0
  linarith only [q,l,d,g,f,h,congrArg (fun t => t*(unitCost k R*(k 5*p 3)*V z*z 5)) e]

end Wide
#print axioms Wide.normal
end
end GlobalEnvZ.Crossing.Net
