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

theorem moderate (band : Band k n) (row : System k n x p z v)
    (lu : 0 ≤ k 8*p 0) (uu : n*(k 8*p 0) ≤ 8) (ns : 0 ≤ k 8*x 6)
    (pd : 0 ≤ k 5*p 3) (ud : k 5*p 3 ≤ 3/5)
    (lg : 0 ≤ 1/n*(k 5*x 4)) (ug : 1/n*(k 5*x 4) ≤ 3) :
    work (pick 5) ((1/n)^2) 8 (2*(1/n)) (3/2*(1/n)) (1/25) (3*(1/n)) z v ≤ 0 := by
  obtain ⟨d,g⟩ := residual band row
  have f := remainder band row lu uu ns 8 (by norm_num)
  have h := capture band row pd
  have q := panel lg ug (X z) (Y z) (U z) (z 5)
  have l := (mixed (s := 1-3*(k 5*p 3)) (by linarith) (by linarith)
    (1/n*V z) (z 5) (U z)).1
  unfold medium at q
  unfold top at f
  unfold work
  change _+3*(1/n)*(z 5*v 5)+_+_+_+_+_ ≤ 0
  linarith only [q,l,d,g,f,h]

theorem normal (band : Band k n) (row : System k n x p z v)
    (lu : 0 ≤ k 8*p 0) (uu : n*(k 8*p 0) ≤ 8) (ns : 0 ≤ k 8*x 6)
    (pd : 0 ≤ k 5*p 3) (ud : k 5*p 3 ≤ 3/5) (lg : 15/8 ≤ 1/n*(k 5*x 4)) :
    work (total+pick 5) ((1/n)^2) 11 (3*(1/n)) (3*(1/n)) (1/25) (3*(1/n)) z v ≤ 0 := by
  obtain ⟨d,g⟩ := residual band row
  have f := remainder band row lu uu ns 11 (by norm_num)
  have h := drive band row pd ud lg
  have q := steep (X z) (Y z) (U z) (U z+z 5)
  have l := (mixed (s := 1-3*(k 5*p 3)) (by linarith) (by linarith)
    (1/n*V z) (U z+z 5) (U z)).2
  unfold rapid at q
  unfold top at f
  unfold work
  change _+3*(1/n)*((U z+z 5)*(U v+v 5))+_+_+_+_+_ ≤ 0
  linarith only [q,l,d,g,f,h]

#print axioms moderate
end Wide
#print axioms Wide.normal
end
end GlobalEnvZ.Crossing.Net
