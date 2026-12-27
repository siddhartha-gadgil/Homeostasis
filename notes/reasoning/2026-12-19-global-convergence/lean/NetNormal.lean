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


theorem profile (band : Region k n) (hr : 0 < R) :
    ∃ β γ e : ℝ, 0 ≤ β ∧ 0 ≤ γ+β*(k 3/k 2) ∧ e*(n/k 4) ≤ β ∧ Profile (delay k n) (unitCost k R*exitRate k) β γ e (γ*(n/k 4)) := by
  have pc := band.pos 2
  have pd := band.pos 3
  obtain ⟨lf,uf⟩ := (fraction band).2.2.2
  rcases le_total (n/k 4) 1 with h|h
  · exact ⟨2,4/3,2,by norm_num,by positivity,by linarith,
      Or.inl ⟨rfl,rfl,rfl,by linarith,by linarith⟩⟩
  let e := 1/(n/k 4)
  have pf : 0 < n/k 4 := by linarith
  have el : 1/10 ≤ e := (le_div_iff₀ pf).mpr (by linarith)
  have eu : e ≤ 1 := (div_le_iff₀ pf).mpr (by linarith)
  have eq : e*(n/k 4) = 1 := one_div_mul_cancel pf.ne'
  have pe : 0 < exitRate k := by unfold exitRate; have := band.pos 6; have := band.pos 7; positivity
  have pb := band.pos 5
  let i := unitCost k R*exitRate k
  have ui : i ≤ 1 := by
    unfold i unitCost
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_pos pb hr]
  let t := 2-3/2*i-3/2*delay k n
  have q : delay k n*e = k 3/k 2 := by
    unfold delay
    rw [mul_assoc,mul_comm (n/k 4),eq,mul_one]
  refine ⟨3/2,t*e,3/2*e,by norm_num,?_,by rw [mul_assoc,eq,mul_one],?_⟩
  · unfold t
    linarith only [q,el,mul_le_mul_of_nonneg_right ui (show 0 ≤ e by linarith)]
  rw [mul_assoc t,eq,mul_one]
  exact Or.inr ⟨e,⟨el,eu⟩,rfl,rfl,rfl,rfl⟩

theorem normal (band : Region k n) (row : System k n x p z v)
    (lu : 0 ≤ k 8*p 0) (uu : n*(k 8*p 0) ≤ 8) (ns : 0 ≤ k 8*x 6)
    (pd : 0 ≤ k 5*p 3) (ud : n*(k 5*p 3) ≤ 3/5*exitRate k)
    (hr : 0 < R) (hx : x ∈ pool E R) (rx : 5/8*R ≤ x 4)
    {β γ e : ℝ} (pb : 0 ≤ β) (pg : 0 ≤ γ+β*(k 3/k 2)) (de : e*(n/k 4) ≤ β)
    (pr : Profile (delay k n) (unitCost k R*exitRate k) β γ e (γ*(n/k 4))) :
    work (pick 5) ((1/n)^2) 5 (β*(1/k 2)) ((γ+β*(k 3/k 2))*(1/k 4)) (1/25) (10/3*unitCost k R) z v ≤ 0 := by
  have d := residual band row β γ e pb pg de
  obtain ⟨pc,nu,hi,lo,la,ua⟩ := drive band hr hx rx pd ud
  have pn : 0 < n := by linarith [band.big]
  have f := remainder band row lu uu ns 5 (by norm_num)
  have h := capture band row pd pc.le
  obtain ⟨aa,jj,tt,_⟩ := fraction band
  have q := panel aa jj tt pr nu hi lo (X z) (Y z) (U z) (z 5)
  have l := (mixed (s := 1-10/3*(unitCost k R*(k 5*p 3)*n)) (by linarith) (by linarith)
    (1/n*V z) (z 5) (U z)).1
  have inv : n*(1/n) = 1 := by field_simp
  unfold block at q
  unfold top at f
  unfold work
  change _+10/3*unitCost k R*(z 5*v 5)+_+_+_+_+_ ≤ 0
  linarith only [q,l,d,f,h,congrArg (fun t => t*(unitCost k R*(k 5*p 3)*V z*z 5)) inv]

end Wide
#print axioms Wide.profile
#print axioms Wide.normal
end
end GlobalEnvZ.Crossing.Net
