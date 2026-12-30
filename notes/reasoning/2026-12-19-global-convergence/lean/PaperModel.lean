import LeanTheory.Design.EnvZStockGlobal
import LeanTheory.Design.EnvZCriticalLimit
import LeanTheory.Design.EnvZGrowthMinors

/-! Model identities used in the stability paper. -/
namespace LeanTheory.CRN.Design.Growth
open Critical Phase Sensor
variable {k : Fin 11 → ℝ} {m E I a z T p r c y h : ℝ}

theorem class_balances (te : E = a+z+T+p+c+h) (ti : I = r+c+y+h) :
    Steady k m E I ![a,z,T,p,r,c,y,h] ↔
    (k 9 + k 10 + m)*h = k 8*a*y ∧
    k 1*z = (k 0+m)*a+m*h ∧
    (k 3+k 4+m)*T = k 2*z ∧
    k 7*c = (k 10+m)*h+m*y ∧
    k 5*p*r = (k 6+k 7+m)*c ∧
    k 4*T = (k 7+m)*c+m*p := by
  unfold Steady
  rw [envz_field]
  constructor
  · intro H
    have e0 : -k 0*a+k 9*h+k 10*h+k 1*z-k 8*a*y+m*(0-a) = 0 := H 0
    have e2 : k 2*z-k 3*T-k 4*T+m*(0-T) = 0 := H 2
    have e3 : k 4*T-k 5*p*r+k 6*c+m*(0-p) = 0 := H 3
    have e5 : k 5*p*r-k 6*c-k 7*c+m*(0-c) = 0 := H 5
    have e6 : k 9*h+k 7*c-k 8*a*y+m*(0-y) = 0 := H 6
    have e7 : -k 9*h-k 10*h+k 8*a*y+m*(0-h) = 0 := H 7
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith only [e7]
    · linarith only [e0,e7]
    · linarith only [e2]
    · linarith only [e6,e7]
    · linarith only [e5]
    · linarith only [e3,e5]
  · rintro ⟨hh,hz,ht,hc,hr,hp⟩ i
    subst E; subst I
    fin_cases i <;> simp <;> linarith

theorem closed_limit (hk : ∀ i, 0 < k i) (hE : 0 < E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ R, Y k < R → R < Y k + δ →
      ∀ x, PositiveSteady k 0 E R x → envzCons x = ![E,R] →
        dist x (corner E (Y k)) < ε := by
  obtain ⟨δ, hd, H⟩ := trap hk hE hε
  refine ⟨δ, hd, ?_⟩
  intro R hr hu x hx tx
  have h : |R - Y k| < δ := by rw [abs_of_pos (sub_pos.mpr hr)]; linarith
  exact (H 0 R le_rfl hd h {x} (Critical.Filters.stationary_core hx tx) x rfl).1

theorem raw_a2 (A B C D F G H I J L M N O : ℝ) :
    let v := B+C+D+F
    let b := v+A
    let d := B*(D+F)+A*(C+D+F)
    let t := N+O+M
    let z := G+H+I+J
    let p := b+t+L
    Jacobian.raw A B C D F G H I J L M N O 2 =
      H*J+z*p+d+C*F+t*b+L*v+J*G+M*O := by
  simp [Jacobian.raw]
  ring

#print axioms class_balances
#print axioms closed_limit
#print axioms raw_a2
end LeanTheory.CRN.Design.Growth
