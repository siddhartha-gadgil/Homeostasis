import NetSlowCoreBoundarySupplyTest
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Transfer
abbrev Vec := Fin 3 → ℝ

def I (b f : ℝ) (u v : Vec) :=
  u 0*v 0+b*(u 1-u 0)*(v 1-v 0)+f*(u 2-u 1)*(v 2-v 1)
def P (p u v : Vec) := p 0*u 0*v 0+p 1*u 1*v 1+p 2*u 2*v 2
def act (b f : ℝ) (v : Vec) : Vec :=
  ![v 0-b*(v 1-v 0),b*(v 1-v 0)-f*(v 2-v 1),f*(v 2-v 1)]
def solve (b f : ℝ) (v : Vec) : Vec :=
  ![v 0+v 1+v 2,v 0+v 1+v 2+(v 1+v 2)/b,v 0+v 1+v 2+(v 1+v 2)/b+v 2/f]
def pin (r : ℝ) : Vec := ![r,0,0]

variable {b f : ℝ} {p u v w : Vec}

theorem inverse (hb : 0 < b) (hf : 0 < f) (v : Vec) :
    act b f (solve b f v) = v := by
  funext i
  fin_cases i <;> simp [act,solve] <;> field_simp <;> ring

theorem inject (hb : 0 < b) (hf : 0 < f) (h : act b f u = act b f v) : u = v := by
  have e (w : Vec) : solve b f (act b f w) = w := by
    funext i
    fin_cases i <;> simp [act,solve] <;> field_simp <;> ring
  rw [← e u,h,e]

theorem dual (b f : ℝ) (v u : Vec) :
    I b f v u = v 0*act b f u 0+v 1*act b f u 1+v 2*act b f u 2 := by
  simp [I,act]
  ring

theorem gain_bound {r d Q a : ℝ} {C D D' : Vec} (hb : 0 < b) (hf : 0 < f)
    (hp : ∀ i, 0 < p i) (hm : 0 ≤ m)
    (e : act b f u = pin r-p*v) (j : D = v-m • u-C)
    (g : p*D' = pin d-act b f D-m • (p*D))
    (o : a = v 0-d-m*r-Q) :
    a*d ≤ -P p D D' + m*(D 0*r+u 0*d-I b f D u-m*P p D u-P p D C) +
      (C 0-Q)*d-m*r*d := by
  have l : I b f D u = D 0*r-P p D v := by rw [dual,e]; simp [pin,P]; ring
  have n : P p D D' = D 0*d-I b f D D-m*P p D D := by
    rw [dual]
    have h (i) : p i*D' i = pin d i-act b f D i-m*(p i*D i) := congrFun g i
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp [pin] at h0 h1 h2
    unfold P
    linear_combination D 0*h0 + D 1*h1 + D 2*h2
  have z : P p D v-m*P p D u-P p D C = P p D D := by
    conv => rhs; arg 3; rw [j]
    simp [P]
    ring
  have j0 : D 0 = v 0-m*u 0-C 0 := congrFun j 0
  have pos : 0 ≤ P p D D := by
    unfold P
    simp only [mul_assoc]
    exact add_nonneg (add_nonneg (mul_nonneg (hp 0).le (mul_self_nonneg _))
      (mul_nonneg (hp 1).le (mul_self_nonneg _))) (mul_nonneg (hp 2).le (mul_self_nonneg _))
  have q : 0 ≤ I b f D D - 2*D 0*d + d^2 := by
    unfold I
    linarith only [sq_nonneg (D 0-d),mul_nonneg hb.le (sq_nonneg (D 1-D 0)),
      mul_nonneg hf.le (sq_nonneg (D 2-D 1))]
  rw [o,n,l]
  linarith only [q,mul_nonneg hm pos,congrArg (fun x => d*x) j0,congrArg (fun x => m*x) z]

end Transfer
#print axioms Transfer.gain_bound
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
