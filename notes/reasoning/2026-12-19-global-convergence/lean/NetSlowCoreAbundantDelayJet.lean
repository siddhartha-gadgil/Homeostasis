import NetSlowCoreAbundantDelaySupply
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {c p r z y l a t : ℝ}

variable {e h Y P U s : ℝ}


namespace Delay
variable {G C F R m B O A l τ k p h w H n b c U V : ℝ}
variable {X Y : Fin 6 → ℝ}

structure Jet (m R B k p h w H n b c : ℝ) (X Y : Fin 6 → ℝ) : Prop where
  j : Y 0 = X 1
  v : Y 1 = X 2
  t : X 3 = p*X 0+h*X 1+k*X 2
  t₁ : Y 3 = X 4
  t₂ : X 4 = p*X 1+h*X 2+k*Y 2
  u : X 5 = X 4+c*X 3+R*(w*X 0+k*X 1)
  u₁ : Y 5 = Y 4+n*X 4+H*X 3-R*X 0-m*X 5

def mt (n H : ℝ) (X Y : Fin 6 → ℝ) := Y 4+n*X 4+H*X 3

theorem Jet.balance (g : Jet m R B k p h w H n b c X Y) :
    (mt n H X Y-R*X 0+B*(X 4+b*X 3))*(mt n H X Y+O*X 5) =
    changeForm R B O k p h w H n b c X Y+dissipation m R B O k p h w H n b c X Y := by
  have a := supply (m := m) (R := R) (B := B) (O := O) (k := k) (p := p) (h := h)
    (w := w) (H := H) (n := n) (b := b) (c := c) (X 0) (X 1) (X 2) (Y 2) (Y 4)
  dsimp only at a
  rw [← g.t,← g.t₂,← g.u,← g.u₁] at a
  have e : (![X 0,X 1,X 2,X 3,X 4,X 5] : Fin 6 → ℝ) = X := by
    funext i
    fin_cases i <;> simp
  have f : (![X 1,X 2,Y 2,X 4,Y 4,Y 5] : Fin 6 → ℝ) = Y := by
    funext i
    fin_cases i <;> simp [g.j,g.v,g.t₁]
  rw [e,f] at a
  exact a

theorem Jet.diss (g : Jet m R B k p h w H n b c X Y)
    (good : Coeff R m B O k p h w H n b c) :
    0 ≤ dissipation m R B O k p h w H n b c X Y ∧
      (dissipation m R B O k p h w H n b c X Y = 0 → X = 0) := by
  obtain ⟨a,b',c',d⟩ := margins good
  have po' := good.po
  have pm := good.pm
  unfold dissipation
  refine ⟨by positivity,?_⟩
  intro z
  have z0 := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp z
  have z1 := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp z0.1
  have z2 := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp z1.1
  have z3 := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp z2.1
  have z4 := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp z3.1
  have x0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp z4.1).resolve_left a.ne')
  have x1 := sq_eq_zero_iff.mp ((mul_eq_zero.mp z4.2).resolve_left b'.ne')
  have x2 := sq_eq_zero_iff.mp ((mul_eq_zero.mp z3.2).resolve_left c'.ne')
  have x3 : X 3 = 0 := by simp [g.t,x0,x1,x2]
  have he := good.gain
  have n0 : 0 < c₁ H n B b O := by
    unfold c₁
    linarith only [he,good.pr,mul_pos good.po good.pb,
      mul_nonneg good.pb.le (sub_nonneg.mpr good.pn)]
  have y : k*Y 2 = 0 := by
    have e := z2.2
    rw [mul_assoc,← mul_pow] at e
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left n0.ne')
  have x4 : X 4 = 0 := by rw [g.t₂,x1,x2,y]; ring
  have x5 : X 5 = 0 := by simp [g.u,x0,x1,x3,x4]
  funext i
  fin_cases i <;> simp [x0,x1,x2,x3,x4,x5]

#print axioms Jet.balance
#print axioms Jet.diss
end Delay
end
end GlobalEnvZ.Crossing.Net.SlowCore
