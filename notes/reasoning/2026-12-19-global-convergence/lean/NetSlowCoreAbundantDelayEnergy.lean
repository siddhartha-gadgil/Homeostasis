import NetSlowCoreAbundantDelayDescent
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
variable {φ : ℝ → ℝ}

def energy (A R B O k p h w H n b c : ℝ) (φ : ℝ → ℝ) (d : ℝ) (X : Fin 6 → ℝ) :=
  form R B O k p h w H n b c X + A*R^2*Instant.primitive φ d

def loss (A m R B O k p h w H n b c : ℝ) (φ : ℝ → ℝ) (d : ℝ) (X Y : Fin 6 → ℝ) :=
  dissipation m R B O k p h w H n b c X Y + A*R^2*(O*(φ d)^2+m*(φ d*d))

theorem Jet.energy_zero (g : Jet m R B k p h w H n b c X Y)
    (good : Coeff R m B O k p h w H n b c) (pa : 0 < A) (hφ : φ ∈ splitFamily) (d : ℝ) :
    0 ≤ loss A m R B O k p h w H n b c φ d X Y ∧
    (loss A m R B O k p h w H n b c φ d X Y = 0 → φ d = 0 ∧ X = 0 ∧ energy A R B O k p h w H n b c φ d X = 0) := by
  have a := g.diss good
  have pr := good.pr
  have po' := good.po
  have pm := good.pm
  have v := Instant.prim_bounds hφ d
  have t := mul_nonneg pm (v.1.trans v.2)
  have n := a.1
  unfold loss
  refine ⟨by positivity,?_⟩
  intro z
  have e := (add_eq_zero_iff_of_nonneg n (by positivity)).mp z
  have u := a.2 e.1
  have l := (mul_eq_zero.mp e.2).resolve_left (by positivity)
  have j := (add_eq_zero_iff_of_nonneg (by positivity) t).mp l
  have p0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp j.1).resolve_left po'.ne')
  have h0 : Instant.primitive φ d = 0 := by linarith only [v,congrArg (fun x => x*d) p0]
  exact ⟨p0,u,by simp [energy,form,u,h0]⟩

theorem energy_row {ξ : ℝ → Fin 6 → ℝ} {δ : ℝ → ℝ} (hφ : φ ∈ splitFamily)
    (g : Jet m R B k p h w H n b c (ξ s) Y)
    (dx : ∀ i, HasDerivAt (fun t => ξ t i) (Y i) s)
    (da : A*R*φ (δ s) = mt n H (ξ s) Y-R*ξ s 0+B*(ξ s 4+b*ξ s 3))
    (dd : HasDerivAt δ d s)
    (rd : -R*d = mt n H (ξ s) Y+O*ξ s 5+R*(O*φ (δ s)+m*δ s)) :
    HasDerivAt (fun t => energy A R B O k p h w H n b c φ (δ t) (ξ t))
      (-loss A m R B O k p h w H n b c φ (δ s) (ξ s) Y) s := by
  have f := form_deriv (R := R) (B := B) (O := O) (k := k) (p := p) (h := h)
    (w := w) (H := H) (n := n) (b := b) (c := c) dx
  have j := (Instant.prim_diff hφ (δ s)).comp s dd
  convert f.add (j.const_mul (A*R^2)) using 1
  · rfl
  have e := g.balance (O := O)
  rw [← da] at e
  unfold loss
  linarith only [e,congrArg (fun x => A*R*φ (δ s)*x) rd]

#print axioms Jet.energy_zero
#print axioms energy_row
end Delay
end
end GlobalEnvZ.Crossing.Net.SlowCore
