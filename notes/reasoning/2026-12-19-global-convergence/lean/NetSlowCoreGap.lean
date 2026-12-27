import NetSlowCore
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace SlowCore

open Critical AllCapture
variable {b g d f w q t H : ℝ}

def spanW (b g d f w : ℝ) (x : Species) := max (width b g d f x) |w*x 5|

def gap (b g d f w t : ℝ) (x : Species) :=
  (spanW b g d f w x)^2-(t*Cut.total x)^2

theorem span_pos (x : Species) : 0 ≤ spanW b g d f w x :=
  (abs_nonneg _).trans (le_max_right _ _)

theorem incompatible {D z a v : ℝ} (hm : 0 ≤ m) (pq : 0 < q)
    (pos : |z| < D) (ha : a+m*D ≤ -q*D) (hv : |v+m*z| ≤ q/2*D)
    (eq : 2*D*a-2*z*v=0) : False := by
  have pd := (abs_nonneg _).trans_lt pos
  have h : -(z*(v+m*z)) ≤ D*(q/2*D) := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_mul pos.le hv (abs_nonneg _) pd.le
  have sq : z^2 ≤ D^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) pos.le 2
  linarith only [eq,h,mul_le_mul_of_nonneg_left ha pd.le,
    mul_le_mul_of_nonneg_left sq hm,mul_pos pq (sq_pos_of_pos pd)]

theorem obstruction {z : ℝ → Species} {v : Species} (hm : 0 ≤ m) (pq : 0 < q)
    (dz : HasDerivAt z v 0) (mx : ∀ s, gap b g d f w t (z s) ≤ gap b g d f w t (z 0))
    (pos : |t*Cut.total (z 0)| < spanW b g d f w (z 0))
    (hv : |t*(Cut.total v+m*Cut.total (z 0))| ≤ q/2*spanW b g d f w (z 0))
    (L : Species → ℝ) (a : ℝ) (der : HasDerivAt (fun s => L (z s)) a 0)
    (under : ∀ x, |L x| ≤ spanW b g d f w x)
    (touch : L (z 0) = spanW b g d f w (z 0))
    (neg : a+m*L (z 0) ≤ -q*L (z 0)) : False := by
  have loc : IsLocalMax (fun s => (L (z s))^2-(t*Cut.total (z s))^2) 0 := by
    apply Eventually.of_forall
    intro s
    dsimp only
    rw [touch]
    apply le_trans _ (mx s)
    exact sub_le_sub (by simpa using pow_le_pow_left₀ (abs_nonneg _) (under (z s)) 2) le_rfl
  have eq := loc.hasDerivAt_eq_zero ((der.pow 2).sub (((Cut.total_deriv dz).const_mul t).pow 2))
  rw [← touch] at pos hv
  apply incompatible (v := t*Cut.total v) hm pq pos neg
  · rwa [show t*Cut.total v+m*(t*Cut.total (z 0))=t*(Cut.total v+m*Cut.total (z 0)) by ring]
  simpa only [Nat.reduceSub,pow_one,Nat.cast_ofNat] using eq

#print axioms obstruction
end SlowCore
end
end GlobalEnvZ.Crossing.Net
