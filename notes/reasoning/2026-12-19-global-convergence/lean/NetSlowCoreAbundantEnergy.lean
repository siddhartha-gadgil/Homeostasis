import NetSlowCoreAbundantDissipation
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


namespace Instant
variable {A B O g f r o m Z T a d : ℝ}
variable {φ : ℝ → ℝ}

variable {z₁ t₁ d₁ : ℝ → ℝ}

theorem store_diff (hz : HasDerivAt z₁ z s) (ht : HasDerivAt t₁ t s) :
    HasDerivAt (fun u => store g f r o (z₁ u) (t₁ u))
      (slope g f r o (z₁ s) (t₁ s) z t) s := by
  have b := hz.sub ht
  have l := hz.add (ht.const_mul r)
  have h1 := (((hz.pow 2).add ((ht.pow 2).const_mul r)).const_mul g).add
    ((b.pow 2).const_mul (2*g^2*r))
  have h2 := (h1.add (((b.const_mul (2*g*r*f)).mul ht))).add
    ((ht.pow 2).const_mul (r*f*(1+r*g+g)))
  have h3 := h2.add ((((l.pow 2).const_mul g).add ((ht.pow 2).const_mul r)).const_mul o)
  convert h3 using 1
  · rfl
  unfold slope
  simp
  ring

theorem energy_diff (h : φ ∈ splitFamily)
    (hz : HasDerivAt z₁ (B*(φ (d₁ s)-z₁ s-r*g*(z₁ s-t₁ s))-m*z₁ s) s)
    (ht : HasDerivAt t₁ (B*g*(z₁ s-t₁ s)-m*t₁ s) s)
    (hd : HasDerivAt d₁ (-A*(φ (d₁ s)-z₁ s+r*f*t₁ s+o*(z₁ s+r*t₁ s))
      -O*φ (d₁ s)-m*d₁ s) s) :
    HasDerivAt (fun u => energy A B g f r o φ (d₁ u) (z₁ u) (t₁ u))
      (-diss A B O g f r o m φ (d₁ s) (z₁ s) (t₁ s)) s := by
  have p := (prim_diff h (d₁ s)).comp s hd
  have e := ((store_diff (o := o) (f := f) (r := r) (g := g) hz ht).const_mul A).add
    (p.const_mul (2*g*B))
  convert e using 1
  · rfl
  unfold diss
  rw [← mul_assoc (2*g*B)]
  exact (energy_balance rfl rfl rfl).symm

#print axioms store_diff
#print axioms energy_diff
end Instant
end
end GlobalEnvZ.Crossing.Net.SlowCore
