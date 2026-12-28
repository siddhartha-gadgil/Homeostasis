import NetSlowCoreAbundantEnergy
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

theorem collapse (w : Good A B O g f r o m) (h : φ ∈ splitFamily)
    (hx : x ∈ pathBox P) (Z T : Species → ℝ) (cz : Continuous Z) (ct : Continuous T)
    (hz : ∀ s, HasDerivAt (fun t => Z (x t))
      (B*(φ (splitCoord (x s))-Z (x s)-r*g*(Z (x s)-T (x s)))-m*Z (x s)) s)
    (ht : ∀ s, HasDerivAt (fun t => T (x t)) (B*g*(Z (x s)-T (x s))-m*T (x s)) s)
    (hd : ∀ s, HasDerivAt (fun t => splitCoord (x t))
      (-A*(φ (splitCoord (x s))-Z (x s)+r*f*T (x s)+o*(Z (x s)+r*T (x s)))
        -O*φ (splitCoord (x s))-m*splitCoord (x s)) s) (t : ℝ) :
    φ (splitCoord (x t)) = 0 ∧ Z (x t) = 0 ∧ T (x t) = 0 := by
  let V := fun u => energy A B g f r o φ (splitCoord u) (Z u) (T u)
  let D := fun u => diss A B O g f r o m φ (splitCoord u) (Z u) (T u)
  have cp : Continuous (primitive φ) :=
    continuous_iff_continuousAt.mpr fun s => (prim_diff h s).continuousAt
  have cf := phi_cont h
  have cv : Continuous V := by unfold V energy store splitCoord; fun_prop
  have cd : Continuous D := by unfold D diss store loss splitCoord; fun_prop
  have kp : IsCompact (univ.pi (fun _ : Fin 8 => Icc (-1:ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have bs (u) := signs w h (splitCoord u) (Z u) (T u)
  have z := descent (x := x) kp (fun s i _ => abs_le.mp (hx.2 i s s).1) cv cd
    (fun s => energy_diff (d₁ := fun t => splitCoord (x t)) (z₁ := fun t => Z (x t))
      (t₁ := fun t => T (x t)) h (hz s) (ht s) (hd s))
    (fun u => (bs u).1) (fun u => (bs u).2.1) (fun u e => ((bs u).2.2 e).2.2.2) t
  obtain ⟨a,b,c,_⟩ := (bs _).2.2 z
  exact ⟨a,b,c⟩

#print axioms collapse
end Instant
end
end GlobalEnvZ.Crossing.Net.SlowCore
