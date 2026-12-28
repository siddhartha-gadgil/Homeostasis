import NetSlowCoreAbundantFisherCorrections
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


namespace FiniteBinding
variable {u : AbundantPath P} {v : Fin 11 → ℝ} {q : Fin 11 → ℝ} {f : Filter ℕ}
variable {p : ℕ → AbundantPath P}

namespace Fisher
open Circuit
variable {U V : ℝ} (g : Circuit.Gains q U V)

variable {X R S : ℝ → Row} {η σ : ℝ}
set_option maxHeartbeats 1800000

theorem charge_bound (pw : 1 ≤ P) (h : q ∈ rateBox P L) (w : Times q U V)
    (le : speedOf q ≤ B) (he : η = B⁻¹) (hs : σ = (B+q 0/3)⁻¹)
    (d : RowsDeriv X R) (e : RowsDeriv R S)
    (r : Routed g (X t) (R t)) (s : Routed g (R t) (S t)) (p : ∀ i, 0 < X t i) :
    ∃ y ≤ q 0*((X t 0-drain g (X t))*Real.log (X t 0))+
        q 0*η*σ/2*(info (X t 0) (R t 0)-info (drain g (X t)) (drain g (R t)))-
        (η-σ)*(info (X t 0) (R t 0)+q 0*((X t 0-drain g (X t))*(R t 0/X t 0))),
      HasDerivAt (fun u => charge g η σ (X u) (R u)) y t := by
  have pr := speed_pos pw h
  have pz := drain_pos g pw h w p
  have py := pre_pos g pw h w p
  have f := route_filter g pw h r
  have l := route_filter g pw h s
  have dz : HasDerivAt (fun u => drain g (X u)) (drain g (R t)) t := mean_deriv (d t) _ _
  have dy : HasDerivAt (fun u => pre g (X u)) (pre g (R t)) t := mean_deriv (d t) _ _
  have c := adj_deriv (t := t) (z := fun u => drain g (X u)) (w := fun u => pre g (X u)) (speedOf q) pz py dz dy
  have a := cross_deriv (t := t) (x := fun u => X u 0) (z := fun u => drain g (X u)) (p 0) pz (d t 0) dz
  have en := ent_store g pr d p pz f
  have i := info_store g pr d e p pz f l
  refine ⟨_,budget_sign (box_positive pw h).1 pr le (routed_budget g pw h w r s p) he hs,?_⟩
  exact ((en.const_mul (q 0)).add (i.const_mul ((η-σ)/2))).sub
    ((c.add (a.const_mul (q 0))).const_mul (η-σ))

theorem linear_charge_bound (pw : 1 ≤ P) (h : q ∈ rateBox P L) (w : Times q U V)
    (le : speedOf q ≤ B) (he : η = B⁻¹) (hs : σ = (B+q 0/3)⁻¹)
    (d : RowsDeriv X R) (e : RowsDeriv R S)
    (r : Routed g (X t) (R t)) (s : Routed g (R t) (S t)) {T : Row} (k : Routed g (S t) T) :
    ∃ y ≤ q 0*((X t 0-drain g (X t))*X t 0)+
        q 0*η*σ/2*((R t 0)^2-(drain g (R t))^2)-
        (η-σ)*((R t 0)^2+q 0*((X t 0-drain g (X t))*R t 0)),
      HasDerivAt (fun u => linearCharge g η σ (X u) (R u)) y t := by
  have pr := speed_pos pw h
  have dz : HasDerivAt (fun u => drain g (X u)) (drain g (R t)) t := mean_deriv (d t) _ _
  have a : HasDerivAt (fun u => (X u 0-drain g (X u))^2/2)
      ((X t 0-drain g (X t))*(R t 0-drain g (R t))) t := by
    convert (((d t 0).sub dz).pow 2).div_const 2 using 1
    simp only [Pi.sub_apply]
    ring
  have en := quad_store g pr d (route_filter g pw h r)
  have i := quad_store g pr e (route_filter g pw h s)
  refine ⟨_,budget_sign (box_positive pw h).1 pr le (linear_budget g pw h w r s k) he hs,?_⟩
  rw [zero_add]
  convert (((en.div_const 2).const_mul (q 0)).add (i.const_mul ((η-σ)/2))).sub
    ((a.const_mul (q 0)).const_mul (η-σ)) using 1
  · rfl
  ring

end Fisher
#print axioms Fisher.charge_bound
#print axioms Fisher.linear_charge_bound
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
