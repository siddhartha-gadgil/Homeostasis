import NetSlowCoreUniform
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
variable {P η ρ L : ℝ}
open Critical.Cut

theorem radius_le (hk : ∀ i, 0 < k i) (pl : 0 < L) : radius k L ≤ L := by
  let f := 1/(k 9+k 10)
  let d := (1+k 8*ceiling k*f)/k 0
  let g := (1+k 1*d)/k 2
  let b := (1+k 3*g)/k 4
  let q := min (L/2) (1/(2*(b+g+d+f)))
  let t := min b (q*b/(4*k 10))
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h5 := hk 5
  have h6 := hk 6
  have h7 := hk 7
  have h8 := hk 8
  have h9 := hk 9
  have h10 := hk 10
  have hc := ceiling_pos hk
  have pf : 0 < f := by unfold f; positivity
  have pd : 0 < d := by unfold d; positivity
  have pg : 0 < g := by unfold g; positivity
  have pb : 0 < b := by unfold b; positivity
  have pq : 0 < q := by unfold q; positivity
  have pt : 0 < t := by unfold t; positivity
  have lim : radius k L ≤ q*t/(4*(b+g)+8*t) :=
    (min_le_right _ _).trans (min_le_left _ _)
  apply lim.trans
  rw [div_le_iff₀ (by positivity)]
  have qL : q ≤ L/2 := min_le_left _ _
  linarith only [mul_le_mul_of_nonneg_right qL pt.le,mul_pos pl (add_pos pb pg),mul_pos pl pt]

theorem reserve_le {G H : ℝ} (hk : ∀ i, 0 < k i) (pl : 0 < L)
    (hH : k 8*ceiling k ≤ H) (a : 2*L ≤ G) (b : 2*H*L ≤ G)
    (hg : G ≤ k 8*(R-E-Growth.Y k)) (hb : G ≤ k 5*(R-E-Growth.Y k)) :
    L ≤ reserve k E R L := by
  have y := Growth.Y_pos hk
  have h8 := hk 8
  have h5 := hk 5
  have hH' := (mul_pos h8 (ceiling_pos hk)).trans_le hH
  have pr := radius_pos hk pl
  have cap : 2*(headroom k (radius k L)-Growth.Y k) ≤ R-E-Growth.Y k := by
    apply le_of_mul_le_mul_left _ h8
    unfold headroom
    linarith only [hg,b,mul_pos (mul_pos h8 y) pr,
      mul_le_mul_of_nonneg_right hH pr.le,mul_le_mul_of_nonneg_left (radius_le hk pl) hH'.le]
  unfold reserve
  linarith only [a,hb,mul_le_mul_of_nonneg_left cap h5.le]

#print axioms radius_le
#print axioms reserve_le
end SlowCore
end
end GlobalEnvZ.Crossing.Net
