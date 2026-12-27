import NetSlowCoreSpeed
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

def radius (k : Nine.Rates) (L : ℝ) :=
  let f := 1/(k 9+k 10)
  let d := (1+k 8*ceiling k*f)/k 0
  let g := (1+k 1*d)/k 2
  let b := (1+k 3*g)/k 4
  let q := min (L/2) (1/(2*(b+g+d+f)))
  let t := min b (q*b/(4*k 10))
  min 1 (min (q*t/(4*(b+g)+8*t))
    (q*t*(b+g+d)/(2*(2*(b+g+d)+f)*(b+g+d+f)*(2*(b+g)))))

theorem radius_pos (hk : ∀ i, 0 < k i) (pl : 0 < L) : 0 < radius k L := by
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
  unfold radius
  dsimp only
  positivity

def reserve (k : Nine.Rates) (E R L : ℝ) :=
  k 5*(R-E-headroom k (radius k L))

theorem low_growth (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m)
    (hy : m = 0 → Growth.Y k < R) (pl : 0 < L) (ex : L ≤ k 6+k 7 ∨ L ≤ reserve k E R L)
    (slow : speed k E R ≤ radius k L)
    (small : k 8*capacity k E R ≤ radius k L)
    (limited : k 8*(m*E) ≤ radius k L) : ClassGlobal k m E R := by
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
  have cap : radius k L ≤ q*t*(b+g+d)/(2*(2*(b+g+d)+f)*(b+g+d+f)*(2*(b+g))) :=
    (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨w,pw,half,a,j1,j2⟩ := weight hk pt pq pb pg (speed_pos hk he hr) rfl
    ((le_div_iff₀ (by positivity)).mp (slow.trans lim))
  have o := (le_div_iff₀ (by positivity : 0 < 4*k 10)).mp
    (show t ≤ q*b/(4*k 10) from min_le_right _ _)
  have safe := (le_div_iff₀ (by positivity : 0 < 2*(b+g+d+f))).mp
    (show q ≤ 1/(2*(b+g+d+f)) from min_le_right _ _)
  have qL : q ≤ L/2 := min_le_left _ _
  have eff : 2*q ≤ k 6+k 7 ∨ (2*w ≤ t ∧ 2*q ≤ reserve k E R L) := by
    by_cases e : L ≤ k 6+k 7
    · exact Or.inl (by linarith only [e,qL])
    have r := ex.resolve_left e
    refine Or.inr ⟨half ?_,by linarith only [r,qL]⟩
    have pr := radius_pos hk pl
    have y := Growth.Y_pos hk
    have pk := Cut.factor_pos hk
    have aux : 0 < ceiling k - Growth.Y k := by
      unfold ceiling
      dsimp only
      rw [add_sub_cancel_left]
      positivity
    have h := add_pos y (mul_pos aux pr)
    change 0 < headroom k (radius k L) at h
    unfold reserve at r
    unfold speed
    apply min_eq_left
    rw [le_div_iff₀ (add_pos h6 h7)]
    have damp : k 6+k 7 ≤ k 5*(R+E) := by
      linarith only [e,r,mul_pos h5 he,mul_pos h5 h]
    simpa only [mul_comm (k 6+k 7) _] using mul_le_mul_of_nonneg_right damp h7.le
  apply low (ρ := radius k L) hk he hr hm hy (fun _ hs _ hx => flux hk hm hs hx) pb pg pd pf pw
    (by unfold f; field_simp) (by unfold d; field_simp) (by unfold g; field_simp)
    (by unfold b; field_simp) pt pq (min_le_left _ _) (by linarith only [safe])
    eff a j1 j2 (by linarith only [o]) (min_le_left _ _) limited small
  rw [mul_comm _ (radius k L)]
  exact (le_div_iff₀ (by positivity)).mp cap

#print axioms radius_pos
#print axioms low_growth
end SlowCore
end
end GlobalEnvZ.Crossing.Net
