import NetSlowCoreBoundaryWindowLowInputUnified
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace LowInput
open Excess Loose Driven
variable {η M H δ a b g n : ℝ}

variable {ε U : ℝ}

def Paths (k : Nine.Rates) (E R ε : ℝ) :=
  100*min (k 2) (k 4) ≤ ε*(k 3+k 4) ∨ Joint k E R ε ∨ Narrow k E R ε

theorem fast_pool (d : Assumptions k m E R η S v) (g : Gap k E R ε)
    (paths : Paths k E R ε)
    (c : 4*input k*E ≤ k 7*U) (p : 40*input k*(k 6+k 7) ≤ ε^2*k 5*k 7*U)
    (hu : u ∈ S) : u 3+(1-weight k ε)*u 5 ≤ U := by
  apply weighted_pool d g _ c p hu
  rcases paths with sel|j|j
  · intro z hz top l
    linarith only [difference sel d g top hz,l,mul_nonneg (weights d.hk g).1.le (d.core.nonneg _ hz 5),
      mul_pos g.pos d.he]
  · exact reserve d g j
  exact narrow_reserve d g j

theorem fast_floor (d : Assumptions k m E R η S v) (g : Gap k E R ε)
    (paths : Paths k E R ε)
    (cap : ∀ x ∈ S, x 3+(1-weight k ε)*x 5 ≤ U)
    (small : 20*U ≤ ε*E) (hu : u ∈ S) : ε*E/2 ≤ u 4 := by
  have p := mul_pos g.pos d.he
  have top (x) (hx : x ∈ S) : x 3+x 5 ≤ 2*U := by
    have n := d.core.nonneg _ hx
    have t : weight k ε ≤ 1/2 := by linarith [(weights d.hk g).2,g.one]
    linarith only [cap x hx,n 3,mul_le_mul_of_nonneg_right t (n 5)]
  rcases paths with sel|j
  · linarith only [difference sel d g cap hu,small,d.core.nonneg _ hu 3,p]
  have b : ∃ w ∈ S, 7/10*ε*E+u 3 ≤ u 4+(1-τ k)*(w 2-u 2) := by
    exact j.elim (fun t => test_floor d t hu) (fun t => tilted_floor d t hu)
  obtain ⟨w,hw,b⟩ := b
  have t : w 2-u 2 ≤ 2*U+5*ε*E/100 := by
    rcases j with j|j
    · linarith only [excursion d j hw hu top,p]
    exact offset_excursion d j.pos j.capture j.weak hw hu top
  have tau : τ k ≤ 1 := (div_le_one (add_pos (d.hk 3) (d.hk 4))).mpr (by linarith [d.hk 4])
  rcases le_total (w 2) (u 2) with low|high
  · linarith only [b,p,d.core.nonneg _ hu 3,mul_nonneg (sub_nonneg.mpr tau) (sub_nonneg.mpr low)]
  linarith only [b,p,small,t,d.core.nonneg _ hu 3,
    mul_nonneg (Critical.coeff d.hk).2.1.le (sub_nonneg.mpr high)]

theorem association (d : Assumptions k m E R η S v) (g : Gap k E R ε)
    (paths : Paths k E R ε)
    (cap : ∀ x ∈ S, x 3+(1-weight k ε)*x 5 ≤ U)
    (small : 20*U ≤ ε*E) (ul : U ≤ L)
    (cost : input k*E+2*k 6*U ≤ L*(ε*E/2)) (hu : u ∈ S) :
    k 5*u 3 ≤ min 1 (k 5)*L := by
  have hk := d.hk
  have wl : weight k ε ≤ 1/2 := by linarith [(weights d.hk g).2,g.one]
  rw [min_mul_of_nonneg _ _ (show 0 ≤ L by
    linarith only [ul,cap u hu,d.core.nonneg _ hu 3,
      mul_le_mul_of_nonneg_right wl (d.core.nonneg _ hu 5),d.core.nonneg _ hu 5])]
  refine le_min ?_ (mul_le_mul_of_nonneg_left ?_ (hk 5).le)
  · obtain ⟨z,hz,mx,eq⟩ := component_peak 3 d.core hu
    have n := d.core.nonneg _ hz
    have f := fast_floor d g paths cap small hz
    have b : z 5 ≤ 2*U := by
      linarith only [cap z hz,n 3,mul_le_mul_of_nonneg_right wl (n 5)]
    simp [velocity,envz_field] at eq
    apply le_of_mul_le_mul_right _ (half_pos (mul_pos g.pos d.he))
    linarith only [eq,cost,input_bound hk (supply d hz),mul_le_mul_of_nonneg_left b (hk 6).le,
      mul_nonneg d.hm (n 3),mul_le_mul_of_nonneg_left f (mul_nonneg (hk 5).le (n 3)),
      mul_le_mul_of_nonneg_left (mx u hu) (mul_pos (mul_pos (hk 5) g.pos) d.he).le]
  linarith only [ul,cap u hu,mul_le_mul_of_nonneg_right wl (d.core.nonneg _ hu 5),d.core.nonneg _ hu 5]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.association
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
