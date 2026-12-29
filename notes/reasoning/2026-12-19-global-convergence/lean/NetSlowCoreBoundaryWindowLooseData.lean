import NetSlowCoreBoundaryWindowExcessGlobal
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace Loose
open Excess
variable {q e M : ℝ} {w : Six}

structure Data (k : Nine.Rates) (m E R q : ℝ) (S : Set Species) (v : Species) : Prop where
  kin : ∃ e, Fast.Regime k e e q
  he : 0 < E
  hm : 0 ≤ m
  core : Core k m E R S
  stock : m = 0 → ∀ u ∈ S, 0 < Critical.W k u
  ref : Ref k m E R v
  weak : k 8*E ≤ q
  room : 60*E ≤ v 4
  out : k 8*v 6 ≤ q/5

theorem Data.hk (d : Data k m E R q S v) : ∀ j, 0 < k j := d.kin.choose_spec.pos
theorem Data.pq (d : Data k m E R q S v) : 0 < q := d.kin.choose_spec.scale

theorem prepare (h : Fast.Regime k e e q) (hm : 0 ≤ m) (he : 0 < E)
    (hr : Growth.Y k + 63*E ≤ R) (weak : k 8*E ≤ q) (c : Core k m E R S)
    (st : m = 0 → ∀ u ∈ S, 0 < Critical.W k u) (r : Ref k m E R v) :
    Data k m E R q S v := by
  have hk := h.pos
  have n := r.hp.1
  obtain ⟨t,_,o,y,_,_⟩ := Fast.equilibrium_flux h hm r.hp
  refine ⟨⟨e,h⟩,he,hm,c,st,r,weak,?_,?_⟩
  · have a : Core k m E R {v} := by
      refine ⟨isCompact_singleton,?_,?_,?_⟩
      · rintro _ rfl; exact r.tv
      · rintro _ rfl i; exact (n i).le
      intro w hw
      rw [show w = v from hw]
      refine ⟨fun _ => v,rfl,fun _ => rfl,?_⟩
      intro t
      rw [show velocity k m E R v = 0 from funext r.hp.2]
      exact hasDerivAt_const _ _
    have sw : m = 0 → ∀ w ∈ ({v} : Set Species), 0 < Critical.W k w := by
      rintro _ _ rfl
      obtain ⟨a,b,d,_⟩ := Critical.coeff hk
      unfold Critical.W
      have := n 0
      have := n 1
      have := n 2
      have := n 4
      have := n 5
      have := n 7
      positivity
    have pos := (Critical.coeff hk).2.2.1
    have l := Window.reserve hk he hm a sw pos le_rfl (Growth.Y_pos hk).le le_rfl
      (show v ∈ ({v} : Set Species) from rfl)
    have tau : 0 ≤ 1-τ k := by
      rw [sub_nonneg,τ,div_le_iff₀ (add_pos (hk 3) (hk 4))]
      linarith [hk 4]
    have b : β k ≤ 1 := (div_le_one (add_pos (hk 9) (hk 10))).mpr (by linarith [hk 9])
    linarith only [l,hr,he,n 3,mul_nonneg tau (n 2).le,mul_le_mul_of_nonneg_right b he.le,
      mul_le_mul_of_nonneg_right (Fast.branch h).1 he.le]
  apply le_of_mul_le_mul_left _ (n 0)
  linarith only [y,mul_le_mul_of_nonneg_left
    (show 15*v 2 ≤ v 0 by linarith only [t,o,n 2]) h.scale.le]

theorem ratio_bound (d : Data k m E R q S v) (hu : u ∈ S) :
    60*(k 5*u 3) ≤ k 5*v 4 := by
  have n := d.core.nonneg _ hu
  have z : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (d.core.totals _ hu) 0
  linarith only [mul_le_mul_of_nonneg_left
    (show 60*u 3 ≤ v 4 by linarith only [z,d.room,n 0,n 1,n 2,n 5,n 7]) (d.hk 5).le]

structure Bounds (S : Set Species) (v : Species) (w : Six) (M : ℝ) : Prop where
  pos : 0 < M
  limits : ∀ u ∈ S, ∀ i, |coord (u-v) i| ≤ M*w i
  first : w 0 ≤ 23
  second : w 1 ≤ 21
  sum0 : w 0+w 5 ≤ 25
  sum1 : w 1+w 5 ≤ 25
  third : w 2 = 100
  fourth : w 3 = 108
  fifth : w 4 ≤ 28

end Loose

end Window
end Rim
#print axioms Rim.Window.Loose.prepare
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
