import NetSlowCoreBoundaryWindowMobileControl
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace Mobile
open Excess Loose
variable {q e M : ℝ} {w : Six}

theorem prepare (h : Fast.Regime k e e q (k 3+k 4) (k 9) (k 6) (k 2)) (hm : 0 ≤ m) (he : 0 < E)
    (hr : Growth.Y k + 63*E ≤ R) (c : Core k m E R S)
    (st : m = 0 → ∀ u ∈ S, 0 < Critical.W k u) (r : Ref k m E R v) :
    Data k m E R q S v := by
  have hk := h.pos
  have n := r.hp.1
  obtain ⟨t,_,_,y,oh,_,_⟩ := Fast.raw_flux h hm r.hp
  refine ⟨⟨e,h⟩,he,hm,c,st,r,?_,?_⟩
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
      mul_le_mul_of_nonneg_right (Fast.ratio_le h) he.le]
  have pos := add_pos_of_pos_of_nonneg h.scale hm
  have id := mul_div_cancel₀ (q+m) (hk 10).ne'
  apply le_of_mul_le_mul_right _ (mul_pos h.scale (n 2))
  linarith only [mul_le_mul_of_nonneg_left t (mul_pos (hk 8) (n 6)).le,
    mul_le_mul_of_nonneg_left y pos.le,
    mul_le_mul_of_nonneg_left oh (mul_pos (hk 9) (div_pos pos (hk 10))).le,
    congrArg (fun s => k 9*v 7*s) id]

theorem ratio_bound (d : Data k m E R q S v) (hu : u ∈ S) :
    60*(k 5*u 3) ≤ k 5*v 4 := by
  have n := d.core.nonneg _ hu
  have z : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (d.core.totals _ hu) 0
  linarith only [mul_le_mul_of_nonneg_left
    (show 60*u 3 ≤ v 4 by linarith only [z,d.room,n 0,n 1,n 2,n 5,n 7]) (d.hk 5).le]

def smallW (ρ : ℝ) : Six := ![116/5,21,110,110+3*ρ,35,6]
def largeW (ρ η : ℝ) : Six := ![12-16*η,12,110,110+3*ρ,32,74/5]

theorem witness (d : Data k m E R q S v) (hx : x ∈ S) (ne : x ≠ v)
    (which : w = (smallW ((q+m)/k 10)) ∨ w = (largeW ((q+m)/k 10) (q/k 7))) :
    ∃ M, Bounds S v w M ∧ ∃ u ∈ S, ∃ i, Top k m E R v u w M i := by
  have gap := div_pos (add_pos_of_pos_of_nonneg d.pq d.hm) (d.hk 10)
  have hp := div_pos d.pq (d.hk 7)
  have hi : q/k 7 ≤ 1/20 := (div_le_iff₀ (d.hk 7)).mpr (by linarith [d.kin.choose_spec.transfer])
  have pw : ∀ i, 0 < w i := by
    intro i
    rcases which with rfl|rfl <;> fin_cases i <;> norm_num [smallW,largeW] <;> linarith only [gap,hp,hi]
  choose z hz s eq sign mag mx using fun i => peak d.core hx v i
  let b (i) := |coord (z i-v) i| / w i
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  have lim (u) (hu : u ∈ S) (j) : |coord (u-v) j| ≤ b i*w j :=
    (mx j _ hu).trans ((div_le_iff₀ (pw j)).mp (hi j (Finset.mem_univ j)))
  have pos : 0 < b i := by
    by_contra! n
    exact ne (separates (d.core.totals _ hx) d.ref.tv fun j =>
      abs_nonpos_iff.mp ((lim x hx j).trans (mul_nonpos_of_nonpos_of_nonneg n (pw j).le)))
  refine ⟨b i,⟨pos,lim,?_,?_,?_,?_,?_,?_,?_⟩,z i,hz i,i,
    by unfold b; rw [div_mul_cancel₀ _ (pw i).ne'],eq i⟩
  all_goals rcases which with rfl|rfl <;> norm_num [smallW,largeW] <;> linarith only [gap,hp,hi]

theorem direct (d : Data k m E R q S v) (b : Bounds S v w M) (hu : u ∈ S)
    {i : Fin 6} (top : Top k m E R v u w M i) :
    0 ≤ cost k m (k 5*v 4) (k 5*u 3) (k 8*u 0) (k 8*v 6) w i := by
  let s : ℝ := if 0 ≤ coord (u-v) i then 1 else -1
  have eq : s*coord (u-v) i = M*w i := by
    rw [← top.1]
    unfold s
    split
    · rename_i h; simp [abs_of_nonneg h]
    · rename_i h; simp [abs_of_neg (lt_of_not_ge h)]
  have p (j) : |s*coord (u-v) j| ≤ M*w j := by
    have a : |s*coord (u-v) j| = |coord (u-v) j| := by unfold s; split <;> simp
    exact a.le.trans (b.limits _ hu j)
  have hk := d.hk
  have n := d.core.nonneg _ hu
  have a := compare (m := m) (g := k 5*v 4) hk (mul_nonneg (hk 5).le (n 3))
    (mul_nonneg (hk 8).le (n 0)) (mul_pos (hk 8) (d.ref.hp.1 6)).le i eq p
  have sp : Window.split k u v (k 5*v 4) (k 5*u 3) (k 8*u 0) (k 8*v 6) := by constructor <;> ring
  rw [← dynamics (d.core.totals _ hu) d.ref.tv sp,
    show velocity k m E R v = 0 from funext d.ref.hp.2,sub_zero,top.2,mul_zero] at a
  exact nonneg_of_mul_nonneg_right a b.pos


end Mobile

end Window
end Rim
#print axioms Rim.Window.Mobile.direct
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
