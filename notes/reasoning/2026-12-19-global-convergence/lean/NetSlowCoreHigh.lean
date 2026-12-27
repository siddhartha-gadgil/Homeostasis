import NetSlowCoreFive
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
variable {M : ℝ}

set_option maxHeartbeats 1600000 in
theorem high (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 < m)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f)
    (hd : k 0*d=2) (hg : k 2*g=1+k 1*d)
    (hb : k 4*b=1+k 3*g) (hf : k 10*f=1+(2*k 9+k 10)*(b+g+d)+k 9)
    (hp : Growth.PositiveSteady k m E R p) (pq : 0 < q)
    (small : k 8*p 6*(2*f+1) ≤ 1) (one : q ≤ 1)
    (gap : top b g d f*(b+g+top b g d f)*speed k E R < q*min b f)
    (rem : ∀ S, Core k m E R S → ∀ z ∈ S, q ≤ k 8*z 0+m) : ClassGlobal k m E R := by
  apply class_global hk he hr hm.le (by intro h; linarith)
  intro S hs _
  have tp := Critical.equilibrium_totals hm _ hp.2
  have eq (x : Species) (hx : x ∈ S) : x = p := by
    have cont : Continuous (fun z : Species => mag5 (z-p)) := by unfold mag5 size; fun_prop
    obtain ⟨a,ha,mx⟩ := hs.compact.exists_isMaxOn ⟨x,hx⟩ cont.continuousOn
    let M := mag5 (a-p)
    have bound (z : Species) (hz : z ∈ S) : mag5 (z-p) ≤ M := mx hz
    have lim {z : Species} (hz : z ∈ S) := c_peak hk hm.le hs hp tp bound hz
    obtain ⟨z,hz,le,dz⟩ := AllCapture.maximum hs ha p pb pg pd pf (le_refl (0:ℝ))
    have hn := hs.nonneg z hz
    have v := splitflow (b := b) (g := g) (d := d) (f := f) (l := 0) k m E R z p
    rw [show velocity k m E R p = 0 from funext hp.2,sub_zero,dz] at v
    have row := five_row hm.le pb pg pd pf hd hg hb hf small one (rem S hs z hz) (z-p)
      (v.le.trans (majorize hk (hn 0) (hp.1 6).le (hn 4) (hp.1 3).le pb pg pd pf le_rfl _))
    have pt : 0 < top b g d f := by unfold top; positivity
    have sz : min b f*M ≤ top b g d f*mag5 (z-p) :=
      ((five_bounds pb pg pd pf (a-p)).1.trans le).trans (five_bounds pb pg pd pf (z-p)).2
    have tight : M ≤ 0 := by
      by_contra! pos
      linarith only [mul_lt_mul_of_pos_right gap pos,mul_le_mul_of_nonneg_left sz pq.le,
        mul_le_mul_of_nonneg_left row pt.le,mul_le_mul_of_nonneg_left (lim hz)
          (mul_pos pt (add_pos (add_pos pb pg) pt)).le]
    have h5 := (lim hx).trans (mul_nonpos_of_nonneg_of_nonpos (speed_pos hk he hr).le tight)
    have c := nonpos_of_mul_nonpos_right h5 (hk 7)
    obtain ⟨h3,h4⟩ := pools (hs.totals x hx) tp
    have t := (bound x hx).trans tight
    unfold mag5 size at t
    have az := vanish (v := fun i => |(x-p) i|) (fun _ => abs_nonneg _) h3 h4
      (by unfold AllCapture.total; linarith only [t,c])
    ext i
    exact sub_eq_zero.mp (abs_eq_zero.mp (congrFun az i))
  exact fun x hx y hy => (eq x hx).trans (eq y hy).symm

#print axioms high
end SlowCore
end
end GlobalEnvZ.Crossing.Net
