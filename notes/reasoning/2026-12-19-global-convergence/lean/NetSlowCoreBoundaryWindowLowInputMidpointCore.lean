import NetSlowCoreBoundaryWindowLowInputMidpointCross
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

open AllCapture
variable {ε U c T P : ℝ}


structure ExcursionTest (k : Nine.Rates) (m E R P T t : ℝ) : Prop extends Residence k P T where
  he : 0 < E
  hr : 0 < R
  hm : 0 ≤ m
  time : 0 < t
  slow : 200*magnify k*t*SlowCore.speed k E R ≤ 1
  supply : magnify k*(T+1/k 10)*(SlowCore.speed k E R+m) ≤ 1
  sensor : ∀ {L S v}, Excursion k m E R P T L S v →
    (m = 0 → ∀ z ∈ S, 0 < Critical.W k z) →
    L ≤ SlowCore.speed k E R*E → L ≤ SlowCore.capacity k E R →
    ∀ z ∈ S, ∀ i : Fin 6, i ≤ 3 → |six (z-v) i| ≤ 5*(t*L)

theorem MidWindow.test (w : MidWindow k m E R P T) :
    ExcursionTest k m E R P T (T+1/k 10) := by
  refine ⟨w.toResidence,w.he,w.hr,w.hm,add_pos w.pt (one_div_pos.mpr (w.pos 10)),?_,w.supply,?_⟩
  · linarith only [w.slow,mul_pos (mul_pos (one_pos.trans_le (magnify_one w.pos))
      (add_pos w.pt (one_div_pos.mpr (w.pos 10)))) (speed_pos w.pos w.he w.hr)]
  intro L S v f hw up cl z hz
  exact midpoint_sensor (midpoint_window w f.core f.hp f.hv f.ln up cl f.flux) w.he hw hz

set_option maxHeartbeats 2600000 in
theorem excursion_core {t : ℝ} (w : ExcursionTest k m E R P T t) (h : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (hv : v ∈ S)
    (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (hu : u ∈ S) : mag5 (u-v) ≤ 0 := by
  have hk := w.pos
  have tp := h.totals _ hv
  obtain ⟨q,hq,top⟩ := h.compact.exists_isMaxOn ⟨v,hv⟩
    (show Continuous (fun z : Species => |z 5-v 5|) by fun_prop).continuousOn
  obtain ⟨z,hz,lim,e⟩ := row_single h (funext hp.2) hq 5
  let D := |(z-v) 5|
  have dn : 0 ≤ D := abs_nonneg _
  have dom (x) (hx : x ∈ S) : |x 5-v 5| ≤ D := le_trans (top hx) lim
  have fl (x) (hx : x ∈ S) : |k 7*(x-v) 5| ≤ k 7*D := by
    rw [abs_mul,abs_of_pos (hk 7)]
    exact mul_le_mul_of_nonneg_left (dom x hx) (hk 7).le
  have up : k 7*D ≤ SlowCore.speed k E R*E := by
    unfold D
    rw [← abs_of_pos (hk 7),← abs_mul,abs_le,Pi.sub_apply]
    constructor <;> linarith only [core_delivery hk w.he w.hm h hz,
      core_delivery hk w.he w.hm h hv,mul_pos (hk 7) (hp.1 5),mul_nonneg (hk 7).le (h.nonneg _ hz 5)]
  have cl : k 7*D ≤ SlowCore.capacity k E R := by
    unfold D
    rw [← abs_of_pos (hk 7),← abs_mul,abs_le,Pi.sub_apply]
    constructor <;> linarith only [SlowCore.flux hk w.hm h hz,
      SlowCore.flux hk w.hm h hv,mul_pos (hk 7) (hp.1 5),mul_nonneg (hk 7).le (h.nonneg _ hz 5)]
  have f : Excursion k m E R P T (k 7*D) S v :=
    ⟨w.toResidence,h,hp,hv,w.hm,mul_nonneg (hk 7).le dn,fl,
      residence_cap w.toResidence w.he w.hm w.supply hp tp⟩
  have sensor := w.sensor f hw up cl
  obtain ⟨x,hx,mx⟩ := h.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (fun z => mag5 (z-v)) by unfold mag5 SlowCore.size; fun_prop).continuousOn
  let M := mag5 (x-v)
  have bd (z) (hz : z ∈ S) : mag5 (z-v) ≤ M := mx hz
  apply (bd u hu).trans
  by_contra! mp
  have pt := w.time
  have gp := one_pos.trans_le (magnify_one hk)
  have slow : 200*magnify k*t*(k 7*D) ≤ M := by
    have r : k 7*D ≤ SlowCore.speed k E R*M := c_peak hk w.hm h hp tp bd hz
    have s : 200*magnify k*t*SlowCore.speed k E R ≤ 1 := w.slow
    linarith only [mul_le_mul_of_nonneg_left r (mul_pos gp pt).le,
      mul_le_mul_of_nonneg_right s mp.le,mp]
  rcases w.hm.eq_or_lt with em|hm
  · subst m
    have b : M ≤ (9+2*Cut.factor k)*(5*(t*(k 7*D))) :=
      closed_reconstruct hk w.he h (hw rfl) hp tp sensor hx
    have g : 9+2*Cut.factor k ≤ 9*magnify k := by
      unfold magnify Cut.factor
      linarith only [(Critical.coeff hk).1,(Critical.coeff hk).2.2.1]
    linarith only [b,slow,mp,mul_le_mul_of_nonneg_right g (mul_nonneg (mul_pos pt (hk 7)).le dn)]
  have l : 200*magnify k*t*SlowCore.speed k E R ≤ 1 := w.slow
  unfold SlowCore.speed at l
  rw [mul_min_of_nonneg _ _ (by positivity),min_le_iff] at l
  rcases l with j|q
  · have small : 200*magnify k*t*(k 7*D) ≤ D := by
      linarith only [mul_le_mul_of_nonneg_right j dn,dn]
    obtain ⟨a,b,r⟩ := excursion_read f hm pt sensor small dn
    exact mp.not_ge (signed_stop r hz rfl e dom hx)
  have test : 205*t*k 7*k 5*R ≤ k 6+k 7 := by
    rw [← mul_div_assoc,div_le_iff₀ (add_pos (hk 6) (hk 7))] at q
    have p := mul_pos (mul_pos pt (hk 7)) (mul_pos (hk 5) w.hr)
    have two : 2 ≤ magnify k := by
      unfold magnify Cut.factor
      linarith only [(Critical.coeff hk).1,(Critical.coeff hk).2.2.1]
    linarith only [q,mul_le_mul_of_nonneg_left two p.le,p,
      mul_pos (mul_pos (mul_pos pt (hk 7)) (mul_pos (hk 5) w.he)) gp]
  obtain ⟨a,b,r⟩ := excursion_read f hm pt sensor slow mp.le
  have g : Bridge k m E R M a b S v :=
    ⟨hk,hm,h,hp,tp,mp,r.wa,r.target,r.wb,r.cancel,r.fac,bd,r.sensor,
      fun _ hy => excursion_cross f w.hr hm pt sensor r bd test hz e hy⟩
  exact bridge_stop g hx rfl

theorem midpoint_core (w : MidWindow k m E R P T) (h : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (hv : v ∈ S)
    (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (hu : u ∈ S) : mag5 (u-v) ≤ 0 := by
  exact excursion_core w.test h hp hv hw hu
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.midpoint_core
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
