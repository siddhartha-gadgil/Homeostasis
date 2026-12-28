import NetSlowCoreScaled
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}

theorem large_pair (hk : ∀ i, 0 < k i) (hr : 0 < R) (hs : Core k m E R S)
    (hu : u ∈ S) (sc : Scale k m A C H u)
    (env : 4*(C+H) ≤ k 8*E) (don : E ≤ 2*v 3) :
    R+E ≤ 4*(u 4+v 3) := by
  have r : u 4+u 5+u 6+u 7 = R := congrFun (hs.totals u hu) 1
  have l : 4*(u 5+Cut.total u) ≤ E := by
    apply le_of_mul_le_mul_left _ (hk 8)
    linarith only [sc.output,sc.pool,env]
  unfold Cut.total at l
  linarith only [hr,r,l,don]

set_option maxHeartbeats 900000 in
theorem large_chart (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (ns : ¬ S.Subsingleton)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f)
    (hf : (k 9+k 10)*f=1) (hd : k 0*d=1+k 8*ceiling k*f)
    (hg : k 2*g=1+k 1*d) (hb : k 4*b=1+k 3*g)
    (sc : ∀ z ∈ S, z 6 ≤ ceiling k ∧ Scale k m A C H z ∧ E ≤ 2*z 3)
    (env : 4*(C+H) ≤ k 8*E)
    (pT : 0 < T) (pq : 0 < q) (pQ : 0 < Q) (tb : T*k 7 ≤ b)
    (safe : 2*Q*(b+g+d+f) ≤ 1) (j1 : 4*(b+g) ≤ Q*T) (j2 : 8 ≤ q)
    (o : 4*T*k 10 ≤ q*b) (feed : 2*(2*(b+g+d)+f)*A ≤ Q*T)
    (slow : 80*(q*k 7) ≤ Q) :
    PlaneBound S (T/b*k 7) ∧ k 5*(R+E) ≤ 8*(q*k 7) := by
  have pj := hk 7
  have pt := mul_pos pT pj
  have pw := half_pos pt
  have qj := mul_pos pq pj
  have a (x : Species) (hx : x ∈ S) : 2*(2*(b+g+d)+f)*k 8*x 0 ≤ Q*(T*k 7) := by
    have n := hs.nonneg x hx
    have l : x 0 ≤ mobile x := by unfold mobile; linarith only [n 1,n 2,n 7]
    have h := (mul_le_mul_of_nonneg_left l (hk 8).le).trans (sc x hx).2.1.mass
    linarith only [mul_le_mul_of_nonneg_right feed pj.le,
      mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*(2*(b+g+d)+f))]
  have weak : ¬ (2*(q*k 7) ≤ k 6+k 7 ∨ 8*(q*k 7) ≤ k 5*(R+E)) := by
    intro fast
    apply ns
    refine SlowCore.collapse hk he hr hm hs
      (SlowCore.graph (t := T*k 7) hs hm qj pb pg pd pf pw ?_) hw
    intro x hx y hy
    refine forces (by linarith only [slow,qj] : q*k 7 ≤ Q) hk hs hx hy pb pg pd pf pw
      hf hd hg hb pt qj tb safe ?_ (Or.inl (half_le_self pt.le)) ?_ ?_ ?_ (sc y hy).1 (a x hx)
    · refine fast.imp_right (fun h => ⟨by linarith only,?_⟩)
      have r := large_pair hk hr hs hx (sc x hx).2.1 env (sc y hy).2.2
      have s := large_pair hk hr hs hy (sc y hy).2.1 env (sc x hx).2.2
      linarith only [h,mul_le_mul_of_nonneg_left r (hk 5).le,mul_le_mul_of_nonneg_left s (hk 5).le]
    · linarith only [mul_le_mul_of_nonneg_right j1 pj.le]
    · linarith only [mul_le_mul_of_nonneg_right j2 (mul_pos pt pj).le]
    linarith only [mul_le_mul_of_nonneg_right o pj.le]
  push Not at weak
  refine ⟨?_,weak.2.le⟩
  rw [div_mul_eq_mul_div]
  apply plane_bound hs hm pQ pb pg pd pf pt
  intro x hx y hy
  refine plane_forces hk hs hx hy pb pg pd pf hf hd hg hb pt pQ tb safe ?_ ?_ ?_ ?_
    (sc y hy).1 (a x hx)
  · linarith only [slow,weak.1,weak.2,pair_total hk hs hx hy,qj]
  · linarith only [mul_le_mul_of_nonneg_right j1 pj.le,mul_pos (add_pos pb pg) pj]
  · linarith only [slow,mul_le_mul_of_nonneg_right j2 pj.le,pj]
  linarith only [mul_le_mul_of_nonneg_right o pj.le,mul_le_mul_of_nonneg_right slow pb.le,
    mul_pos qj pb]

#print axioms large_chart
end
end GlobalEnvZ.Crossing.Net.SlowCore
