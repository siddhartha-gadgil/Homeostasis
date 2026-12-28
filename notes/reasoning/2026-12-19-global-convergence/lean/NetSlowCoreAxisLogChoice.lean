import NetSlowCoreAxisLogGuard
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



structure LogChoice (P c l C U h δ L q t H r B e : ℝ) : Prop where
  pos : 0 < e
  one : e ≤ 1
  pl : 0 < L
  large : 2*C+P/c*2+1 ≤ L*(l/(12*P))
  pq : 0 < q
  pt : 0 < t
  gap : t+U*q ≤ δ
  small : L*t+2*L*e ≤ q^2
  cut : (H+e)/3 ≤ logCut P c (4*(2*P)+2*c) t
  eh : e ≤ H
  rh : r ≤ H
  slow : r ≤ h
  speed : U ≤ B
  penalty : 1+U*2 ≤ B*r
  strict : 2*r+(1+2*B)*e < l/(12*P)*H
  tiny : B*e ≤ δ

set_option maxHeartbeats 1800000 in
theorem log_choice {δ : ℝ} (pp : 0 < P) (pc : 0 < c) (pl : 0 < l)
    (pC : 0 < C) (pu : 0 < U) (ph : 0 < h) (pd : 0 < δ) :
    ∃ L q t H r B e, LogChoice P c l C U h δ L q t H r B e := by
  let a := l/(12*P)
  have pa : 0 < a := by unfold a; positivity
  let L := (2*C+P/c*2+1)/a
  have pL : 0 < L := by unfold L; positivity
  let q := δ/2/U
  have pq : 0 < q := by unfold q; positivity
  let t := min (δ/2) (q^2/(3*L))
  have pt : 0 < t := by unfold t; positivity
  let H := logCut P c (4*(2*P)+2*c) t
  have pH : 0 < H := Real.exp_pos _
  let r := min H (min h (a*H/4))
  have pr : 0 < r := by unfold r; positivity
  let B := max U ((1+U*2)/r)
  have pb : 0 < B := pu.trans_le (le_max_left _ _)
  let e := min 1 (min t (min H (min (a*H/4/(1+2*B)) (δ/B))))
  have pe : 0 < e := by unfold e; positivity
  have m : e ≤ e := le_rfl
  simp only [e,le_min_iff] at m
  obtain ⟨one,et,eh,eb,ed⟩ := m
  have rt : r ≤ min h (a*H/4) := min_le_right _ _
  have rh := rt.trans (min_le_left _ _)
  have ra := rt.trans (min_le_right _ _)
  refine ⟨L,q,t,H,r,B,e,pe,one,pL,(div_mul_cancel₀ _ pa.ne').ge,pq,pt,?_,?_,?_,
    eh,min_le_left _ _,rh,le_max_left _ _,(div_le_iff₀ pr).mp (le_max_right _ _),?_,?_⟩
  · have i : U*q = δ/2 := mul_div_cancel₀ _ pu.ne'
    rw [i]
    linarith only [show t ≤ δ/2 from min_le_left _ _]
  · have i : t ≤ q^2/(3*L) := min_le_right _ _
    linarith only [(le_div_iff₀ (by positivity)).mp i,mul_le_mul_of_nonneg_left et pL.le]
  · change (H+e)/3 ≤ H
    linarith only [show e ≤ H from eh,pH]
  · change 2*r+(1+2*B)*e < a*H
    linarith only [ra,(le_div_iff₀ (by positivity)).mp eb,mul_pos pa pH]
  rw [mul_comm]
  exact (le_div_iff₀ pb).mp ed

#print axioms log_choice
end
end GlobalEnvZ.Crossing.Net.SlowCore
