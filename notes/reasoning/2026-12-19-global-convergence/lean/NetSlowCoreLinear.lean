import NetSlowCoreNoFloor
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}

theorem actual_high {P : ℝ} (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m)
    (pc : 0 < P) (fl : ∀ S, Core k m E R S → ∀ z ∈ S, k 7*z 5 ≤ P)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f)
    (hd : k 0*d=2) (hg : k 2*g=1+k 1*d)
    (hb : k 4*b=1+k 3*g) (hf : k 10*f=1+(2*k 9+k 10)*(b+g+d)+k 9)
    (pq : 0 < q) (one : q ≤ 1)
    (cap : (k 1+k 2+1)*((k 0+1)*q+JointStock.loss k*(k 8*P)) ≤ k 8*k 1*(m*E))
    (small : (1+k 9/k 10)*(2*f+1)*(k 8*P) ≤ q)
    (gap : top b g d f*(b+g+top b g d f)*speed k E R < q*min b f) :
    Cut.ClassGlobal k m E R := by
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h8 := hk 8
  have h9 := hk 9
  have h10 := hk 10
  have loss : 0 < JointStock.loss k := by unfold JointStock.loss; dsimp; positivity
  have pm : 0 < m := by
    rcases hm.eq_or_lt with e|e
    · subst m
      rw [zero_mul,mul_zero] at cap
      exact False.elim ((not_lt.mpr cap) (by positivity))
    exact e
  obtain ⟨p,hp⟩ := Growth.equilibrium_exists hk pm he hr
  apply high hk he hr pm pb pg pd pf hd hg hb hf hp pq
    (JointStock.output hk pm fl pf pq one cap hp small) one
  · exact gap
  exact fun _ hs _ hx => JointStock.supply hk pm one cap hs (fl _ hs) hx

theorem linear_high (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f)
    (hd : k 0*d=2) (hg : k 2*g=1+k 1*d)
    (hb : k 4*b=1+k 3*g) (hf : k 10*f=1+(2*k 9+k 10)*(b+g+d)+k 9)
    (pq : 0 < q) (one : q ≤ 1)
    (cap : (k 1+k 2+1)*((k 0+1)*q+JointStock.loss k*(k 8*capacity k E R)) ≤ k 8*k 1*(m*E))
    (small : (1+k 9/k 10)*(2*f+1)*(k 8*capacity k E R) ≤ q)
    (gap : top b g d f*(b+g+top b g d f)*k 7 < q*min b f) :
    Cut.ClassGlobal k m E R := by
  apply actual_high hk he hr hm (cap_pos hk he hr) (fun _ hs _ hz => flux hk hm hs hz)
    pb pg pd pf hd hg hb hf pq one cap small
  have pt : 0 < top b g d f := by unfold top; positivity
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) gap

theorem actual_scale (hk : ∀ i, 0 < k i) (pm : 0 < M) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → ∀ s : ℝ, speed j E R ≤ s → ∀ P : ℝ, 0 < P →
      (∀ S, Core j m E R S → ∀ z ∈ S, j 7*z 5 ≤ P) → j 8*P ≤ M*s →
      s < δ → ¬ Cut.ClassGlobal j m E R → j 8*(m*E) ≤ B*s := by
  let d := 2/k 0
  let g := (1+k 1*d)/k 2
  let b := (1+k 3*g)/k 4
  let f := (1+(2*k 9+k 10)*(b+g+d)+k 9)/k 10
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h9 := hk 9
  have h10 := hk 10
  have pd : 0 < d := by unfold d; positivity
  have pg : 0 < g := by unfold g; positivity
  have pb : 0 < b := by unfold b; positivity
  have pf : 0 < f := by unfold f; positivity
  have pt : 0 < top b g d f := by unfold top; positivity
  let W := (1+k 9/k 10)*(2*f+1)
  let V := top b g d f*(b+g+top b g d f)
  let Q := W*M+V/min b f
  let B := (k 1+k 2+1)*((k 0+1)*Q+JointStock.loss k*M)/k 1
  have pl : 0 < JointStock.loss k := by unfold JointStock.loss; dsimp; positivity
  have pw : 0 < W := by unfold W; positivity
  have pv : 0 < V := by unfold V; positivity
  have pq : 0 < Q := by unfold Q; positivity
  refine ⟨1/Q,B,by positivity,by unfold B; positivity,?_⟩
  intro j hj eq E R m he hr hm s js P pP fl cap small fail
  have ps := (speed_pos hj he hr).trans_le js
  have e0 : j 0 = k 0 := congrFun eq 0
  have e1 : j 1 = k 1 := congrFun eq 1
  have e2 : j 2 = k 2 := congrFun eq 2
  have e3 : j 3 = k 3 := congrFun eq 3
  have e4 : j 4 = k 4 := congrFun eq 4
  have e9 : j 9 = k 9 := congrFun eq 9
  have e10 : j 10 = k 10 := congrFun eq 10
  have el : JointStock.loss j = JointStock.loss k := by unfold JointStock.loss; rw [e9,e10]
  by_contra! bad
  apply fail
  refine actual_high hj he hr hm pP fl pb pg pd pf ?_ ?_ ?_ ?_ (mul_pos pq ps) ?_ ?_ ?_ ?_
  · rw [e0]; unfold d; field_simp
  · rw [e2,e1]; unfold g; field_simp
  · rw [e4,e3]; unfold b; field_simp
  · rw [e9,e10]; unfold f; field_simp
  · rw [mul_comm]; exact ((lt_div_iff₀ pq).mp small).le
  · rw [e0,e1,e2,el]
    have e : B*k 1 = (k 1+k 2+1)*((k 0+1)*Q+JointStock.loss k*M) := div_mul_cancel₀ _ h1.ne'
    linarith only [mul_lt_mul_of_pos_left bad h1,congrArg (fun x => x*s) e,
      mul_le_mul_of_nonneg_left cap (mul_pos (add_pos (add_pos h1 h2) zero_lt_one) pl).le]
  · rw [e9,e10]
    have w : W*M ≤ Q := le_add_of_nonneg_right (by positivity)
    exact (mul_le_mul_of_nonneg_left cap pw.le).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right w ps.le)
  have v : V < Q*min b f := (div_lt_iff₀ (lt_min pb pf)).mp (lt_add_of_pos_left _ (mul_pos pw pm))
  change V*speed j E R < _
  linarith only [mul_lt_mul_of_pos_right v ps,mul_le_mul_of_nonneg_left js pv.le]

theorem linear_scale (hk : ∀ i, 0 < k i) (pm : 0 < M) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → ∀ s : ℝ, j 7 ≤ s → j 8*capacity j E R ≤ M*s →
      s < δ → ¬ Cut.ClassGlobal j m E R → j 8*(m*E) ≤ B*s := by
  obtain ⟨δ,B,pδ,pB,run⟩ := actual_scale hk pm
  refine ⟨δ,B,pδ,pB,?_⟩
  intro j hj eq E R m he hr hm s js
  exact run j hj eq E R m he hr hm s (le_trans (min_le_left _ _) js) _
    (cap_pos hj he hr) (fun _ hs _ hz => flux hj hm hs hz)

#print axioms actual_scale

theorem linear_rate (hk : ∀ i, 0 < k i) (pm : 0 < M) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → j 8*capacity j E R ≤ M*j 7 →
      j 7 < δ → ¬ Cut.ClassGlobal j m E R → j 8*(m*E) ≤ B*j 7 := by
  obtain ⟨δ,B,pδ,pB,run⟩ := linear_scale hk pm
  exact ⟨δ,B,pδ,pB,fun j hj eq E R m he hr hm => run j hj eq E R m he hr hm (j 7) le_rfl⟩

#print axioms linear_scale

#print axioms linear_rate
end
end GlobalEnvZ.Crossing.Net.SlowCore
