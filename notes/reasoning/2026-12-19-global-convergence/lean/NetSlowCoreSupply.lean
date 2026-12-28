import NetSlowCoreSplit
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
theorem free_supply {C Q T h q f : ℝ} (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z) (eh : h = m+k 7)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f)
    (hf : (k 9+k 10)*f=1) (hd : k 0*d=1+k 8*ceiling k*f)
    (hg : k 2*g=1+k 1*d) (hb : k 4*b=1+k 3*g)
    (out : ∀ y ∈ S, y 6 ≤ ceiling k)
    (mob : ∀ y ∈ S, mobile y ≤ C*h*E)
    (free : ∀ y ∈ S, 2*q*h ≤ k 5*y 4)
    (pT : 0 < T) (pq : 0 < q) (tb : T*h ≤ b) (qQ : q*h ≤ Q)
    (safe : 2*Q*(b+g+d+f) ≤ 1) (j1 : 4*(b+g) ≤ Q*T) (j2 : 8 ≤ q)
    (o : 4*T*k 10 ≤ q*b) (feed : 2*(2*(b+g+d)+f)*(k 8*E)*C ≤ Q*T) :
    S.Subsingleton := by
  have ph : 0 < h := eh.symm ▸ add_pos_of_nonneg_of_pos hm (hk 7)
  have j : k 7 ≤ h := by linarith only [hm,eh]
  have pt := mul_pos pT ph
  have pw := half_pos pt
  refine SlowCore.collapse hk he hr hm hs
    (SlowCore.graph (t := T*h) hs hm (mul_pos pq ph) pb pg pd pf pw ?_) hw
  intro x hx y hy'
  refine forces qQ hk hs hx hy' pb pg pd pf pw hf hd hg hb pt (mul_pos pq ph) tb safe
    (Or.inr ⟨by linarith only,by linarith only [free x hx,free y hy',mul_nonneg (hk 5).le (hs.nonneg x hx 3),mul_nonneg (hk 5).le (hs.nonneg y hy' 3)]⟩)
    (Or.inl (half_le_self pt.le)) ?_ ?_ ?_ (out y hy') ?_
  · linarith only [mul_le_mul_of_nonneg_right j1 ph.le,mul_le_mul_of_nonneg_left j (add_pos pb pg).le]
  · linarith only [mul_le_mul_of_nonneg_right j2 (mul_pos pt ph).le,mul_le_mul_of_nonneg_left j pt.le]
  · linarith only [mul_le_mul_of_nonneg_right o ph.le]
  have nx := hs.nonneg x hx
  have a : x 0 ≤ C*h*E := by
    apply le_trans _ (mob x hx)
    unfold mobile
    linarith only [nx 1,nx 2,nx 7]
  linarith only [mul_le_mul_of_nonneg_right feed ph.le,
    mul_le_mul_of_nonneg_left a (show 0 ≤ 2*(2*(b+g+d)+f)*k 8 by have := hk 8; positivity)]

set_option maxHeartbeats 2000000 in
theorem supply_range {hi : ℝ} (hk : ∀ i, 0 < k i) (phi : 0 < hi) :
    ∃ C D ε : ℝ, 0 < C ∧ 0 < D ∧ 0 < ε ∧
      ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → j 8*E ≤ hi → m+j 7 ≤ ε →
      ∀ S, Core j m E R S → (m = 0 → ∀ z ∈ S, 0 < Critical.W j z) →
      (∀ x ∈ S, mobile x ≤ C*(m+j 7)*E) ∧
      ((∀ x ∈ S, D*(m+j 7) ≤ j 5*x 4) → S.Subsingleton) := by
  let f := 1/(k 9+k 10)
  let d := (1+k 8*ceiling k*f)/k 0
  let g := (1+k 1*d)/k 2
  let b := (1+k 3*g)/k 4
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
  let C := (b+g+d+f)*(b+g)/b
  have pc : 0 < C := by unfold C; positivity
  let Q := 1/(2*(b+g+d+f))
  let T := (4*(b+g)+2*(2*(b+g+d)+f)*hi*C)/Q
  let q := 8+4*T*k 10/b
  have pQ : 0 < Q := by unfold Q; positivity
  have pT : 0 < T := by unfold T; positivity
  have pq : 0 < q := by unfold q; positivity
  refine ⟨C,2*q,min (1/hi) (min (b/T) (Q/q)),pc,by positivity,by positivity,?_⟩
  intro j hj eq E R m he hr hm cap small S hs hw
  rw [le_min_iff,le_min_iff] at small
  obtain ⟨slow,t,qQ⟩ := small
  have e0 : j 0 = k 0 := congrFun eq 0
  have e1 : j 1 = k 1 := congrFun eq 1
  have e2 : j 2 = k 2 := congrFun eq 2
  have e3 : j 3 = k 3 := congrFun eq 3
  have e4 : j 4 = k 4 := congrFun eq 4
  have e9 : j 9 = k 9 := congrFun eq 9
  have e10 : j 10 = k 10 := congrFun eq 10
  have scale : j 8*ceiling j = k 8*ceiling k := by
    rw [← scaled_ceiling hj,eq,scaled_ceiling hk]
  have ph := add_pos_of_nonneg_of_pos hm (hj 7)
  have supply : j 8*E*(m+j 7) ≤ 1 :=
    (mul_le_mul_of_nonneg_right cap ph.le).trans (by rw [mul_comm]; exact (le_div_iff₀ phi).mp slow)
  have le : j 7 ≤ m+j 7 := by linarith only [hm]
  have p := mul_pos (hj 8) he
  have ml : j 8*(m*E) ≤ 1 := by
    linarith only [supply,mul_le_mul_of_nonneg_left (show m ≤ m+j 7 by linarith only [hj 7]) p.le]
  have jl : j 8*capacity j E R ≤ 1 := by
    have u : capacity j E R ≤ j 7*E :=
      (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (hj 7).le)
    linarith only [supply,mul_le_mul_of_nonneg_left le p.le,mul_le_mul_of_nonneg_left u (hj 8).le]
  have out := capped hj he hm ml jl hs hw (fun _ hx => flux hj hm hs hx)
  rw [show headroom j 1 = ceiling j by unfold headroom; ring] at out
  have mob (x : Species) (hx : x ∈ S) : mobile x ≤ C*(m+j 7)*E := by
    refine mobile_upper hj hm he hs hx rfl pb pg pd pf ?_ ?_ ?_ ?_
      (by unfold C; exact le_of_eq (mul_div_cancel₀ _ pb.ne').symm) out
    · rw [e9,e10]; unfold f; field_simp
    · rw [e0,scale]; unfold d; field_simp
    · rw [e2,e1]; unfold g; field_simp
    · rw [e4,e3]; unfold b; field_simp
  refine ⟨mob,?_⟩
  intro free
  have cost : Q*T = 4*(b+g)+2*(2*(b+g+d)+f)*hi*C := by unfold T; field_simp
  have tb : T*(m+j 7) ≤ b := by rw [mul_comm]; exact (le_div_iff₀ pT).mp t
  have ql : q*(m+j 7) ≤ Q := by rw [mul_comm]; exact (le_div_iff₀ pq).mp qQ
  refine free_supply hj he hr hm hs hw rfl pb pg pd pf ?_ ?_ ?_ ?_ out mob free
    pT pq tb ql ?_ ?_ ?_ ?_ ?_
  · rw [e9,e10]; unfold f; field_simp
  · rw [e0,scale]; unfold d; field_simp
  · rw [e2,e1]; unfold g; field_simp
  · rw [e4,e3]; unfold b; field_simp
  · unfold Q; apply le_of_eq; field_simp
  · rw [cost]; exact le_add_of_nonneg_right (by positivity)
  · unfold q; exact le_add_of_nonneg_right (by positivity)
  · rw [e10]
    unfold q
    rw [add_mul,div_mul_cancel₀ _ pb.ne']
    exact le_add_of_nonneg_left (by positivity)
  have feed : 2*(2*(b+g+d)+f)*(j 8*E)*C ≤ Q*T := by
    linarith only [cost,pb,pg,mul_le_mul_of_nonneg_right cap (by positivity : 0 ≤ 2*(2*(b+g+d)+f)*C)]
  exact feed

#print axioms supply_range
end
end GlobalEnvZ.Crossing.Net.SlowCore
