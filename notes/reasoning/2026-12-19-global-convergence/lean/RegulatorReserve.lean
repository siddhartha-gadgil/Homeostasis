import RegulatorTotals

namespace GlobalEnvZ.Regulator
open Nine LeanTheory.CRN.Design
noncomputable section

variable {k : Nine.Rates} {x : Species} {m E R : ℝ}

def timeCost (k : Nine.Rates) (m : ℝ) :=
  1/k 4+(1+k 1/(k 0+m))*(k 3+k 4+m)/(k 2*k 4)

def demand (k : Nine.Rates) (m E : ℝ) :=
  E*(k 7+m)/(m*(1+timeCost k m*(k 7+m)))

theorem time_pos (hp : ∀ i, 0 < k i) (hm : 0 < m) : 0 < timeCost k m := by
  have := hp 0
  have := hp 1
  have := hp 2
  have := hp 3
  have := hp 4
  unfold timeCost
  positivity

theorem sensor_balance (hp : ∀ i, 0 < k i) (hm : 0 < m)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R]) :
    E = x 5+x 3+timeCost k m*(k 4*x 2)+k 0*x 7/(k 0+m) := by
  have t0 := congrFun tx 0
  have e0 := hx.2 0
  have e2 := hx.2 2
  have e7 := hx.2 7
  norm_num [envz_field,envzCons] at e0 e2 e7 t0
  have h0 := hp 0
  have h2 := hp 2
  have h4 := hp 4
  have a : (k 0+m)*x 0 = k 1*x 1-m*x 7 := by linarith only [e0,e7]
  have z : (k 3+k 4+m)*x 2 = k 2*x 1 := by linarith only [e2]
  have eq : timeCost k m*(k 4*x 2) = x 2+(1+k 1/(k 0+m))*x 1 := by
    unfold timeCost
    rw [add_mul,show (1:ℝ)/k 4*(k 4*x 2) = x 2 by field_simp]
    congr 1
    field_simp
    linarith only [congrArg (fun t => (k 0+m+k 1)*t) z]
  rw [eq]
  field_simp
  linarith only [a,congrArg (fun t => (k 0+m)*t) t0]

theorem regulator_reserve (hp : ∀ i, 0 < k i) (hm : 0 < m)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R]) :
    R-demand k m E < x 4 := by
  have e3 := hx.2 3
  have e5 := hx.2 5
  have e6 := hx.2 6
  have e7 := hx.2 7
  have t1 := congrFun tx 1
  norm_num [envz_field,envzCons] at e3 e5 e6 e7 t1
  have ht := time_pos hp hm
  have hj := hp 7
  have ha := hp 0
  have h7 := hx.1 7
  have h : m*(R-x 4) < (k 7+m)*x 5 := by
    linarith only [congrArg (fun u => m*u) t1,e6,e7,mul_pos (hp 10) h7]
  have ef : (k 7+m)*x 5 ≤ k 4*x 2 := by
    linarith only [e3,e5,mul_pos hm (hx.1 3)]
  have hs : (1+timeCost k m*(k 7+m))*x 5 ≤ E := by
    linarith only [sensor_balance hp hm hx tx,hx.1 3,
      show 0 < k 0*x 7/(k 0+m) by positivity,mul_le_mul_of_nonneg_left ef ht.le]
  unfold demand
  rw [sub_lt_comm,lt_div_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_right h (show 0 < 1+timeCost k m*(k 7+m) by positivity),
    mul_le_mul_of_nonneg_right hs (add_pos hj hm).le]

theorem growth_reserve (h : Order k) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hb : G k ≤ k 5*(R-demand k m E)) :
    ∃ x, Growth.PositiveSteady k m E R x ∧ envzCons x = ![E,R] ∧ Chemical.Stable k m E R x := by
  obtain ⟨x,hx,tx⟩ := exists_steady h hm.le he hr (fun hz => (hm.ne' hz).elim)
  exact ⟨x,hx,tx,rate_order h hm.le he hr hx tx
    (hb.trans (mul_le_mul_of_nonneg_left (regulator_reserve h.pos hm hx tx).le (h.pos 5).le))⟩

theorem demand_anti (hp : ∀ i, 0 < k i) (he : 0 < E)
    {n : ℝ} (hm : 0 < m) (hle : m ≤ n) : demand k n E ≤ demand k m E := by
  have hn := hm.trans_le hle
  have ha := hp 0
  have hb := hp 1
  have hc := hp 2
  have hd := hp 3
  have hf := hp 4
  have hj := hp 7
  have ratio (a : ℝ) (h : 0 < a) : m/(a+m) ≤ n/(a+n) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hle h.le]
  have scale (v : ℝ) : v*timeCost k v =
      v/k 4+(v+k 1*(v/(k 0+v)))*(k 3+k 4+v)/(k 2*k 4) := by
    unfold timeCost
    ring
  have mono : m*timeCost k m ≤ n*timeCost k n := by
    rw [scale,scale]
    exact add_le_add (div_le_div_of_nonneg_right hle hf.le)
      (div_le_div_of_nonneg_right (mul_le_mul
        (add_le_add hle (mul_le_mul_of_nonneg_left (ratio _ ha) hb.le))
        (add_le_add le_rfl hle) (by positivity) (by positivity)) (by positivity))
  have repr (v : ℝ) (hv : 0 < v) :
      demand k v E = E/(v/(k 7+v)+v*timeCost k v) := by
    have := time_pos hp hv
    unfold demand
    field_simp
  rw [repr n hn,repr m hm]
  have := time_pos hp hm
  exact div_le_div_of_nonneg_left he.le (by positivity) (add_le_add (ratio _ hj) mono)

theorem sample_reserve {I a : ℝ} (hi : 0 < I) (ha : 0 < a) (hm : 1/1000 ≤ m) :
    let k := Chemical.sample I a
    ∃ x, Growth.PositiveSteady k m 1 35 x ∧ envzCons x = ![1,35] ∧ Chemical.Stable k m 1 35 x := by
  let k := Chemical.sample I a
  have h : Order k := ⟨Chemical.sample_order hi ha,by norm_num [k,Chemical.sample]⟩
  have h0 : (0:ℝ) < 1/1000 := by norm_num
  have h1 : demand k (1/1000) 1 < 26 := by norm_num [k,Chemical.sample,demand,timeCost]
  have h2 := demand_anti h.pos one_pos h0 hm
  apply growth_reserve h (h0.trans_le hm) one_pos (by norm_num)
  rw [show G k = 15/11 by norm_num [k,Chemical.sample,G,threshold,delta,max_def],
    show k 5 = 1 by rfl]
  linarith

#print axioms growth_reserve
#print axioms demand_anti
#print axioms sample_reserve
end
end GlobalEnvZ.Regulator
