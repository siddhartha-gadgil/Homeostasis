import NetSlowCoreDampedExclude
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



set_option maxHeartbeats 2200000 in
theorem damped_box (hk : ∀ i, 0 < k i) (w : ExchangeWindow k P) (o : k 10 ≤ P)
    (pt : P ≤ T) (two : 2 ≤ T) (hm : m ∈ Icc (0:ℝ) 1)
    (pd : d ∈ Icc (0:ℝ) 1) (pm : 0 < M) (mass : M ≤ T*a)
    (clip : p = min 2 (a/M)) (sp : s = p/k 10) (rd : r = d/(k 9+k 10))
    (ll : l ≤ (1/T)^3) :
    dampShape k m s p r ∈ Icc (0 : DampShape) (fun _ => T^3) ∧
    ∀ i : Fin 9, 2 ≤ i → i ≤ 6 → l ≤ dampShape k m s p r i := by
  have ht := w.unit.trans pt
  have t := zero_lt_one.trans_le ht
  have inv : 1/T ≤ 1 := (div_le_iff₀ t).mpr (by linarith)
  have ip : 0 < 1/T := by positivity
  have il : (1/T)^3 ≤ (1/T)^2 := pow_le_pow_of_le_one ip.le inv (by decide)
  have i2 : (1/T)^2 ≤ 1/T := by nlinarith
  have t2 : T ≤ T^2 := by nlinarith
  have t3 : T^2 ≤ T^3 := pow_le_pow_right₀ ht (by decide)
  have upper {x y : ℝ} (py : 0 < y) (h : x ≤ P*y) : x/y ≤ T :=
    (div_le_iff₀ py).mpr (h.trans (mul_le_mul_of_nonneg_right pt py.le))
  have lower {x y : ℝ} (py : 0 < y) (px : 0 < x) (h : y ≤ P*x) : 1/T ≤ x/y := by
    rw [div_le_div_iff₀ t py]
    linarith only [h,mul_le_mul_of_nonneg_right pt px.le]
  have a0 := upper (hk 0) w.a
  have c := upper (hk 2) w.c
  have f := upper (hk 4) w.fi
  have b := upper (hk 0) w.ba
  have g := upper (hk 2) w.dc
  have po := upper (hk 10) w.oi
  have lb := lower (hk 0) (hk 1) w.ab
  have lg := lower (hk 2) (hk 3) w.cd
  have lf := lower (hk 4) zero_lt_one (by simpa using w.f)
  have lo := lower (hk 10) zero_lt_one (by simpa using o)
  have lp : 1/T ≤ p := by
    rw [clip]
    exact le_min (by linarith) ((div_le_div_iff₀ t pm).mpr (by linarith only [mass]))
  have up : p ≤ T := by rw [clip]; exact (min_le_left _ _).trans two
  have bo := ip.trans_le lb
  have go := ip.trans_le lg
  have fo := ip.trans_le lf
  have p0 := ip.trans_le lp
  have ls : (1/T)^2 ≤ s := by
    rw [sp,div_eq_mul_one_div p,pow_two]
    exact mul_le_mul lp lo ip.le p0.le
  have us : s ≤ T^2 := by
    rw [sp,div_eq_mul_one_div p,pow_two]
    exact mul_le_mul up po (one_div_pos.mpr (hk 10)).le t.le
  have ur : r ≤ T := by
    rw [rd]
    apply upper (add_pos (hk 9) (hk 10))
    linarith only [pd.2,w.oi,mul_pos (zero_lt_one.trans_le w.unit) (hk 9)]
  have nr : 0 ≤ r := rd.symm ▸ div_nonneg pd.1 (add_pos (hk 9) (hk 10)).le
  have lbg : (1/T)^2 ≤ k 1/k 0*(k 3/k 2) := by
    rw [pow_two]; exact mul_le_mul lb lg ip.le bo.le
  have ubg : k 1/k 0*(k 3/k 2) ≤ T^2 := by
    rw [pow_two]; exact mul_le_mul b g go.le t.le
  have ubc : k 1/k 0/k 2 ≤ T^2 := by
    rw [div_eq_mul_one_div (k 1/k 0),pow_two]
    exact mul_le_mul b c (one_div_pos.mpr (hk 2)).le t.le
  have ubf : k 1/k 0*(k 3/k 2)/k 4 ≤ T^3 := by
    rw [div_eq_mul_one_div _ (k 4),pow_succ]
    exact mul_le_mul ubg f fo.le (sq_nonneg _)
  have lbf : (1/T)^3 ≤ k 1/k 0*(k 3/k 2)/k 4 := by
    rw [div_eq_mul_one_div _ (k 4),pow_succ]
    exact mul_le_mul lbg lf ip.le (mul_pos bo go).le
  have h0 := hk 0
  have h2 := hk 2
  have h4 := hk 4
  rw [one_div] at a0
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    fin_cases i <;> simp [dampShape] <;> first | positivity | exact hm.1 | exact (sq_nonneg _).trans ls
  · intro i
    fin_cases i <;> simp [dampShape] <;> linarith only [a0,ubc,ubf,b,ubg,us,up,hm.2,ur,ht,t2,t3]
  intro i h j
  fin_cases i <;> first | contradiction | simp [dampShape]; linarith only [ll,lbf,lb,lbg,ls,lp,il,i2]

#print axioms damped_box

end
end GlobalEnvZ.Crossing.Net.SlowCore
