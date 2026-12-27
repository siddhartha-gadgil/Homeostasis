import RadiiLink
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d : ℝ} {x p : Species} {S : Set Species}

theorem guarded (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E)
    (ab : 35*E ≤ R) (a : k 0 ≤ m/10) (b : k 1 ≤ 21/100*m)
    (rate : serial k m ≤ 9/5*m) (hp : Growth.PositiveSteady k m E R p)
    (guard : Safe k m (min (k 10/m) (201/20)) (k 8*p 6)) : Robust.good (k,m,E,R) := by
  have hr : 0 < R := lt_of_lt_of_le (by positivity) ab
  have margin : 2*(k 0*(k 0+k 1)+k 1*(223/100*m)) ≤ m^2 := by
    have l := mul_le_mul a (add_le_add a b) (add_pos (hk 0) (hk 1)).le (by positivity)
    linarith only [l,mul_le_mul_of_nonneg_right b hm.le,sq_pos_of_pos hm]
  rcases le_total (223/100) (k 10/m) with fast|slow
  · have s := serial_frame hk hm (le_min fast (by norm_num : (223:ℝ)/100 ≤ 201/20))
      (min_le_left _ _) margin
    apply Robust.good_of_isolated (show Robust.valid (k,m,E,R) from ⟨hk,hm,he,hr⟩)
    intro S h x hx y hy
    have core := Area.of_core h ⟨x,hx⟩
    have pf := div_pos (delivery_pos hk hm) hm
    have don := donor hk hm (f := delivery k m/m) (div_mul_cancel₀ _ hm.ne').ge hp
    have eq := Shift.singleton s core hp guard (fun z hz =>
      link pf he (min_le_right _ _) (serial_bound hk hm rate) (hp.1 3).le
        (core.nn z hz 4) don (retained hk hm he ab rate core hz) (div_pos hm (hk 7)).le)
    exact (eq x hx).trans (eq y hy).symm
  have po : k 7*k 10/(k 7+m) ≤ k 10 := by
    rw [div_le_iff₀ (add_pos (hk 7) hm)]
    linarith only [mul_pos (hk 10) hm]
  rcases le_total (firstRate k m) (k 10+m) with h|h
  · have u : firstRate k m ≤ 223/100*m :=
      max_le (by change serial k m ≤ _; linarith only [rate,hm]) (po.trans ((div_le_iff₀ hm).mp slow))
    apply cancellation hk hm h _ he hr
    linarith only [margin,mul_le_mul_of_nonneg_left u (hk 1).le]
  have g : firstRate k m ≤ 9/5*m := by
    change max (serial k m) _ ≤ _
    apply max_le rate
    change k 10+m ≤ max (serial k m) _ at h
    rcases le_max_iff.mp h with h|h <;> linarith only [po,h,hm,rate]
  apply all_totals hk hm _ he hr
  rw [show secondRate k m = firstRate k m-m from max_eq_right (by linarith)]
  have x := mul_le_mul_of_nonneg_left g (hk 0).le
  have y := mul_le_mul_of_nonneg_left g (hk 1).le
  linarith only [x,y,mul_le_mul_of_nonneg_right a hm.le,mul_le_mul_of_nonneg_right b hm.le,sq_pos_of_pos hm]

theorem pathway (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E)
    (ab : 35*E ≤ R) (a : k 0 ≤ m/10) (b : k 1 ≤ 21/100*m)
    (rate : serial k m ≤ 9/5*m) (o : k 10 ≤ 10*m) : Robust.good (k,m,E,R) := by
  obtain ⟨p,hp,_⟩ := Growth.unique_equilibrium hk hm he (lt_of_lt_of_le (by positivity) ab)
  apply guarded hk hm he ab a b rate hp
  rw [min_eq_left ((div_le_iff₀ hm).mpr (by linarith))]
  exact automatic hk hm _

theorem one_slow (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E)
    (ab : 35*E ≤ R) (a : k 0 ≤ m/10) (b : k 1 ≤ 21/100*m)
    (rate : min (min (k 2) (k 4)) (k 7) ≤ 9/5*m)
    (o : k 10 ≤ 10*m) : Robust.good (k,m,E,R) :=
  pathway hk hm he ab a b ((serial_le hk hm).trans
    ((min_le_min (delivery_le hk hm) le_rfl).trans rate)) o

theorem combined (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (c : k 2 ≤ 6*m) (f : k 4 ≤ 6*m) (j : k 7 ≤ 6*m) : serial k m ≤ 9/5*m := by
  have pc := hk 2
  have pf := hk 4
  have pj := hk 7
  have pd := hk 3
  have pu := delivery_pos hk hm
  have u : delivery k m ≤ 3*m := by
    rw [delivery,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right c pf.le,mul_le_mul_of_nonneg_left f pc.le,
      mul_pos hm pd,sq_pos_of_pos hm]
  rw [serial,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right u pj.le,mul_le_mul_of_nonneg_left j pu.le,
    mul_le_mul_of_nonneg_right u hm.le,mul_le_mul_of_nonneg_right j hm.le]

#print axioms guarded
#print axioms pathway
#print axioms one_slow
#print axioms combined
end
end GlobalEnvZ.Width.Radii
