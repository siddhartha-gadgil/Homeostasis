import RadiiUpstream
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d : ℝ} {x p : Species} {S : Set Species}

theorem input_all (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (a : k 0 ≤ m/10) (b : k 1 ≤ 21/100*m)
    (w : inputRate k m ≤ 42/100*m) : Robust.good (k,m,E,R) := by
  have l := mul_le_mul a (add_le_add a b) (add_pos (hk 0) (hk 1)).le (by positivity)
  have u := mul_le_mul b ((input_le hk hm).trans w) (delivery_pos hk hm).le (by positivity)
  have v := mul_le_mul (add_le_add a (le_refl m)) w (input_pos hk hm).le (by positivity)
  apply upstream hk hm he hr
  rcases max_choice (k 1*delivery k m) ((k 0+m)*inputRate k m) with e|e <;> rw [e] <;>
    linarith only [l,u,v,sq_pos_of_pos hm]

theorem input_excess (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E)
    (ab : 35*E ≤ R) (a : k 0 ≤ m/10) (b : k 1 ≤ 21/100*m)
    (lo : 1/5*m ≤ k 1) (w : inputRate k m ≤ 9/5*m) : Robust.good (k,m,E,R) := by
  have hr : 0 < R := lt_of_lt_of_le (by positivity) ab
  obtain ⟨p,hp,_⟩ := Growth.unique_equilibrium hk hm he hr
  have rate := (serial_le hk hm).trans ((min_le_left _ _).trans ((input_le hk hm).trans w))
  apply turnover hk hm he ab a b rate hp
  obtain ⟨loss,adp⟩ := input_loss hk hm hp
  have t := add_pos (hp.1 0) (hp.1 7)
  linarith only [loss,adp,mul_le_mul_of_nonneg_right a t.le,
    mul_le_mul_of_nonneg_right lo (hp.1 1).le,mul_le_mul_of_nonneg_right w (hp.1 1).le,
    mul_pos hm t]

theorem readout (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (rate : serial k m ≤ 9/5*m) (ab : 35*E ≤ R)
    (hp : Growth.PositiveSteady k m E R p) :
    p 6+p 7 < 9/5*E ∧ 175*(p 6+p 7) < 9*R := by
  have sum : p 0+p 1+p 2+p 3+p 5+p 7 = E := congrFun (Critical.equilibrium_totals hm p hp.2) 0
  have he : 0 < E := by
    linarith only [sum,hp.1 0,hp.1 1,hp.1 2,hp.1 3,hp.1 5,hp.1 7]
  have u : p 6+p 7 < 9/5*E := by
    apply lt_of_mul_lt_mul_left _ hm.le
    linarith only [serial_flux hk hm hp,mul_pos (hk 10) (hp.1 7),mul_le_mul_of_nonneg_right rate he.le]
  exact ⟨u,by linarith only [u,ab]⟩

theorem association (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E)
    (ab : 35*E ≤ R) (a : k 0 ≤ m/10) (b : k 1 ≤ 21/100*m)
    (rate : serial k m ≤ 9/5*m) (bind : k 8*E ≤ 50/9*m) : Robust.good (k,m,E,R) := by
  obtain ⟨p,hp,_⟩ := Growth.unique_equilibrium hk hm he (lt_of_lt_of_le (by positivity) ab)
  apply turnover hk hm he ab a b rate hp
  apply (load_equiv hk hm hp).mpr
  have u : k 8*p 6 ≤ 10*m := by
    linarith only [mul_lt_mul_of_pos_left (readout hk hm rate ab hp).1 (hk 8),bind,mul_pos (hk 8) (hp.1 7)]
  linarith only [mul_le_mul_of_nonneg_left u (hk 10).le,mul_pos hm (hk 9),
    mul_pos hm (mul_pos (hk 8) (hp.1 6)),sq_pos_of_pos hm]

#print axioms input_all
#print axioms input_excess
#print axioms readout
#print axioms association
end
end GlobalEnvZ.Width.Radii
