import ResidenceTwinRates
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

theorem twin_pools (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    {G : ℝ} (hg : 0 ≤ G)
    (meas : (9+4*G)*E ≤ min (x 6+x 7) (R-(x 6+x 7)))
    (test : twinTest k G (x 6+x 7)) : Cut.ClassGlobal k m E R := by
  have ht : x 4+x 5+x 6+x 7 = R := congrFun tx 1
  have t : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun tx 0
  obtain ⟨y,r⟩ := le_min_iff.mp meas
  apply twin_rates hk hm he hx tx hg _ (le_add_of_nonneg_right (hx.1 7).le) test
  apply le_min <;> linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 5,hx.1 7]

theorem twin_thirteen (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    (meas : 13*E ≤ min (x 6+x 7) (R-(x 6+x 7)))
    (comp : k 2*k 4 ≤ k 1*(k 3+k 4)) (exit : k 7 ≤ 2*k 9+k 10) :
    Cut.ClassGlobal k m E R := by
  apply twin_pools hk hm he hx tx (G := 1) zero_le_one (by norm_num; exact le_min_iff.mp meas)
  left
  refine ⟨(div_le_one (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))).mpr comp,?_⟩
  have c := hk 2
  have d := hk 3
  have f := hk 4
  have j := hk 7
  apply le_trans (b := k 7) _ (by linarith only [exit])
  rw [ceiling,div_le_iff₀ (by positivity)]
  linarith only [mul_pos j (mul_pos (add_pos (add_pos c d) f) j)]

theorem twin_load (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    {G : ℝ} (hg : 0 ≤ G) (meas : 4*((2+G)*E) ≤ min (x 4) (x 6))
    (comp : Sensor.ratio k ≤ G)
    (exit : m*(x 6+E) ≤ (k 9+(G-Sensor.ratio k)*(k 9+k 10))*E) :
    Cut.ClassGlobal k m E R := by
  obtain ⟨l⟩ := equilibrium_potential k m E R x hk hm hx tx (by
    change Sensor.ratio k*E ≤ x 6
    linarith only [mul_le_mul_of_nonneg_right comp he.le,he,mul_nonneg hg he.le,
      (le_min_iff.mp meas).2])
  apply twin_bound hk hm he hx tx l hg _ meas
  have a : l.a ≤ Sensor.ratio k := (l.bounds (hk 10).le).2.1
  have b : l.rate ≤ k 9+(G-Sensor.ratio k)*(k 9+k 10) := by
    apply le_of_mul_le_mul_right _ he
    rw [potential_rate k m E R x hk hx l tx]
    apply le_trans _ exit
    apply mul_le_mul_of_nonneg_left _ hm
    unfold Potential.W
    linarith only [(l.range (hk 10).le (le_add_of_nonneg_left (hk 9).le)
      x (fun i => (hx.1 i).le) tx).1]
  suffices l.extra ≤ G-Sensor.ratio k by linarith only [this,a]
  apply max_le (sub_nonneg.mpr comp)
  change (k 10+l.rate)/(k 9+k 10)-1 ≤ _
  rw [sub_le_iff_le_add,div_le_iff₀ (add_pos (hk 9) (hk 10))]
  linarith only [b]

#print axioms twin_pools
#print axioms twin_thirteen
#print axioms twin_load
end
end GlobalEnvZ.Residence
