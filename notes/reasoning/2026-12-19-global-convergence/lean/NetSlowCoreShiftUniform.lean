import NetSlowCoreShiftLoss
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



structure RegularBounds (k : Nine.Rates) (m T B : ℝ) (v : Species) : Prop where
  inv : 1 ≤ T*(k 8*v 0)
  oi : 1 ≤ T*k 10
  c1 : k 1/k 0/k 2 ≤ T
  c2 : k 1/k 0*(k 3/k 2)/k 4 ≤ T
  a : k 8*v 0+k 9+k 10+2*m ≤ T*(k 8*v 0)
  b1 : 1/T ≤ k 1/k 0
  b2 : 1/T ≤ k 1/k 0*(k 3/k 2)
  b3 : 1/T ≤ (k 9+k 10)/B/k 8

set_option maxHeartbeats 2000000 in
theorem regular_uniform (t1 : 1 ≤ T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k : Nine.Rates} {m E R B : ℝ} {v : Species} {S : Set Species},
      (∀ i, 0 < k i) → 0 ≤ m → Core k m E R S →
      Growth.PositiveSteady k m E R v → v ∈ S → RegularBounds k m T (B*v 0) v →
      (∀ u ∈ S, SafeRange v u B ∧ k 8*u 6 ≤ T*(k 8*v 0)) →
      speed k E R < δ → S.Subsingleton := by
  have pt := zero_lt_one.trans_le t1
  let e := 1/(2*T*(1+T+T^2))
  have pe : 0 < e := by unfold e; positivity
  have cost : e*(1+T+T^2) = 1/T/2 := by unfold e; field_simp
  have lim : 1/T ≤ 1 := (div_le_iff₀ pt).mpr (by linarith)
  have em : e ≤ 1/T := by
    linarith only [cost,mul_pos pe pt,mul_pos pe (sq_pos_of_pos pt),pe]
  let L := (26*T)^2/(e/2)
  have pl : 0 < L := by unfold L; positivity
  refine ⟨Real.sqrt (e/2/2/(L*212)),by positivity,?_⟩
  intro k m E R B v S hk hm hs hp hv h test slow
  have sp := speed_pos (k := k) (E := E) (R := R) hk
  have tv := hs.totals v hv
  have he : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun tv 0
  have hr : v 4+v 5+v 6+v 7 = R := congrFun tv 1
  have n := hp.1
  have pos := sp (by linarith only [he,n 0,n 1,n 2,n 3,n 5,n 7])
    (by linarith only [hr,n 4,n 5,n 6,n 7])
  have sl : L*212*(speed k E R)^2 < e/2/2 := by
    rw [mul_comm,← lt_div_iff₀ (by positivity : 0 < L*212)]
    exact (Real.lt_sqrt pos.le).mp slow
  let ε := e/(k 8*v 0)
  have pa := mul_pos (hk 8) (n 0)
  have ep : 0 < ε := div_pos pe pa
  have eq : ε*(k 8*v 0) = e := div_mul_cancel₀ _ pa.ne'
  have et : ε ≤ T := by
    apply le_of_mul_le_mul_right _ pa
    exact eq.le.trans (em.trans (lim.trans h.inv))
  apply regular_core (B := B*v 0) (ε := ε) (l := v 0/3) hk hm
    ⟨hs.nonneg v hv,tv⟩ (funext hp.2) hs (by have := n 0; positivity)
    (by linarith) pl sl
  intro u hu
  obtain ⟨box,y⟩ := test u hu
  refine ⟨box.2.2,?_,?_⟩
  · rw [show L*(e/2) = (26*T)^2 from div_mul_cancel₀ _ (half_pos pe).ne']
    exact regular_work_bound hk (n 0) box h.inv h.oi h.c1 h.c2 ep.le et
  · exact regular_loss_bound hk hm pe ep.le eq (n 0).le (hs.nonneg u hu 6) y h.a
      (by linarith only [cost,lim]) (em.trans h.b1) (em.trans h.b2)
      (by linarith only [cost,h.b3,one_div_pos.mpr pt])

#print axioms regular_uniform

end
end GlobalEnvZ.Crossing.Net.SlowCore
