import NetSlowCoreAxisFloorOutput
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



set_option maxHeartbeats 3600000 in
theorem floor_uniform (pp : 1 ≤ P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {k : Nine.Rates} {m E R : ℝ} {v : Species},
      (∀ i, 0 < k i) → ExchangeWindow k P → k 10 ≤ P →
      0 < E → 0 < R → 0 ≤ m → Growth.PositiveSteady k m E R v → envzCons v = ![E,R] →
      k 8*E < ε*(k 9+k 10) → k 8*v 6 < ε*(k 9+k 10) → Cut.ClassGlobal k m E R := by
  obtain ⟨δ,pδ,slow⟩ := positive_uniform pp
  obtain ⟨a,pa,reg⟩ := scarce_regulator pp
  have p := zero_lt_one.trans_le pp
  have ps : 0 < drainSpan P := by unfold drainSpan; positivity
  let d := min (δ/4) (1/drainSpan P)
  have pd : 0 < d := lt_min (by positivity) (by positivity)
  have sm : d*drainSpan P ≤ 1 := (le_div_iff₀ ps).mp (min_le_right _ _)
  let B := P*(P+P^2)*P^2
  have pb : 0 < B := by unfold B; positivity
  have pc : 0 < centerLimit P := by unfold centerLimit centerSlope; positivity
  let G := 8*(P+d+centerLimit P)
  have pg : 0 < G := by unfold G; positivity
  let ε := min (a/8) (min (1/(16*B)) (min (d/(2*centerLimit P)) (d/G)))
  have pe : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have e1 : ε ≤ a/8 := min_le_left _ _
  have e2 : ε*(16*B) ≤ 1 := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans (min_le_left _ _))
  have h : ε ≤ min (d/(2*centerLimit P)) (d/G) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have e3 : ε*(2*centerLimit P) ≤ d := (le_div_iff₀ (by positivity)).mp (h.trans (min_le_left _ _))
  have e4 : ε*G ≤ d := (le_div_iff₀ pg).mp (h.trans (min_le_right _ _))
  refine ⟨ε,pe,?_⟩
  intro k m E R v hk w o he hr hm hp tp dose out
  have l := add_pos (hk 9) (hk 10)
  have y := Growth.Y_pos hk
  have k8 := hk 8
  have n := hp.1
  have low : 16*v 6 ≤ Growth.Y k := by
    have f : k 9+k 10 ≤ B*(k 8*Growth.Y k) := setpoint_reverse hk w o
    apply le_of_mul_le_mul_left _ k8
    linarith only [out,mul_le_mul_of_nonneg_left f pe.le,
      mul_le_mul_of_nonneg_right e2 (mul_pos k8 y).le]
  rcases hm.eq_or_lt with e|pm
  · subst m
    rw [closed_setpoint hk hp] at low
    linarith only [low,y]
  by_contra bad
  have r : a*(k 9+k 10) ≤ k 8*R := le_of_not_gt fun h => bad ((reg hk w o he hr h).2 m pm)
  have free : E+R ≤ 4*v 4 := by
    have t : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun tp 0
    have z : v 4+v 5+v 6+v 7 = R := congrFun tp 1
    apply le_of_mul_le_mul_left _ k8
    linarith only [mul_pos pe l,r,out,dose,mul_le_mul_of_nonneg_right e1 l.le,
      congrArg (fun x => k 8*x) z,congrArg (fun x => k 8*x) t,
      mul_pos k8 (n 0),mul_pos k8 (n 1),mul_pos k8 (n 2),mul_pos k8 (n 3)]
  have f : 4*d ≤ speed k E R := by
    have s : δ ≤ speed k E R := le_of_not_gt fun h => bad (slow hk w o he hr pm h)
    linarith only [s,show d ≤ δ/4 from min_le_left _ _]
  have hd := drain_window hk w pd sm (show 2*d ≤ k 7 by
    linarith only [pd,f.trans (min_le_left _ _)])
  have c := center_failure hk hm he hr w o bad
  have m0 : 2*m ≤ d := by
    apply le_of_mul_le_mul_right _ l
    linarith only [c,mul_lt_mul_of_pos_right dose pc,mul_le_mul_of_nonneg_right e3 l.le]
  have b := floor_output hk hm he hp tp (floor_flux hk hm hd hp tp low free f m0) c
  have g : 8*(k 10+m+centerLimit P) ≤ G := by unfold G; linarith only [o,m0,hm]
  linarith only [b,mul_le_mul_of_nonneg_right g (mul_pos k8 (n 6)).le,
    mul_lt_mul_of_pos_right out pg,mul_le_mul_of_nonneg_right e4 l.le]

#print axioms floor_uniform

end
end GlobalEnvZ.Crossing.Net.SlowCore
