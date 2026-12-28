import NetSlowCoreAxisRelayCore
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



def relayMargin (k : Nine.Rates) (m p a r : ℝ) :=
  let l := k 6+m+k 5*p+k 5*r
  l*m+k 7*(m+k 5*p)-(l*k 10+k 7*(k 5*r*relayCost k+k 10))*a

theorem relay_global (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (hy : m = 0 → Growth.Y k < R)
    (w : ExchangeWindow k P) (o : k 10 ≤ P)
    (small : k 8*(E+v 6*axisCost P) ≤ a*(k 9+k 10+m)) (ha : a < 1)
    (left : 0 < relayMargin k m (v 3) a 0)
    (right : 0 < relayMargin k m (v 3) a R) : Cut.ClassGlobal k m E R := by
  have test (r : ℝ) (h : r ∈ Set.Icc (0 : ℝ) R) : 0 < relayMargin k m (v 3) a r := by
    have eq : R*relayMargin k m (v 3) a r =
        (R-r)*relayMargin k m (v 3) a 0 + r*relayMargin k m (v 3) a R := by
      unfold relayMargin
      ring
    apply pos_of_mul_pos_right _ hr.le
    rw [eq]
    rcases h.1.eq_or_lt with e|p
    · rw [← e,sub_zero,zero_mul,add_zero]
      exact mul_pos hr left
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h.2) left.le) (mul_pos p right)
  apply Cut.class_global hk he hr hm hy
  intro S hs _
  have eq (u) (hu : u ∈ S) := relay_core hk hm hs hp tp w o small ha
    (C := relayCost k) (fun _ bu bh _ hi => relay_gain hk hm hs hp hi bu bh)
    (fun r h => sub_pos.mp (test r h)) hu
  exact fun u hu z hz => (eq u hu).trans (eq z hz).symm

#print axioms relay_global

end
end GlobalEnvZ.Crossing.Net.SlowCore
