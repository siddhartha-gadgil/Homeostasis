import NetSlowCoreThinLag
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
theorem local_available (hk : ∀ i, 0 < k i) (pm : 0 < m) (he : 0 < E)
    (w : ExchangeWindow k P) (o : k 10 ≤ P)
    (hs : Core k m E R S) (hu : u ∈ S) (hv : v ∈ S)
    (cap : ∀ z ∈ S, Cut.total z ≤ 3*Growth.Y k)
    (mob : ∀ z ∈ S, mobile z ≤ freeCost P*(m+k 7)*E)
    (pg : 0 < G) (gz : G*freeCost P ≤ 1)
    (exit : k 6+k 7+m ≤ G/16) (small : k 5*E ≤ G/64)
    (loss : k 5*E*(2*P*freeCost P) ≤ G)
    (margin : k 5*E*(1+3*P^5*delayLimit P) ≤ G/32)
    (lo : k 5*u 4 ≤ G/64) :
    k 5*v 4 ≤ 3*G := by
  have p := zero_lt_one.trans_le w.unit
  have pc : 0 < freeCost P := by unfold freeCost spanCost carry; positivity
  have pe := add_pos_of_nonneg_of_pos pm.le (hk 7)
  have pk := mul_pos (hk 5) he
  have hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z := fun e => False.elim (pm.ne' e)
  obtain ⟨b,g,d,pb,pg',pd,hd,hg,hb,dl⟩ := lag_window hk w
  have be : Critical.β k*(k 9+k 10) = k 10 :=
    div_mul_cancel₀ _ (add_pos (hk 9) (hk 10)).ne'
  have one : Critical.β k ≤ 1 := by
    apply le_of_mul_le_mul_right _ (add_pos (hk 9) (hk 10))
    linarith only [be,hk 9]
  have y (z) (hz : z ∈ S) : Critical.β k*k 8*Cut.total z ≤ 3*P^5 := by
    linarith only [drift_ceiling hk w o,mul_le_mul_of_nonneg_left (cap z hz)
      (Critical.coeff hk).2.2.2.le]
  have split := weighted_split hk pm.le he hs hw pb pg' pd (Critical.coeff hk).2.2.1 one
    hd hg hb be y pg (mul_pos (mul_pos pc pe) he).le mob
    (by linarith only [mul_le_mul_of_nonneg_right gz (mul_pos pe he).le,mul_pos (hk 6) he])
    exit (by linarith only [small,pg])
    (by linarith only [mul_le_mul_of_nonneg_right loss pe.le,mul_pos pg (hk 6),
      mul_le_mul_of_nonneg_right o (mul_pos (mul_pos pk pc) pe).le])
    (by linarith only [margin,mul_le_mul_of_nonneg_left dl (mul_pos pk (pow_pos p 5)).le])
  rcases split with hi|low
  · have b := hi u hu
    rw [available_eq hs hu] at b
    have n := hs.nonneg u hu
    have e : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (hs.totals u hu) 0
    have a : u 5 ≤ E := by linarith only [e,n 0,n 1,n 2,n 3,n 7]
    linarith only [b,small,lo,mul_le_mul_of_nonneg_left a (hk 5).le]
  have a := low v hv
  rw [available_eq hs hv] at a
  linarith only [a,mul_nonneg (hk 5).le (hs.nonneg v hv 5)]

#print axioms local_available
end
end GlobalEnvZ.Crossing.Net.SlowCore
