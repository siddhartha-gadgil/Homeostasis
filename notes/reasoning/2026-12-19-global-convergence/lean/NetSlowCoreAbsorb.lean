import NetSlowCoreGain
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

def correctedLoss (k : Nine.Rates) (m ε : ℝ) (v u : Species) :=
  let z := u-v
  dissipation k v z+ε*(-k 10*(z 7)^2+k 8*v 0*(Cut.total z)^2+
    k 8*u 6*z 0*Cut.total z-(k 8*v 0+k 9+k 10+2*m)*Cut.total z*z 7)

theorem absorb_input {X j W : ℝ} (nx : 0 ≤ X) (pl : 0 < L)
    (nz : X = 0 → j ≠ 0) (bound : W^2 ≤ L*d*X)
    (slow : L*212*b^2 < d/2) :
    W*j+L*(212*b^2*X-j^2)-d*X < 0 := by
  apply lt_of_mul_lt_mul_left _ pl.le
  rcases nx.eq_or_lt with h|h
  · have t := sq_pos_of_ne_zero (nz h.symm)
    subst X
    nlinarith only [bound,sq_nonneg (W-L*j),mul_pos (sq_pos_of_pos pl) t]
  nlinarith only [bound,sq_nonneg (W-L*j),sq_nonneg (L*j),
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right slow h) pl]

set_option maxHeartbeats 1000000 in
theorem absorb (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hu : u ∈ pool E R)
    (hv : v ∈ pool E R) (eq : velocity k m E R v = 0) (ne : u ≠ v)
    (pl : 0 < L) (slow : L*212*(speed k E R)^2 < d/2)
    (bound : (workFactor k v (u-v)-ε*(u-v) 7)^2 ≤ L*d*deviation (u-v))
    (loss : d*deviation (u-v) ≤ correctedLoss k m ε v u) :
    budget k m E R ε L v u < 0 := by
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h8 := hk 8
  have nx : 0 ≤ deviation (u-v) := by unfold deviation; positivity
  have nz (e : deviation (u-v) = 0) : k 7*(u-v) 5 ≠ 0 :=
    mul_ne_zero (hk 7).ne' (fun l => ne (deviation_zero hu hv e l))
  have g := absorb_input nx pl nz bound slow
  have r := mul_le_mul_of_nonneg_left (demand_bound u v)
    (show 0 ≤ L*53*(speed k E R)^2 by positivity)
  have s : 0 ≤ 2*m*k 8*chain k (u-v) := by unfold chain; positivity
  unfold budget
  unfold correctedLoss at loss
  dsimp only at loss ⊢
  rw [twist_eq eq]
  linarith only [loss,g,r,s]

#print axioms absorb

theorem gain_global (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m)
    (hy : m = 0 → Growth.Y k < R) (hv : v ∈ pool E R) (eq : velocity k m E R v = 0)
    (pl : 0 < L) (slow : L*212*(speed k E R)^2 < d/2)
    (test : ∀ S, Core k m E R S → (m = 0 → ∀ z ∈ S, 0 < Critical.W k z) →
      ∀ u ∈ S, 0 < v 6+(u-v) 6 ∧ 0 < shifted v (u-v) ∧
        (workFactor k v (u-v)-ε*(u-v) 7)^2 ≤ L*d*deviation (u-v) ∧
        d*deviation (u-v) ≤ correctedLoss k m ε v u) :
    Cut.ClassGlobal k m E R := by
  apply storage_global hk he hr hm hy hv eq
  intro S hs hw
  refine ⟨ε,L,pl.le,?_⟩
  intro u hu
  obtain ⟨py,ps,bound,loss⟩ := test S hs hw u hu
  exact ⟨py,ps,fun ne => absorb hk hm ⟨hs.nonneg u hu,hs.totals u hu⟩ hv eq ne pl slow bound loss⟩

#print axioms gain_global

end
end GlobalEnvZ.Crossing.Net.SlowCore
