import NetSlowCoreSupply
import NetSlowCoreExit
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

theorem local_pairs {C H : ℝ} (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hs : Core k m E R S) (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (ns : ¬ S.Subsingleton)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pβ : 0 < β) (one : β ≤ 1)
    (hd : k 0*d=1) (hg : k 2*g=k 1*d) (hb : k 4*b=k 3*g) (be : β*(k 9+k 10)=k 10)
    (cap : ∀ z ∈ S, k 8*Cut.total z ≤ H)
    (pc : 0 < C) (pG : 0 < G)
    (mob : ∀ y ∈ S, mobile y ≤ C*(m+k 7)*E)
    (free : (∀ y ∈ S, D*(m+k 7) ≤ k 5*y 4) → S.Subsingleton)
    (gz : G*C ≤ 1) (exit : k 6+k 7+m ≤ G/16) (small : k 5*E ≤ G/64)
    (loss : k 5*E*(2*k 10*C) ≤ G) (floor : D*(m+k 7) ≤ G/64)
    (margin : k 5*E*(1+H*(b+g+d)) ≤ G/32) :
    ∀ x ∈ S, ∀ y ∈ S, k 5*(x 4+y 3) ≤ 4*G := by
  have ph := add_pos_of_nonneg_of_pos hm (hk 7)
  have h := availability_split hk hm he hs hw pb pg pd pβ one hd hg hb be cap pG
    (mul_pos (mul_pos pc ph) he).le mob
    (by linarith only [mul_le_mul_of_nonneg_right gz (mul_pos ph he).le,mul_pos (hk 6) he])
    exit (by linarith only [small,pG])
    (by linarith only [mul_le_mul_of_nonneg_right loss ph.le,mul_pos pG (hk 6)])
    (by linarith only [margin])
  have mass (y : Species) (hy : y ∈ S) : y 3 ≤ E ∧ y 5 ≤ E := by
    have n := hs.nonneg y hy
    have l : y 0+y 1+y 2+y 3+y 5+y 7 = E := congrFun (hs.totals y hy) 0
    constructor <;> linarith only [n 0,n 1,n 2,n 3,n 5,n 7,l]
  rcases h with high|low
  · exfalso
    apply ns
    apply free
    intro y hy
    have a := high y hy
    rw [available_eq hs hy] at a
    linarith only [a,floor,small,mul_le_mul_of_nonneg_left (mass y hy).2 (hk 5).le]
  intro x hx y hy
  have a := low x hx
  rw [available_eq hs hx] at a
  linarith only [a,mul_nonneg (hk 5).le (hs.nonneg x hx 5),pG,small,
    mul_le_mul_of_nonneg_left (mass y hy).1 (hk 5).le]

#print axioms local_pairs
end
end GlobalEnvZ.Crossing.Net.SlowCore
