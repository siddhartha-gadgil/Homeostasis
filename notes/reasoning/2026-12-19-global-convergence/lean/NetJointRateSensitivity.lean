import NetJointRateProject
import NetJointRateSum
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace JointRate
open Coupled Coupled.Wide Profile Cube Dose

variable {c t m' E' R' L B : ℝ} {k' : Nine.Rates}

theorem project_near (hs : 0 < s) (hl : 1 ≤ L)
    (hp : Growth.PositiveSteady k m E R (ref s L B))
    (hc : 1 ≤ c) (ht : 0 ≤ t) (le : t ≤ 1/1000) (small : c^14 ≤ 1+t)
    (hk : ∀ j, Within c (k j) (k' j)) (hm : Within c m m')
    (hr : Within c R' R) (hx : Growth.PositiveSteady k' m' E' R' x) :
    ∃ y : Species, Growth.PositiveSteady k m (envzCons y 0) (envzCons y 1) y ∧
      ∀ j, Within (1+14*t) (y j) (x j) := by
  have pk := fun j => (hk j).left
  have lim := (show c ≤ 1+t from (le_self_pow₀ hc (by norm_num : (14:ℕ) ≠ 0)).trans small)
  have tx := Critical.equilibrium_totals hm.right _ hx.2
  have r : R' ≤ 11/10*R := hr.forward.trans (mul_le_mul_of_nonneg_right
    (by linarith) hr.right.le)
  have hu : 0 < U k m x := mul_pos (add_pos (pk 0) hm.left) (hx.1 0)
  have hv := reserve hs hl pk hm.left hp hx.1 tx r
  obtain ⟨a,b⟩ := trial_bound hc hk hm hx
  obtain ⟨d,hd,eq⟩ := correction hu (b.mono small) ht le hv
  have pe (j : Fin 8) : Within (1+t) (trial k m x j) (x j) :=
    ((a j).widen hc (by norm_num : (10:ℕ) ≤ 14)).mono small
  have u : ∀ j, Within (1+14*t) (project k m x d j) (x j) := projected ht le hd pe
  refine ⟨project k m x d,steady (fun j => (u j).left) (restore pk hm.left hx.1 eq) ?_,u⟩
  ext j
  fin_cases j <;> rfl

theorem sensitivity (hs : 0 < s) (hl : 1 ≤ L) (hb : 10 ≤ B)
    (hp : Growth.PositiveSteady k m E R (ref s L B))
    (hc : 1 ≤ c) (ht : 0 ≤ t) (le : t ≤ 1/1000) (small : c^14 ≤ 1+t)
    (hk : ∀ j, Within c (k j) (k' j)) (hm : Within c m m')
    (he : Within c E' E) (hr : Within c R' R) (hx : Growth.PositiveSteady k' m' E' R' x) :
    ∀ j, |x j / ref s L B j-1| ≤ 30*(17*t) := by
  obtain ⟨y,hy,u⟩ := project_near hs hl hp hc ht le small hk hm hr hx
  have lim : c ≤ 1+t := (le_self_pow₀ hc (by norm_num : (14:ℕ) ≠ 0)).trans small
  have h := totals ht le u (Critical.equilibrium_totals hm.right _ hx.2)
    (he.mono lim) (hr.mono lim)
  have q := Dose.sensitivity hs hl hb (fun j => (hk j).left) hm.left
    (by positivity) (by linarith) hp hy h
  exact fun j => back ht le (hp.1 j) (q j) (u j)

#print axioms project_near
#print axioms sensitivity
end JointRate
end
end GlobalEnvZ.Crossing.Net
