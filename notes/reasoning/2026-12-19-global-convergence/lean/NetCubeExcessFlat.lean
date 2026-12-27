import NetCubeExcessFast
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Cube
open Coupled Coupled.Wide Profile

namespace Excess

namespace Flat

def form (p : Species) (b : Weights) (e j f l d r y X Y U C H : ℝ) :=
    j*(1+p 4/p 5)*C^2+(e*(1+p 6/p 7)-e^2/2)*H^2
    - j/p 3*(r*C*(-U-C)) - e/p 0*(y*H*(X-H))
    - b.x*X*((p 0+(1-l)*p 7)/p 1*(Y-X)+l*H-X)
    - b.y*Y*((f+1)*(p 2/p 1*(X-Y)+d*(U-Y)))
    - b.u*U*((f+1)*(Y-U))

def valid (p : Species) (b : Weights) (e j f l d r y : ℝ) :=
  ∀ X Y U C H, 0 ≤ form p b e j f l d r y X Y U C H

def check (p : Species) (b : Weights) (e j f l d r y : ℝ) :=
  let G := (p 0+(1-l)*p 7)/p 1
  Pivots (e*(1+p 6/p 7)-e^2/2+e/p 0*y) (b.x*(1+G))
    (j*(1+p 4/p 5)+j/p 3*r) (b.u*(f+1))
    (b.y*((f+1)*(p 2/p 1+d))) (b.x*l+e/p 0*y)
    (b.x*G+b.y*(f+1)*(p 2/p 1)) (0:ℝ)
    (-(j/p 3*r)) (b.y*(f+1)*d+b.u*(f+1))

theorem verified {b : Weights} {e j f l d r y : ℝ} (h : check p b e j f l d r y) :
    valid p b e j f l d r y := by
  intro X Y U C H
  unfold form
  linarith only [five h X Y U C H]

def test (p : Species) (R e : ℝ) (b : Weights) :=
  ∀ o ∈ ({0,2*e} : Set ℝ), ∀ l ∈ ({0,1} : Set ℝ), ∀ d ∈ ({0,1} : Set ℝ),
    ∀ z ∈ ({(0,0),(R,0),(0,R)} : Set (ℝ × ℝ)),
      check p b e (delivery p o) (Profile.supply p o) l d z.1 z.2

def safe (p : Species) (b : Weights) (e j f l d r y : ℝ) :=
  let G := (p 0+(1-l)*p 7)/p 1
  Pivots (e*(1+p 6/p 7)-e^2/2+e/p 0*y) (b.x*(1+G))
    (j*(1+p 4/p 5)+j/p 3*r) (b.u*(f+1))
    (b.y*((f+1)*(p 2/p 1+d))-1) (b.x*l+e/p 0*y)
    (b.x*G+b.y*(f+1)*(p 2/p 1)) (0:ℝ)
    (-(j/p 3*r)) (b.y*(f+1)*d+b.u*(f+1))



set_option maxHeartbeats 650000 in
theorem open_check (p : Species) (hp : ∀ i, 0 < p i) (b : Weights) (e o l d u v : ℝ)
    (h : safe p b e (delivery p o) (Profile.supply p o) l d (u*amount p) (v*amount p)) :
    ∀ᶠ z in 𝓝 p, check z b e (delivery z o) (Profile.supply z o) l d (u*amount z) (v*amount z) := by
  have p0 := hp 0
  have p1 := hp 1
  have p2 := hp 2
  have p3 := hp 3
  have p5 := hp 5
  have p7 := hp 7
  have hj : ContinuousAt (fun q : Species => delivery q o) p := by
    unfold delivery; fun_prop (disch := positivity)
  have hf : ContinuousAt (fun q : Species => Profile.supply q o) p := by
    unfold Profile.supply; fun_prop (disch := positivity)
  have ha : ContinuousAt amount p := by unfold amount; fun_prop
  have h0 : ContinuousAt (fun q : Species => e/q 0) p :=
    continuousAt_const.div (continuous_apply _).continuousAt p0.ne'
  have h3 : ContinuousAt (fun q : Species => delivery q o/q 3) p :=
    hj.div
      (continuous_apply _).continuousAt p3.ne'
  unfold check
  dsimp only
  apply open_pivots
  all_goals first | exact h | fun_prop (disch := positivity)

set_option maxHeartbeats 5500000 in
theorem margin :
    ∀ o ∈ ({0,2*40} : Set ℝ), ∀ l ∈ ({0,1} : Set ℝ), ∀ d ∈ ({0,1} : Set ℝ),
    ∀ z ∈ ({(0,0),(1,0),(0,1)} : Set (ℝ × ℝ)),
      safe sample Profile.weights 40 (delivery sample o) (Profile.supply sample o) l d
        (z.1*amount sample) (z.2*amount sample) := by
  intro o ho l hl d hd z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ho hl hd hz
  rcases ho with rfl|rfl <;> rcases hl with rfl|rfl <;> rcases hd with rfl|rfl <;>
    rcases hz with rfl|rfl|rfl <;>
    norm_num [safe,Pivots,delivery,Profile.supply,sample,Profile.weights,amount]

#print axioms open_check
#print axioms margin

theorem nearby : ∀ᶠ p in 𝓝 sample, test p (amount p) 40 Profile.weights := by
  have hp : ∀ j, 0 < sample j := by intro j; fin_cases j <;> norm_num [sample]
  have h : ∀ᶠ p in 𝓝 sample,
      ∀ o ∈ ({0,2*40} : Set ℝ), ∀ l ∈ ({0,1} : Set ℝ), ∀ d ∈ ({0,1} : Set ℝ),
      ∀ z ∈ ({(0,0),(1,0),(0,1)} : Set (ℝ × ℝ)),
        check p Profile.weights 40 (delivery p o) (Profile.supply p o) l d
          (z.1*amount p) (z.2*amount p) := by
    apply (eventually_all_finite (by simp)).mpr
    intro o ho
    apply (eventually_all_finite (by simp)).mpr
    intro l hl
    apply (eventually_all_finite (by simp)).mpr
    intro d hd
    apply (eventually_all_finite (by simp)).mpr
    intro z hz
    exact open_check sample hp Profile.weights 40 o l d z.1 z.2 (margin o ho l hl d hd z hz)
  filter_upwards [h] with p ht
  intro o ho l hl d hd z hz
  specialize ht o ho l hl d hd
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl|rfl
  · simpa using ht (0,0) (by simp)
  · simpa using ht (1,0) (by simp)
  simpa using ht (0,1) (by simp)


theorem scale_check {e o l d r y : ℝ} {b : Weights} (hs : 0 < s)
    (h : check p b e (delivery p o) (Profile.supply p o) l d r y) :
    check (s • p) b e (delivery (s • p) o) (Profile.supply (s • p) o) l d (s*r) (s*y) := by
  have j : delivery (s • p) o = delivery p o := by
    simp [delivery]
    rw [show s*p 6+s*p 7+o*(s*p 7) = s*(p 6+p 7+o*p 7) by ring]
    exact mul_div_mul_left _ _ hs.ne'
  have f : Profile.supply (s • p) o = Profile.supply p o := by
    simp [Profile.supply]
    rw [show s*p 6+s*p 7+o*(s*p 7)+s*p 3+s*p 5 = s*(p 6+p 7+o*p 7+p 3+p 5) by ring]
    exact mul_div_mul_left _ _ hs.ne'
  rw [j,f]
  simp only [check,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ hs.ne',
    show s*p 0+(1-l)*(s*p 7) = s*(p 0+(1-l)*p 7) by ring,
    show ∀ a v w : ℝ, a/(s*v)*(s*w) = a/v*w by
      intro a v w; rw [div_mul_eq_mul_div,div_mul_eq_mul_div,mul_left_comm,
        mul_div_mul_left _ _ hs.ne']]
  exact h

theorem scale_test {e : ℝ} {b : Weights} (hs : 0 < s) (h : test p R e b) :
    test (s • p) (s*R) e b := by
  intro o ho l hl d hd z hz
  specialize h o ho l hl d hd
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl|rfl
  · simpa using scale_check hs (h (0,0) (by simp))
  · simpa using scale_check hs (h (R,0) (by simp))
  simpa using scale_check hs (h (0,R) (by simp))

#print axioms scale_check
#print axioms scale_test

variable {b : Weights} {e j f l d r y o : ℝ}

theorem pool_interp (hr : 0 < R) (nr : 0 ≤ r) (ny : 0 ≤ y) (le : r+y ≤ R)
    (a : valid p b e j f l d 0 0) (u : valid p b e j f l d R 0)
    (v : valid p b e j f l d 0 R) : valid p b e j f l d r y := by
  intro X Y U C H
  apply nonneg_of_mul_nonneg_right _ hr
  have s := add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr le) (a X Y U C H))
    (mul_nonneg nr (u X Y U C H))) (mul_nonneg ny (v X Y U C H))
  apply s.trans
  apply le_of_eq
  unfold form
  ring

theorem box (hr : 0 < R) (nr : 0 ≤ r) (ny : 0 ≤ y) (le : r+y ≤ R)
    (h : test p R e b) (ho : o ∈ ({0,2*e} : Set ℝ)) (hl : l ∈ Icc (0:ℝ) 1)
    (hd : d ∈ Icc (0:ℝ) 1) :
    valid p b e (delivery p o) (Profile.supply p o) l d r y := by
  have row (a : ℝ) (ha : a ∈ ({0,1} : Set ℝ)) (q : ℝ) (hq : q ∈ ({0,1} : Set ℝ)) :
      valid p b e (delivery p o) (Profile.supply p o) a q r y :=
    pool_interp hr nr ny le (verified (h o ho a ha q hq (0,0) (by simp)))
      (verified (h o ho a ha q hq (R,0) (by simp)))
      (verified (h o ho a ha q hq (0,R) (by simp)))
  have line (a : ℝ) (ha : a ∈ ({0,1} : Set ℝ)) :
      valid p b e (delivery p o) (Profile.supply p o) a d r y := by
    intro X Y U C H
    apply (add_nonneg (mul_nonneg (sub_nonneg.mpr hd.2) (row a ha 0 (by simp) X Y U C H))
      (mul_nonneg hd.1 (row a ha 1 (by simp) X Y U C H))).trans
    apply le_of_eq
    unfold form
    ring
  intro X Y U C H
  apply (add_nonneg (mul_nonneg (sub_nonneg.mpr hl.2) (line 0 (by simp) X Y U C H))
    (mul_nonneg hl.1 (line 1 (by simp) X Y U C H))).trans
  apply le_of_eq
  unfold form
  ring

set_option maxHeartbeats 600000 in
theorem interpolate (hr : 0 < R) (nr : 0 ≤ r) (ny : 0 ≤ y) (le : r+y ≤ R)
    (h : test p R e b) (po : 0 < o) (ho : o ≤ 2*e) (hl : l ∈ Icc (0:ℝ) 1)
    (hd : d ∈ Icc (0:ℝ) 1) :
    valid p b e (delivery p o) (Profile.supply p o) l d r y := by
  intro X Y U C H
  apply nonneg_of_mul_nonneg_right _ (po.trans_le ho)
  have a := box hr nr ny le h (o := 0) (by simp) hl hd X Y U C H
  have u := box hr nr ny le h (o := 2*e) (by simp) hl hd X Y U C H
  apply (add_nonneg (mul_nonneg (sub_nonneg.mpr ho) a) (mul_nonneg po.le u)).trans
  apply le_of_eq
  unfold form Profile.supply delivery
  ring

#print axioms interpolate

end Flat
end Excess
end Cube
end
end GlobalEnvZ.Crossing.Net
