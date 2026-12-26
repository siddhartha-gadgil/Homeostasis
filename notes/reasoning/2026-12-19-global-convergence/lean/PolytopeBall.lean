import LeanTheory.Certificates.KernelFact
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Gauge

/-! # Integer certificates for the common polyhedral ball -/

namespace GlobalEnvZ.Ball

abbrev State (R : Type) := Fin 6 → R

/-- Columns in deviation coordinates a,z,t,h,c,r. -/
def column : ℕ → State ℤ
  | 0 => ![-60, 0, 0, 60, -60, 0]
  | 1 => ![-60, 0, 0, 60, 0, -60]
  | 2 => ![-60, 15, 0, 30, -30, 0]
  | 3 => ![-60, 15, 0, 30, 15, -45]
  | 4 => ![-60, 30, 0, 30, 0, 30]
  | 5 => ![-60, 30, 0, 30, 30, 0]
  | 6 => ![-60, 60, 0, 30, -30, 30]
  | 7 => ![-60, 60, 0, 30, 0, 0]
  | 8 => ![-48, 18, -12, 42, -42, 0]
  | 9 => ![-48, 18, -12, 42, 0, -42]
  | 10 => ![-40, 0, 0, 0, 0, 0]
  | 11 => ![-40, 0, 0, 0, 40, -40]
  | 12 => ![-30, 15, 0, 0, -30, 0]
  | 13 => ![-30, 15, 0, 0, 15, -45]
  | 14 => ![-30, 60, 0, 0, -30, 30]
  | 15 => ![-30, 60, 0, 0, 0, 0]
  | 16 => ![0, -60, 0, 0, 0, 0]
  | 17 => ![0, -60, 0, 0, 60, -60]
  | 18 => ![0, -30, 0, 30, -30, 0]
  | 19 => ![0, -30, 0, 30, 0, -30]
  | 20 => ![0, -21, 6, -12, -18, 0]
  | 21 => ![0, -21, 6, -12, 27, -45]
  | 22 => ![0, -18, 12, 6, 42, 0]
  | 23 => ![0, -18, 12, 6, 0, 42]
  | 24 => ![0, -3, 6, -12, -36, 0]
  | 25 => ![0, -3, 6, -12, 9, -45]
  | 26 => ![0, 0, -120, 0, 0, 0]
  | 27 => ![0, 0, -120, 0, 120, -120]
  | 28 => ![0, 0, 0, -30, 0, 0]
  | 29 => ![0, 0, 0, -30, 30, -30]
  | 30 => ![0, 0, 0, 0, -60, 0]
  | 31 => ![0, 0, 0, 0, 0, -60]
  | _ => 0

/-- Indices 32 through 63 denote the opposite columns. -/
def vertex (n : ℕ) : State ℤ :=
  if n < 32 then column n else -column (n%32)

/-- The last constructor uses twice the physical endpoint rates. -/
inductive Gen where
  | bind | partner | remove | release
  | base (B D O J L : ℤ)

open Gen

/-- Twice the instantaneous change, without dilution. -/
def direction {R : Type} [CommRing R] (g : Gen) (x : State R) : State R :=
  let a := x 0
  let z := x 1
  let t := x 2
  let h := x 3
  let c := x 4
  let r := x 5
  let p := -a-z-t-h-c
  let y := -h-c-r
  match g with
  | Gen.bind => ![0,0,0,0,2*p,-(2*p)]
  | partner => ![0,0,0,0,2*r,-(2*r)]
  | remove => ![-(2*y),0,0,2*y,0,0]
  | release => ![0,0,0,0,-(2*c),2*c]
  | base B D O J L =>
    ![B*z-(2+(L:R))*a+2*O*h, 2*a+D*t+J*c-2*B*z, B*z-2*D*t,
      L*a-2*O*h, -((D:R)+J)*c, O*h+D*c]

abbrev Weights := List (ℕ × ℕ)

def mass : Weights → ℕ
  | [] => 0
  | (_,w)::ws => w + mass ws

def moment : Weights → State ℤ
  | [] => 0
  | (j,w)::ws => fun i => (w:ℤ) * vertex j i + moment ws i

/-- Positive denominator and six identities with cleared denominators. -/
def Good (g : Gen) (n : ℕ) (w : Weights) : Prop :=
  0 < mass w ∧ ∀ i : Fin 6, 26 * moment w i =
    (mass w : ℤ) * (26 * vertex n i + direction g (vertex n) i)

theorem fixture : Good Gen.bind 0 [(1,1),(0,12)] := by
  unfold Good
  kernel_fact

noncomputable section

def lift (x : State ℤ) : State ℝ := fun i => x i

def K : Set (State ℝ) := convexHull ℝ (Set.range (fun n => lift (vertex n)))

theorem mem (n : ℕ) : lift (vertex n) ∈ K :=
  subset_convexHull ℝ _ ⟨n,rfl⟩

theorem barycenter (w : Weights) :
    ∃ z ∈ K, (mass w : ℝ) • z = lift (moment w) := by
  induction w with
  | nil => exact ⟨_,mem 0,by ext i; simp [mass,moment,lift]⟩
  | cons p ws ih =>
    obtain ⟨j,a⟩ := p
    obtain ⟨z,hz,he⟩ := ih
    let b := mass ws
    have ht : lift (moment ((j,a)::ws)) = (a:ℝ) • lift (vertex j) + (b:ℝ) • z := by
      unfold b
      rw [he]
      ext i
      simp [lift,moment]
    rw [ht,mass,Nat.cast_add]
    by_cases h : (a:ℝ) + b = 0
    · have h₁ : (a:ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) a,Nat.cast_nonneg (α := ℝ) b]
      have h₂ : (b:ℝ) = 0 := by linarith
      refine ⟨z,hz,?_⟩
      change ((a:ℝ) + b) • z = _
      rw [h₁,h₂]
      simp
    let s : ℝ := a+b
    have hs : 0 < s := lt_of_le_of_ne (by unfold s; positivity) (Ne.symm h)
    refine ⟨(a/s) • lift (vertex j) + (b/s) • z, ?_, ?_⟩
    · exact (convex_convexHull ℝ _) (mem j) hz (by positivity) (by positivity)
        (by rw [← add_div]; exact div_self h)
    · change s • _ = _
      rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hs.ne',mul_div_cancel₀ _ hs.ne']


/-- Forward Euler map with step 1/13 in physical units. -/
def step (g : Gen) (x : State ℝ) : State ℝ :=
  x + (26:ℝ)⁻¹ • direction g x

theorem lift_direction (g : Gen) (x : State ℤ) :
    lift (direction g x) = direction g (lift x) := by
  ext i
  cases g <;> fin_cases i <;> simp [lift,direction]

theorem Good.step_mem {g : Gen} {n : ℕ} {w : Weights} (h : Good g n w) :
    step g (lift (vertex n)) ∈ K := by
  obtain ⟨z,hz,he⟩ := barycenter w
  have hp : 0 < (mass w : ℝ) := by exact_mod_cast h.1
  suffices step g (lift (vertex n)) = z by rwa [this]
  ext i
  have hh : 26 * lift (moment w) i =
      (mass w : ℝ) * (26 * lift (vertex n) i + lift (direction g (vertex n)) i) := by
    unfold lift
    exact_mod_cast h.2 i
  rw [← he,lift_direction,Pi.smul_apply,smul_eq_mul] at hh
  apply mul_left_cancel₀ hp.ne'
  simp only [step,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [hh]

theorem opposite (n : ℕ) :
    ∃ j < 32, lift (vertex n) = lift (vertex j) ∨ lift (vertex n) = -lift (vertex j) := by
  by_cases hn : n < 32
  · exact ⟨n,hn,.inl rfl⟩
  have h := Nat.mod_lt n (by norm_num : 0 < 32)
  refine ⟨n%32,h,.inr ?_⟩
  ext i
  simp [vertex,lift,hn,h]

theorem symmetric {x : State ℝ} (hx : x ∈ K) : -x ∈ K := by
  suffices K ⊆ {y | -y ∈ K} from this hx
  apply convexHull_min
  · rintro _ ⟨n,rfl⟩
    change -lift (vertex n) ∈ K
    obtain ⟨j,hj,h|h⟩ := opposite n
    · rw [h]
      have he : -lift (vertex j) = lift (vertex (j+32)) := by
        ext i
        simp [lift,vertex,hj,Nat.mod_eq_of_lt hj]
      rw [he]
      exact mem _
    · rw [h,neg_neg]
      exact mem j
  · intro y hy z hz a b ha hb hs
    change -(a • y + b • z) ∈ K
    rw [neg_add,← smul_neg,← smul_neg]
    exact (convex_convexHull ℝ _) hy hz ha hb hs

theorem step_combo (g : Gen) (a b : ℝ) (x y : State ℝ) :
    step g (a • x + b • y) = a • step g x + b • step g y := by
  ext i
  cases g <;> fin_cases i <;> simp [step,direction] <;> ring!

/-- It suffices to certify the first 32 columns. -/
theorem preserves_of_good (g : Gen) (w : ℕ → Weights) (hw : ∀ i < 32, Good g i (w i)) :
    ∀ x ∈ K, step g x ∈ K := by
  suffices K ⊆ {x | step g x ∈ K} from fun _ hx => this hx
  apply convexHull_min
  · rintro _ ⟨n,rfl⟩
    change step g (lift (vertex n)) ∈ K
    obtain ⟨j,hj,h|h⟩ := opposite n
    · rw [h]
      exact (hw j hj).step_mem
    · have he := step_combo g (-1) 0 (lift (vertex j)) 0
      simp at he
      rw [h,he]
      exact symmetric (hw j hj).step_mem
  · intro y hy z hz a b ha hb hs
    change step g (a • y + b • z) ∈ K
    rw [step_combo]
    exact (convex_convexHull ℝ _) hy hz ha hb hs

end
end GlobalEnvZ.Ball
