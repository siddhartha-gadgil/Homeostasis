import BoxWitness

namespace GlobalEnvZ.Box
open GlobalEnvZ.Ball
noncomputable section

abbrev Shift := Fin 9 → ℝ
def weight (i : Fin 9) : ℝ := if i = 8 then 5/13 else 1/13
def shift (k : Kinetics) : Shift :=
  ![k 1-1,k 2-1,k 3-1,k 4-1,k 6-1,k 7-1,k 9-1,k 10-1,cap k-1]

theorem weight_pos (i : Fin 9) : 0 < weight i := by unfold weight; split <;> norm_num

theorem mix {k : Kinetics} (h : Rates k) {S : Set Shift} (hc : Convex ℝ S)
    (hp : ∀ i, Pi.single i (13/10000 : ℝ) ∈ S)
    (hn : ∀ i, Pi.single i (-(13/10000) : ℝ) ∈ S) : shift k ∈ S := by
  have hb : ∀ i, |shift k i| ≤ weight i*(13/10000) := by
    intro i
    fin_cases i <;> norm_num [shift,weight] <;>
      linarith only [show |k 1-1| ≤ 1/10000 from h.b,show |k 2-1| ≤ 1/10000 from h.c,
        show |k 3-1| ≤ 1/10000 from h.d,show |k 4-1| ≤ 1/10000 from h.f,
        show |k 6-1| ≤ 1/10000 from h.u,show |k 7-1| ≤ 1/10000 from h.j,
        show |k 9-1| ≤ 1/10000 from h.n,show |k 10-1| ≤ 1/10000 from h.o,cap_error h]
  let z : Fin 9 → Shift := fun i => Pi.single i (shift k i/weight i)
  have hz (i : Fin 9) : z i ∈ S := by
    have ht : |shift k i/weight i| ≤ 13/10000 := by
      rw [abs_div,abs_of_pos (weight_pos i),div_le_iff₀ (weight_pos i),mul_comm]
      exact hb i
    let t := shift k i/weight i
    have hi : -(13/10000) ≤ t ∧ t ≤ 13/10000 := abs_le.mp ht
    have hs := hc (hp i) (hn i)
      (show 0 ≤ 1/2+5000/13*t by linarith) (show 0 ≤ 1/2-5000/13*t by linarith) (by ring)
    change Pi.single i t ∈ S
    convert hs using 1
    ext j
    by_cases hji : j = i <;> simp [hji]; ring
  have he : shift k = ∑ i, weight i • z i := by
    ext j
    simp [Finset.sum_apply,z,Pi.single_apply,mul_div_cancel₀ _ (weight_pos j).ne']
  rw [he]
  exact hc.sum_mem (fun i _ => (weight_pos i).le)
    (by norm_num [Fin.sum_univ_succ,weight]) (fun i _ => hz i)

def imageAt (l : ℕ) (x : X) (r : Shift) : X :=
  x + (1/10:ℝ) • mat 1 (1+r 0) (1+r 1) (1+r 2) (1+r 3) (1+r 4)
    (1+r 5) (1+r 6) (1+r 7) (l*(1+r 8)) x

def region (k : Kinetics) (n l : ℕ) (c : Bool) : Set Shift :=
  {r | let z := imageAt l (lift (row n).u) r
       gauge (body k) z ≤ budget k n c z}

theorem region_convex {k : Kinetics} (h : Rates k) (n l : ℕ) (c : Bool) :
    Convex ℝ (region k n l c) := by
  intro r hr s hs a b ha hb hab
  let f := imageAt l (lift (row n).u)
  have he : f (a • r + b • s) = a • f r + b • f s := by
    have ht : b = 1-a := by linarith
    rw [ht]
    ext i
    fin_cases i <;> simp [f,imageAt,mat] <;> ring!
  change gauge (body k) (f r) ≤ budget k n c (f r) at hr
  change gauge (body k) (f s) ≤ budget k n c (f s) at hs
  change gauge (body k) (f _) ≤ budget k n c (f _)
  rw [he]
  refine (gauge_add_le (convex k) (absorbs h) _ _).trans ?_
  rw [gauge_smul_of_nonneg ha,gauge_smul_of_nonneg hb,smul_eq_mul,smul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hr ha) (mul_le_mul_of_nonneg_left hs hb)).trans ?_
  apply le_of_eq
  cases c
  · simp [budget,← add_mul,hab]
  · simp [budget,W]
    ring


def displacement (j : ℕ) : Shift := fun i => (offset j i:ℝ)/10000

theorem exact_image (n l j : ℕ) :
    imageAt l (lift (row n).u) (displacement j) =
      (100000:ℝ)⁻¹ • lift (target n l j) := by
  ext i
  fin_cases i <;> simp [imageAt,lift,displacement,target,mat] <;> ring!

theorem endpoint {k : Kinetics} (h : Rates k) {n l : ℕ} (hn : n < 86) (hl : l < 2) :
    ∃ c, allowed n l c = true ∧ shift k ∈ region k n l c := by
  obtain ⟨c,w,ha,hw⟩ := checked n l hn hl
  have hd (j : ℕ) (hj : j < 18) : displacement j ∈ region k n l c := by
    unfold region
    simp only [Set.mem_ofPred_eq,exact_image]
    exact witness h hn (hw j hj)
  refine ⟨c,ha,mix h (region_convex h n l c) ?_ ?_⟩
  · intro i
    have he : (Pi.single i (13/10000:ℝ) : Shift) = displacement (2*i.val) := by
      ext j
      by_cases hij : j = i
      · subst j
        simp [displacement,offset]
      · have hh : i.val ≠ j.val := fun h => hij (Fin.ext h.symm)
        simp [displacement,offset,hij,hh]
    rw [he]
    exact hd _ (by omega)
  · intro i
    have he : (Pi.single i (-(13/10000):ℝ) : Shift) = displacement (2*i.val+1) := by
      ext j
      have ht : (2*i.val+1)/2 = i.val := by omega
      have hu : (2*i.val+1)%2 = 1 := by omega
      by_cases hij : j = i
      · subst j
        simp [displacement,offset,ht,hu,neg_div]
      · have hh : i.val ≠ j.val := fun h => hij (Fin.ext h.symm)
        simp [displacement,offset,hij,ht,hh]
    rw [he]
    exact hd _ (by omega)


def base (k : Kinetics) (L : ℝ) : X → X :=
  mat 1 (k 1) (k 2) (k 3) (k 4) (k 6) (k 7) (k 9) (k 10) L

theorem drift {k : Kinetics} (h : Rates k) (L : ℝ) (x : X) :
    W k (base k L x) = β k*(L-cap k)*x 0 := by
  obtain ⟨ha,hd,hb,hc⟩ := identities h
  simp [W,base,mat]
  linear_combination x 1*ha - x 2*hd - x 3*hb + x 0*hc

theorem bound {k : Kinetics} (h : Rates k) {n l : ℕ} (hn : n < 86) (hl : l < 2) :
    let x := lift (row n).u
    gauge (body k) (x + (1/10:ℝ) • base k (l*cap k) x) ≤ radius k n := by
  obtain ⟨c,ha,hs⟩ := endpoint h hn hl
  let x := lift (row n).u
  let z := base k (l*cap k) x
  change gauge (body k) (imageAt l x (shift k)) ≤ budget k n c (imageAt l x (shift k)) at hs
  have he : imageAt l x (shift k) = x + (1/10:ℝ) • z := by
    simp [imageAt,shift,z,base]
  rw [he] at hs
  refine hs.trans ?_
  cases c
  · exact le_rfl
  simp [allowed] at ha
  have hz : W k z = 0 := by
    unfold z
    rw [drift h]
    rcases ha.2 with h'|h'
    · simp [h']
    · simp [x,lift,h']
  have hw : W k (x+(1/10:ℝ) • z) = W k x + W k z/10 := by
    simp [W]
    ring
  have hx : W k x = -96000*radius k n := face k ha.1
  simp only [budget,ite_true,hw,hz,hx]
  linarith

#print axioms bound
end
end GlobalEnvZ.Box
