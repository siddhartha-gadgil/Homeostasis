import CrossDetector
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

theorem strict_top (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) {g j M : ℝ} (hg : 0 ≤ g)
    (hj : 0 < j) {b : Crossing.Params k} {y f : Species}
    (r : Crossing.Rows k m g j b y f) (h : 0 ≤ y 7) (pos : 0 < M)
    (mx : ∀ i, coord b i y ≤ M) (z : ∀ i, coord b i y = M → coord b i f = 0) :
    ∀ i, coord b i y < M := by
  have l : b.q ≤ 1 := by
    apply le_of_mul_le_mul_right _ (add_pos (hk 3) (hk 4))
    rw [b.qt,one_mul]
    exact le_add_of_nonneg_left (hk 3).le
  have n := mul_nonneg (hk 10).le h
  have a : V y ≤ M := mx 0
  have d : D y ≤ M := mx 1
  have t : T y ≤ M := mx 2
  have u : Z b.q y ≤ M := mx 3
  have w : Crossing.W b.q b.a y ≤ M := mx 4
  have loss := mul_nonneg hm pos.le
  have ld : D y < M := by
    apply lt_of_le_of_ne d
    intro e
    have v : D f = 0 := z 1 e
    have c := r.d
    rw [e,v] at c
    linarith only [c,n,mul_pos (add_pos_of_nonneg_of_pos hm hj) pos,
      mul_nonpos_of_nonneg_of_nonpos hg (sub_nonpos.mpr t),
      mul_nonpos_of_nonneg_of_nonpos (hk 6).le (sub_nonpos.mpr a)]
  have lv : V y < M := by
    apply lt_of_le_of_ne a
    intro e
    have v : V f = 0 := z 0 e
    have c := r.v
    rw [e,v] at c
    linarith only [c,loss,n,mul_pos (hk 7) (sub_pos.mpr ld)]
  have lz : Z b.q y < M := by
    apply lt_of_le_of_ne u
    intro e
    have v : Z b.q f = 0 := z 3 e
    have c := r.z
    rw [e,v] at c
    linarith only [c,loss,n,mul_pos (mul_pos b.qp (hk 2)) (sub_pos.mpr lv),
      mul_nonneg (hk 1).le (sub_nonneg.mpr w),
      mul_nonneg (mul_nonneg (hk 2).le (sub_nonneg.mpr l)) (sub_nonneg.mpr t)]
  intro i
  fin_cases i
  · exact lv
  · exact ld
  · apply lt_of_le_of_ne t
    intro e
    change T y = M at e
    have v : T f = 0 := z 2 e
    have c := r.t
    rw [e,v] at c
    linarith only [c,loss,n,mul_pos (add_pos (hk 3) (hk 4)) (sub_pos.mpr lz)]
  · exact lz
  apply lt_of_le_of_ne w
  intro e
  change Crossing.W b.q b.a y = M at e
  have v : Crossing.W b.q b.a f = 0 := z 4 e
  have c := r.w
  rw [e,v] at c
  linarith only [c,loss,mul_pos (hk 0) (sub_pos.mpr lz),
    mul_nonneg (add_pos (hk 10) (mul_pos b.ap (hk 0))).le h]

#print axioms strict_top
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
