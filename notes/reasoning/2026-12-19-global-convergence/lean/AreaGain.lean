import AreaCut
namespace GlobalEnvZ.Area
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species} {p : Species}

def sensor4 (x : Species) : Four := ![x 0+x 7,x 1,x 2,x 3+x 5]
def reg4 (x : Species) : Four := ![x 4,x 5,x 6,x 7]

variable {x : Species}

theorem sensor_gain (hk : ∀ i, 0 < k i) {M : ℝ} (hc : |x 5-p 5| ≤ M) (hh : |x 7-p 7| ≤ M)
    (zero : cut (sensor4 (x-p)) (sensor4 (velocity k m E R x - velocity k m E R p)) = 0) :
    m * massPlus (sensor4 (x-p)) ≤ (k 0+k 7)*M := by
  let v := sensor4 (x-p)
  have a := edge (hk 0).le (v 0) (v 1)
  have b := edge (hk 1).le (v 1) (v 0)
  have c := edge (hk 2).le (v 1) (v 2)
  have d := edge (hk 3).le (v 2) (v 1)
  have f := edge (hk 4).le (v 2) (v 3)
  have g := force (hk 0).le hh (v 1) (v 0)
  have j := force (hk 7).le hc (v 3) (v 1)
  rw [← cut_self]
  simp [v,cut,sensor4,velocity,envz_field] at a b c d f g j zero ⊢
  linarith only [a,b,c,d,f,g,j,zero]

theorem reg_gain (hk : ∀ i, 0 < k i) (hx : 0 ≤ x) (hp : 0 ≤ p) {M : ℝ}
    (ha : |sensor4 (x-p) 0| ≤ M) (ht : |sensor4 (x-p) 3| ≤ M)
    (zero : cut (reg4 (x-p)) (reg4 (velocity k m E R x - velocity k m E R p)) = 0) :
    m * massPlus (reg4 (x-p)) ≤ (k 5*p 4+k 8*p 6)*M := by
  let v := reg4 (x-p)
  have a := edge (mul_nonneg (hk 5).le (hx 3)) (v 0) (v 1)
  have b := edge (hk 6).le (v 1) (v 0)
  have c := edge (hk 7).le (v 1) (v 2)
  have d := edge (mul_nonneg (hk 8).le (hx 0)) (v 2) (v 3)
  have f := edge (hk 9).le (v 3) (v 2)
  have g := edge (hk 10).le (v 3) (v 0)
  have u := mul_nonneg (hk 5).le (hp 4)
  have w := mul_nonneg (hk 8).le (hp 6)
  have i := edge u (v 1) (v 0)
  have j := edge w (v 3) (v 2)
  have l := force u ht (v 0) (v 1)
  have n := force w ha (v 2) (v 3)
  rw [← cut_self]
  simp [v,cut,reg4,sensor4,velocity,envz_field] at a b c d f g i j l n zero ⊢
  linarith only [a,b,c,d,f,g,i,j,l,n,zero]

theorem Support.gain (h : Support k m E R S) (hk : ∀ i, 0 < k i)
    (hm : 0 < m) (hp : Growth.PositiveSteady k m E R p)
    (small : (k 0+k 7)*(k 5*p 4+k 8*p 6) < m^2) :
    ∀ x ∈ S, x = p := by
  have tx := Critical.equilibrium_totals hm p hp.2
  have e := congrFun tx 0
  have r := congrFun tx 1
  simp [envzCons] at e r
  have zero : velocity k m E R p = 0 := funext hp.2
  obtain ⟨u,hu,ub,uz⟩ := h.cut_peak (fun x => sensor4 (x-p)) sensor4
    (by unfold sensor4; fun_prop) (by
      intro z v hd
      have d := hasDerivAt_pi.mp (hd.sub_const p)
      apply hasDerivAt_pi.mpr
      intro i
      fin_cases i
      · exact (d 0).add (d 7)
      · exact d 1
      · exact d 2
      · exact (d 3).add (d 5)) (by
      intro y hy
      simp [sensor4]
      linarith only [(h.mass hy).1,e])
  obtain ⟨v,hv,vb,vz⟩ := h.cut_peak (fun x => reg4 (x-p)) reg4
    (by unfold reg4; fun_prop) (by
      intro z v hd
      have d := hasDerivAt_pi.mp (hd.sub_const p)
      apply hasDerivAt_pi.mpr
      intro i
      fin_cases i
      · exact d 4
      · exact d 5
      · exact d 6
      · exact d 7) (by
      intro y hy
      simp [reg4]
      linarith only [(h.mass hy).2,r])
  have a := sensor_gain (x := u) (p := p) (m := m) (E := E) (R := R)
    hk (vb u hu 1) (vb u hu 3) (by rwa [zero,sub_zero])
  have b := reg_gain (x := v) (p := p) (m := m) (E := E) (R := R)
    hk (h.nn _ hv) (fun i => (hp.1 i).le) (ub v hv 0) (ub v hv 3) (by rwa [zero,sub_zero])
  have su : massPlus (sensor4 (u-p)) ≤ 0 := by
    by_contra! pos
    linarith only [mul_lt_mul_of_pos_right small pos,mul_le_mul_of_nonneg_left a hm.le,
      mul_le_mul_of_nonneg_left b (add_pos (hk 0) (hk 7)).le]
  have sv : massPlus (reg4 (v-p)) ≤ 0 := by
    exact nonpos_of_mul_nonpos_right (b.trans (mul_nonpos_of_nonneg_of_nonpos
      (add_pos (mul_pos (hk 5) (hp.1 4)) (mul_pos (hk 8) (hp.1 6))).le su)) hm
  intro y hy
  have s (i : Fin 4) := abs_nonpos_iff.mp ((ub y hy i).trans su)
  have t (i : Fin 4) := abs_nonpos_iff.mp ((vb y hy i).trans sv)
  have h0 := s 0
  have h1 := s 1
  have h2 := s 2
  have h3 := s 3
  have h4 := t 0
  have h5 := t 1
  have h6 := t 2
  have h7 := t 3
  simp [sensor4,reg4] at h0 h1 h2 h3 h4 h5 h6 h7
  ext i
  fin_cases i <;> norm_num <;> linarith

#print axioms Support.gain

end
end GlobalEnvZ.Area
