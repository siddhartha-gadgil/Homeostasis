import OutputConstruct

namespace GlobalEnvZ.Output
open Nine LeanTheory.CRN.Design
noncomputable section
variable {k : Nine.Rates} {m E R u c l l' : ℝ} {x y : Species}

theorem Realizes.balances (h : Realizes k m E R u l x) :
    Balances k m E R u (x 5) x ∧ l*x 0*x 6 = (k 9+k 10+m)*x 7 := by
  obtain ⟨_,hx,tx,hu⟩ := h
  have t0 := congrFun tx 0
  have t1 := congrFun tx 1
  have e0 := hx.2 0
  have e2 := hx.2 2
  have e3 := hx.2 3
  have e5 := hx.2 5
  have e6 := hx.2 6
  have e7 := hx.2 7
  norm_num [tune,envzCons,envz_field] at t0 t1 e0 e2 e3 e5 e6 e7
  have eq := congrArg (fun w => m*w) hu
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_,?_,t0⟩,?_⟩ <;> linarith

theorem Realizes.cost_eq (h : Realizes k m E R u l x) (hp : ∀ i, 0 < k i) (hm : 0 < m) :
    floorC k m u < x 5 ∧ x 5 < R-u ∧ cost k m R u (x 5) = E := by
  have v := h.balances.1
  have hc : x 5 < R-u := by linarith only [v.free,h.2.1.1 4]
  have ep := v.transfer
  rw [v.free] at ep
  refine ⟨(div_lt_iff₀' (hp 7)).mpr ?_,hc,?_⟩
  · linarith only [v.bound,mul_pos (hp 10) (h.2.1.1 7)]
  exact (accounting hp hm hc v.bound ep v.phosphate v.nucleotide v.adp).trans v.total

theorem Realizes.necessary (h : Realizes k m E R u l x)
    (hp : ∀ i, 0 < k i) (hm : 0 < m) : feasible k m E R u := by
  obtain ⟨hd,hc,eq⟩ := h.cost_eq hp hm
  have hr : u < R := by linarith only [hc,h.2.1.1 5]
  exact ⟨hd.trans hc,(cost_increasing hp hm hr (hd.trans hc) hc hd).trans_eq eq⟩

theorem Realizes.unique (h : Realizes k m E R u l x) (v : Realizes k m E R u l' y)
    (hp : ∀ i, 0 < k i) (hm : 0 < m) : l = l' ∧ x = y := by
  obtain ⟨_,hc,eq⟩ := h.cost_eq hp hm
  obtain ⟨_,hc',eq'⟩ := v.cost_eq hp hm
  have hr : u < R := by linarith only [hc,h.2.1.1 5]
  have e5 : x 5 = y 5 := (cost_increasing hp hm hr).injOn hc hc' (eq.trans eq'.symm)
  obtain ⟨a,ea⟩ := h.balances
  obtain ⟨b,eb⟩ := v.balances
  have e7 : x 7 = y 7 := mul_left_cancel₀ (hp 10).ne' (by rw [a.bound,b.bound,e5])
  have e6 : x 6 = y 6 := by rw [a.output,b.output,e7]
  have e4 : x 4 = y 4 := by rw [a.free,b.free,e5]
  have e3 : x 3 = y 3 := by
    apply mul_left_cancel₀ (hp 5).ne'
    apply mul_right_cancel₀ (h.2.1.1 4).ne'
    rw [a.transfer,e4,b.transfer,e5]
  have e2 : x 2 = y 2 := mul_left_cancel₀ (hp 4).ne' (by rw [a.phosphate,b.phosphate,e5,e3])
  have e1 : x 1 = y 1 := mul_left_cancel₀ (hp 2).ne' (by rw [a.nucleotide,b.nucleotide,e2])
  have e0 : x 0 = y 0 := mul_left_cancel₀ (add_pos (hp 0) hm).ne' (by rw [a.adp,b.adp,e1,e7])
  constructor
  · apply mul_right_cancel₀ (h.2.1.1 0).ne'
    apply mul_right_cancel₀ (h.2.1.1 6).ne'
    rw [ea,e0,e6,eb,e7]
  · ext i
    fin_cases i <;> assumption

theorem exact_test (hp : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E)
    (hflux : k 2*k 4 ≤ k 1*k 10) (hu : E < u) :
    feasible k m E R u ↔ ∃! l, ∃ x, Realizes k m E R u l x := by
  constructor
  · intro h
    obtain ⟨c,⟨hd,hc,eq⟩,_⟩ := cost_root hp hm (he.trans hu) h
    obtain ⟨x,hx,v⟩ := construct hp hm hflux (he.trans hu) hu hd hc eq
    obtain ⟨l,hl⟩ := realize hp hm hx v
    refine ⟨l,⟨x,hl⟩,?_⟩
    rintro l' ⟨y,hy⟩
    exact (hy.unique hl hp hm).1
  · rintro ⟨l,⟨x,h⟩,_⟩
    exact h.necessary hp hm

#print axioms exact_test
end
end GlobalEnvZ.Output
