import WidthLift
namespace GlobalEnvZ.Width
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R t : ℝ} {x p : Species} {S : Set Species}

theorem injective (ht : 0 < t) (tx : envzCons x = envzCons p)
    (eq : ∀ i j, coord t (x-p) i - coord t (x-p) j ≤ 0) : x = p := by
  have a := congrFun tx 0
  have b := congrFun tx 1
  simp [envzCons] at a b
  have e (i) : coord t (x-p) i = 0 := by
    have l := eq i 1
    have u := eq 1 i
    change coord t (x-p) i - 0 ≤ 0 at l
    change 0 - coord t (x-p) i ≤ 0 at u
    linarith
  have e0 := e 0
  have e2 := e 2
  have e3 := e 3
  have e4 := e 4
  have e5 := e 5
  have e6 := e 6
  simp [coord] at e0 e2 e3 e4 e5 e6
  have z : x 0-p 0+(x 7-p 7) = 0 := by
    apply (mul_eq_zero.mp (show t*(x 0-p 0+(x 7-p 7)) = 0 by linarith only [e5,e6])).resolve_left ht.ne'
  ext i
  fin_cases i <;> norm_num <;> linarith

theorem maximum (h : Area.Support k m E R S) (t : ℝ) (p : Species) :
    ∃ x ∈ S, ∃ i j, ∀ y ∈ S, ∀ a b,
      coord t (y-p) a - coord t (y-p) b ≤ coord t (x-p) i - coord t (x-p) j := by
  let f (q : Fin 7 × Fin 7) (y : Species) := coord t (y-p) q.1 - coord t (y-p) q.2
  have c (q : Fin 7 × Fin 7) : Continuous (f q) := by unfold f coord; fun_prop
  choose y hy best using fun q => h.compact.exists_isMaxOn h.ne (c q).continuousOn
  obtain ⟨q,hq⟩ := Finite.exists_max (fun q => f q (y q))
  exact ⟨y q,hy q,q.1,q.2,fun z hz a b => (best (a,b) hz).trans (hq (a,b))⟩

theorem Test.singleton (test : Test k m t) (h : Area.Support k m E R S)
    (hp : Growth.PositiveSteady k m E R p)
    (hn : 0 ≤ k 9+k 8*p 6-k 8*p 6/t) : ∀ y ∈ S, y = p := by
  have hm := (div_pos (test.pos 2) test.weight).trans_le test.first
  have tp := Critical.equilibrium_totals hm p hp.2
  have zero : velocity k m E R p = 0 := funext hp.2
  obtain ⟨x,hx,i,j,mx⟩ := maximum h t p
  have tx := (h.totals _ hx).trans tp.symm
  intro y hy
  apply injective test.weight ((h.totals _ hy).trans tp.symm)
  intro a b
  apply (mx y hy a b).trans
  by_contra! pos
  have xp : 0 ≤ p := fun i => (hp.1 i).le
  apply no_gap test.budget (test.rates (h.nn _ hx) xp hn) _ i j pos (mx x hx)
  intro l n tie
  obtain ⟨z,hz,hd,hs⟩ := h.curve x hx
  have peak : IsLocalMax (fun s => coord t (z s-p) l - coord t (z s-p) n) 0 := by
    filter_upwards [hs] with s hzs
    change coord t (z s-p) l - coord t (z s-p) n ≤ coord t (z 0-p) l - coord t (z 0-p) n
    rw [hz,tie]
    exact mx _ hzs _ _
  have d := hasDerivAt_pi.mp (coord_deriv hd p t)
  have e := peak.hasDerivAt_eq_zero ((d l).sub (d n))
  have f := test.lift (E := E) (R := R) (h.nn _ hx) xp hn tx
  simp only [zero,sub_zero] at f
  rw [← tie]
  change _ = m * _
  linarith only [e,f l,f n]

#print axioms Test.singleton
end
end GlobalEnvZ.Width
