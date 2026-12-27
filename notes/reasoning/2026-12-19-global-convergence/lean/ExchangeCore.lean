import ExchangeLift
namespace GlobalEnvZ.Exchange
open Width Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R t : ℝ} {x p : Species} {S : Set Species}

theorem Bound.no_gap (test : Bound k m t) (nx : 0 ≤ x) (np : 0 ≤ p)
    (u : V) (i j : Fin 7)
    (pos : 0 < u i-u j) (mx : ∀ a b, u a-u b ≤ u i-u j)
    (eq : ∀ a b, u a-u b = u i-u j →
      rate k t x p u a-rate k t x p u b = m*(u i-u j)) : False := by
  let v : V := fun a => (u a-u j)/(u i-u j)
  have hi : v i = 1 := div_self pos.ne'
  have hj : v j = 0 := by simp [v]
  have lo (a) : 0 ≤ v a := div_nonneg (by linarith only [mx i a]) pos.le
  have up (a) : v a ≤ 1 := (div_le_one pos).mpr (mx a j)
  have step (a b) (ha : v a = 1) (hb : v b = 0) :
      rate k t x p v a - rate k t x p v b = m := by
    have ta := (div_eq_one_iff_eq pos.ne').mp ha
    have tb := (div_eq_zero_iff.mp hb).resolve_right pos.ne'
    unfold v
    rw [scale,scale,← sub_div,eq a b (by linarith),mul_div_cancel_right₀ _ pos.ne']
  have top (a) (ha : v a = 1) : rate k t x p v i = rate k t x p v a := by
    linarith only [step a j ha hj,step i j hi hj]
  have bot (b) (hb : v b = 0) : rate k t x p v j = rate k t x p v b := by
    linarith only [step i b hi hb,step i j hi hj]

  exact Peak.impossible (u := v) ⟨test,nx,np,lo,up,⟨i,hi⟩,⟨j,hj⟩,step i j hi hj,top,bot⟩

theorem maximum (h : Area.Support k m E R S) (t : ℝ) (p : Species) :
    ∃ x ∈ S, ∃ i j, ∀ y ∈ S, ∀ a b,
      nodes t (y-p) a - nodes t (y-p) b ≤ nodes t (x-p) i - nodes t (x-p) j := by
  let f (q : Fin 7 × Fin 7) (y : Species) := nodes t (y-p) q.1 - nodes t (y-p) q.2
  have c (q : Fin 7 × Fin 7) : Continuous (f q) := by unfold f nodes; fun_prop
  choose y hy best using fun q => h.compact.exists_isMaxOn h.ne (c q).continuousOn
  obtain ⟨q,hq⟩ := Finite.exists_max (fun q => f q (y q))
  exact ⟨y q,hy q,q.1,q.2,fun z hz a b => (best (a,b) hz).trans (hq (a,b))⟩

theorem Bound.singleton (test : Bound k m t) (h : Area.Support k m E R S)
    (hp : Growth.PositiveSteady k m E R p) : ∀ y ∈ S, y = p := by
  have hm := (test.pos 3).trans_le test.off
  have tp := Critical.equilibrium_totals hm p hp.2
  have zero : velocity k m E R p = 0 := funext hp.2
  obtain ⟨x,hx,i,j,mx⟩ := maximum h t p
  have tx := (h.totals _ hx).trans tp.symm
  intro y hy
  apply injective test.gap ((h.totals _ hy).trans tp.symm)
  intro a b
  apply (mx y hy a b).trans
  by_contra! pos
  have xp : 0 ≤ p := fun i => (hp.1 i).le
  apply test.no_gap (h.nn _ hx) xp _ i j pos (mx x hx)
  intro l n tie
  obtain ⟨z,hz,hd,hs⟩ := h.curve x hx
  have peak : IsLocalMax (fun s => nodes t (z s-p) l - nodes t (z s-p) n) 0 := by
    filter_upwards [hs] with s hzs
    change nodes t (z s-p) l - nodes t (z s-p) n ≤ nodes t (z 0-p) l - nodes t (z 0-p) n
    rw [hz,tie]
    exact mx _ hzs _ _
  have d := hasDerivAt_pi.mp (derivative hd p t)
  have e := peak.hasDerivAt_eq_zero ((d l).sub (d n))
  have f := test.lift (E := E) (R := R) tx
  simp only [zero,sub_zero] at f
  rw [← tie]
  linarith only [e,f l,f n]

#print axioms Bound.singleton
end
end GlobalEnvZ.Exchange
