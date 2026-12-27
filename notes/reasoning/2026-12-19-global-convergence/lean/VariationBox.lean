import VariationInterior
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open Sensor

def region (m E R : ℝ) : Set Space :=
  Icc 0 (m+1) ×ˢ Icc (0:Species) (fun _ => E+1+(R+1))

theorem region_compact (m E R : ℝ) : IsCompact (region m E R) :=
  isCompact_Icc.prod isCompact_Icc

def initial (k : Nine.Rates) (m E R : ℝ) : Set Space :=
  {q | 0 < q.1 ∧ q.1 < m+1 ∧ (∀ i, 0 < q.2 i) ∧
    (∀ i, |envzCons q.2 i - ![E,R] i| < 1) ∧ velocity k q.1 E R q.2 ≠ 0}

theorem open_initial (k : Nine.Rates) (m E R : ℝ) : IsOpen (initial k m E R) := by
  apply isOpen_iff_mem_nhds.mpr
  intro q h
  have a : ∀ᶠ z in 𝓝 q, ∀ i, 0 < z.2 i := by
    rw [eventually_all]
    intro i
    exact (show ContinuousAt (fun z : Space => z.2 i) q by fun_prop).eventually
      (lt_mem_nhds (h.2.2.1 i))
  have b : ∀ᶠ z in 𝓝 q, ∀ i, |envzCons z.2 i - ![E,R] i| < 1 := by
    rw [eventually_all]
    intro i
    have c := envzCons.continuous_of_finiteDimensional
    exact (show ContinuousAt (fun z : Space => |envzCons z.2 i - ![E,R] i|) q by
      fun_prop).eventually (gt_mem_nhds (h.2.2.2.1 i))
  have c : Continuous (fun z : Space => velocity k z.1 E R z.2) :=
    continuous_snd.comp (smooth k E R).continuous
  exact (continuousAt_fst.eventually (lt_mem_nhds h.1)).and
    ((continuousAt_fst.eventually (gt_mem_nhds h.2.1)).and
      (a.and (b.and (c.continuousAt.eventually (isOpen_ne.mem_nhds h.2.2.2.2)))))

theorem in_initial (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hs : Critical.Core k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0) (x) (hx : x ∈ S) :
    (m,x) ∈ initial k m E R :=
  ⟨hm,lt_add_one _,positive hk hm he hr hs x hx,fun i => by simp [hs.totals x hx],no x hx⟩

theorem protected_orbit {n : ℝ} {z : ℝ → Species}
    (h : (n,z 0) ∈ initial k m E R)
    (nz : ∀ t, 0 ≤ t → 0 ≤ z t) (dz : ∀ t, 0 ≤ t → HasDerivAt z (velocity k n E R (z t)) t)
    (t : ℝ) (ht : 0 ≤ t) : (n,z t) ∈ region m E R := by
  have b (i) : envzCons (z t) i ≤ ![E,R] i + 1 := by
    rw [finite_totals k n E R z t ht (fun s hs => dz s hs.1)]
    have e := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg h.1.le ht))
    apply add_le_add le_rfl
    exact (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (h.2.2.2.1 i).le)
      (Real.exp_pos _).le).trans (by simpa using e)
  have eq : envzCons (z t) = ![envzCons (z t) 0,envzCons (z t) 1] := by
    ext i; fin_cases i <;> rfl
  have l := species_bound _ _ _ eq (nz _ ht)
  exact ⟨⟨h.1.le,h.2.1.le⟩,l.1,fun i => (l.2 i).trans (add_le_add (b 0) (b 1))⟩

theorem Model.forward (q : Model k E R (region m E R)) {n : ℝ} {z : ℝ → Species}
    (h : (n,z 0) ∈ initial k m E R)
    (nz : ∀ t, 0 ≤ t → 0 ≤ z t) (dz : ∀ t, 0 ≤ t → HasDerivAt z (velocity k n E R (z t)) t)
    (t : ℝ) (ht : 0 ≤ t) : q.flow t (n,z 0) = (n,z t) := by
  symm
  apply eq_flowOfLipschitz_of_isIntegralCurveOn q.lip (γ := fun s => (n,z s)) (s := Ici 0)
  · intro u hu
    have d := (hasDerivAt_const u n).prodMk (dz u hu)
    change HasDerivWithinAt _ (q.field (n,z u)) _ _
    rw [(q.agrees _ (protected_orbit h nz dz u hu)).eq_of_nhds]
    exact d.hasDerivWithinAt
  rw [uIcc_of_le ht]
  exact Icc_subset_Ici_self

theorem Model.no_period (q : Model k E R (region m E R)) {n : ℝ} {x : Species}
    (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (stable : Robust.good (k,n,E,R)) (h : (n,x) ∈ initial k m E R)
    {t : ℝ} (ht : 0 < t) : q.flow t (n,x) ≠ (n,x) := by
  intro ret
  have hn : 0 < n := h.1
  obtain ⟨z,hz,dz,nz,_⟩ := initial_value k n E R hk hn.le he hr x (fun i => (h.2.2.1 i).le)
  obtain ⟨p,hp,st⟩ := stable
  have lim := st.1 z ⟨nz 0 le_rfl,fun e => (hn.ne' e).elim⟩ dz
  have cycle (i : ℕ) : q.flow (i*t) (n,x) = (n,x) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ,add_mul,one_mul,q.flow.map_add,ret,ih]
  have mul : Tendsto (fun i : ℕ => (i:ℝ)*t) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const ht
  have eq : (fun i : ℕ => z (i*t)) = fun _ => x := by
    ext i : 1
    have a := q.forward (show (n,z 0) ∈ initial k m E R by rwa [hz]) nz dz (i*t)
      (mul_nonneg (Nat.cast_nonneg _) ht.le)
    rw [hz,cycle] at a
    exact (congrArg Prod.snd a).symm
  have l : Tendsto (fun i : ℕ => z (i*t)) atTop (𝓝 p) := lim.comp mul
  rw [eq] at l
  have e : x = p := tendsto_nhds_unique tendsto_const_nhds l
  apply h.2.2.2.2
  change velocity k n E R x = 0
  rw [e]
  exact funext hp.2

#print axioms Model.no_period

end
end GlobalEnvZ.Variation
