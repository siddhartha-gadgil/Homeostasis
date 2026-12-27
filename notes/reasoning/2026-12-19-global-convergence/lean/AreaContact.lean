import AreaUniform
import AreaTube
namespace GlobalEnvZ.Area
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section

variable {k : Nine.Rates} {m E R t δ r : ℝ} {S : Set Species} {x v : Species} {z : ℝ → Species}

theorem pick_sub (x y : Species) : pick (x-y) = pick x - pick y := by
  ext i
  fin_cases i <;> simp [pick,vec]
  ring

theorem pick_path {y : ℝ → Species} {u : Species} (h : HasDerivAt y u t) :
    HasDerivAt (fun s => pick (y s)) (pick u) t := by
  simpa only [sub_zero] using pick_deriv h 0

theorem unit_gap (k : Nine.Rates) (m E R : ℝ) {y : Species} (hd : 0 < δ)
    (he : y-x = δ • v) :
    gap k m E R x y = δ*score (motion k m E R x) (pick v) := by
  rw [gap,he,pick_smul,score_scale _ _ hd.le]

theorem unit_contact (hr : 0 < r) (h : gap k m E R x (z t) = r)
    (ht : envzCons (z t) = envzCons x) :
    ∃ v ∈ directions, ∃ δ : ℝ, 0 < δ ∧ z t-x = δ • v ∧
      offset r (motion k m E R x) (pick v) = δ := by
  have hn : z t-x ≠ 0 := by
    intro e
    rw [sub_eq_zero.mp e,gap_zero] at h
    exact hr.ne h
  let d := z t-x
  have pos : 0 < ‖d‖ := norm_pos_iff.mpr hn
  have eq : d = ‖d‖ • (‖d‖⁻¹ • d) := (smul_inv_smul₀ pos.ne' d).symm
  refine ⟨‖d‖⁻¹ • d,⟨?_,?_⟩,‖d‖,pos,eq,?_⟩
  · simp [d,map_sub,ht]
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ pos.ne']
  · have e := (unit_gap k m E R (y := z t) (x := x) pos eq).symm.trans h
    apply (div_eq_iff (right_ne_zero_of_mul (e.trans_ne hr.ne'))).mpr
    exact e.symm

theorem difference_path {y : ℝ → Species} {q : ℝ}
    (hz : HasDerivAt z (velocity k m E R (z t)) t)
    (hy : HasDerivAt y ((1+δ*q) • velocity k m E R (y t)) t)
    (hd : 0 < δ) (he : z t-y t = δ • v) (ht : envzCons (z t) = envzCons (y t)) :
    HasDerivAt (fun s => δ⁻¹ • pick (z s-y s))
      (slopeAt k m (y t) (z t) (pick v) - q • motion k m E R (y t)) t := by
  have d := (pick_path (hz.sub hy)).const_smul δ⁻¹
  have e := difference k m E R ht
  rw [he,pick_smul,map_smul,pick_sub] at e
  convert d using 1
  rw [pick_sub,pick_smul]
  unfold motion slopeAt
  rw [add_smul,one_smul,sub_add_eq_sub_sub,e,smul_comm m δ,← smul_sub,
    mul_smul,← smul_sub,inv_smul_smul₀ hd.ne']

theorem reference_path (hs : Critical.Core k m E R S) (hx : x ∈ S) (t a : ℝ) :
    ∃ y : ℝ → Species, y t = x ∧ (∀ s, y s ∈ S) ∧
      HasDerivAt y (a • velocity k m E R (y t)) t ∧
      HasDerivAt (fun s => motion k m E R (y s))
        (a • slopeAt k m x x (motion k m E R x)) t := by
  obtain ⟨g,hg,hmem,hd⟩ := hs.lift x hx
  have h := velocity_variation (hd 0) (fun s => hs.totals _ (hmem s))
  unfold Variation at h
  have e : HasDerivAt (fun s => a*(s-t)) a t := by
    simpa using ((hasDerivAt_id' t).sub_const t).const_mul a
  refine ⟨fun s => g (a*(s-t)),by simp [hg],fun _ => hmem _,?_,?_⟩
  · have dg := hd (a*(t-t))
    simpa only [Function.comp_def] using dg.scomp t e
  · rw [← show a*(t-t) = 0 by ring] at h
    simpa [Function.comp_def,slopeAt,motion,hg] using h.scomp t e

theorem move_inward (hs : Critical.Core k m E R S) (hm : 0 < m)
    (hx : x ∈ S) (hu : motion k m E R x ≠ 0)
    (hf : Controls Cert.data.ball (Nine.secant k x x))
    (hz : HasDerivAt z (velocity k m E R (z t)) t)
    (ht : envzCons (z t) = ![E,R])
    (hr : 0 < r) (h : gap k m E R x (z t) = r)
    (reg : ∀ v ∈ directions, regular k m E R r x v) :
    ∀ᶠ s in 𝓝[>] t, z s ∈ tube S (gap k m E R) r := by
  have same := ht.trans (hs.totals x hx).symm
  obtain ⟨v,hv,δ,hd,he,hoff⟩ := unit_contact hr h same
  let u := motion k m E R x
  let c := slopeAt k m x x u
  let B := slopeAt k m x (z t) (pick v)
  let q := adjust (2*m) δ u c (pick v) B
  obtain ⟨y,hy,hmem,dy,du⟩ := reference_path hs hx t (1+δ*q)
  have dw := difference_path hz dy hd (v := v) (by rw [hy]; exact he) (by rw [hy]; exact same)
  let U := fun s => motion k m E R (y s)
  let W := fun s => δ⁻¹ • pick (z s-y s)
  have eu : U t = u := by simp only [U,hy,u]
  have ew : W t = pick v := by simp only [W,hy,he,pick_smul,inv_smul_smul₀ hd.ne']
  have rd := reg v hv
  unfold regular at rd
  dsimp only at rd
  rw [hoff,show x + δ • v = z t by rw [← he]; abel] at rd
  have dd : HasDerivAt W (B-q • U t) t := by
    rw [eu]
    rw [hy] at dw
    exact dw
  have step := adjusted_step (x := U) (y := W) hm hf du dd
    (by rw [eu]; rfl) (by rw [eu,ew]; exact rd.1) (by rw [eu,ew])
    (by rw [eu,ew]; exact score_pos hu (pick_ne hv)) (by rw [eu,ew]; exact rd.2)
  rw [eu,ew] at step
  filter_upwards [step] with s hstep
  refine ⟨y s,hmem s,?_⟩
  have eq : z s-y s = δ • (δ⁻¹ • (z s-y s)) := (smul_inv_smul₀ hd.ne' _).symm
  rw [unit_gap _ _ _ _ hd eq,pick_smul,← h,unit_gap _ _ _ _ hd he]
  exact mul_le_mul_of_nonneg_left hstep.le hd.le

#print axioms move_inward

/-- No compact core without equilibria can meet the closure of a basin if
the area certificate is valid throughout that core. -/
theorem core_exclusion (hs : Critical.Core k m E R S) (hm : 0 < m)
    (hu : ∀ x ∈ S, velocity k m E R x ≠ 0)
    (hf : ∀ x ∈ S, Controls Cert.data.ball (Nine.secant k x x))
    {p : Species} (hp : velocity k m E R p = 0) (ht : envzCons p = ![E,R])
    {B : Set Species}
    (paths : ∀ y ∈ B, ∃ z : ℝ → Species, z 0 = y ∧ ContinuousOn z (Ici 0) ∧
      Tendsto z atTop (𝓝 p) ∧ ∀ t, 0 ≤ t → envzCons (z t) = ![E,R] ∧
        HasDerivAt z (velocity k m E R (z t)) t) :
    Disjoint S (closure B) := by
  rcases S.eq_empty_or_nonempty with h|hne
  · simp [h]
  have hn : ∀ x ∈ S, motion k m E R x ≠ 0 := by
    intro x hx e
    exact hu x hx (pick_eq (velocity_totals k m E R x (hs.totals x hx)) e)
  have a := uniform_regular hm hs.compact hn
  have b := separate (p := p) hs.compact hne hn
    (fun x hx => (hs.totals x hx).trans ht.symm) (fun hx => hu p hx hp)
  obtain ⟨r,⟨reg,sep⟩,hr⟩ := ((a.and b).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ))) |>.and self_mem_nhdsWithin).exists
  apply exclude_basin hs.compact (gap_cont k m E R) hr (fun x _ => gap_zero _ _ _ _ x) sep
  intro y hy
  obtain ⟨z,hz,c,lim,h⟩ := paths y hy
  exact ⟨z,hz,c,lim,fun t h0 x hx he =>
    move_inward hs hm hx (hn x hx) (hf x hx) (h t h0).2 (h t h0).1 hr he (reg x hx)⟩

#print axioms core_exclusion

def basin (k : Nine.Rates) (m E R : ℝ) (p : Species) : Set Species :=
  {y | ∃ z : ℝ → Species, z 0 = y ∧ Tendsto z atTop (𝓝 p) ∧
    ∀ t, 0 ≤ t → 0 ≤ z t ∧ envzCons (z t) = ![E,R] ∧
      HasDerivAt z (velocity k m E R (z t)) t}

open Priced.Equal (rates)

/-- A compact invariant set in the closure of the physical basin must
contain an equilibrium under any of the three peak tests. -/
theorem basin_core {b I J l : ℝ} (hb : 0 ≤ b) (hi : 0 ≤ I) (hj : J ∈ Icc (0:ℝ) (1/20))
    (hl : 0 < l) (hm : 0 < m)
    (test : PeakTest J l m E R ∨ l*(m*E+J*min (min E R) (b*E*R/(I+J+m))) ≤ 2/17)
    {p : Species} (hp : velocity (rates b I J l) m E R p = 0) (ht : envzCons p = ![E,R])
    (hs : Critical.Core (rates b I J l) m E R S)
    (meet : (S ∩ closure (basin (rates b I J l) m E R p)).Nonempty) :
    ∃ x ∈ S, velocity (rates b I J l) m E R x = 0 := by
  by_contra! bad
  have h := of_core hs (meet.mono inter_subset_left)
  have peak : ∀ x ∈ S, l*x 6 ≤ 2 := by
    rcases test with a|a
    · exact h.bound hl hm ⟨hj.1,by linarith [hj.2]⟩ a
    exact h.sharp hl hm hb hj.1 (by linarith [hj.1]) a
  obtain ⟨x,hx,hc⟩ := meet
  refine Set.disjoint_left.mp (core_exclusion (B := basin (rates b I J l) m E R p) hs hm bad
    (fun y hy => controls hb hi hj hl.le _ _ (h.nn y hy) (h.nn y hy) (peak y hy)) hp ht ?_) hx hc
  rintro y ⟨z,hz,lim,d⟩
  exact ⟨z,hz,fun t ht => (d t ht).2.2.continuousAt.continuousWithinAt,lim,
    fun t ht => (d t ht).2⟩

#print axioms basin_core

end
end GlobalEnvZ.Area
