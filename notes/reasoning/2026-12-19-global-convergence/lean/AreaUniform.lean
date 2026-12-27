import AreaSpeed
namespace GlobalEnvZ.Area
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section

variable {S : Set Species} {k : Nine.Rates} {m E R : ℝ}

/-- The radius uses the gauge. The actual displacement has norm δ. -/
def offset (r : ℝ) (u w : X) := r / score u w
def slopeAt (k : Nine.Rates) (m : ℝ) (x y : Species) (v : X) :=
  Nine.secant k x y v - m • v

def regular (k : Nine.Rates) (m E R r : ℝ) (x v : Species) :=
  let u := motion k m E R x
  let δ := offset r u (pick v)
  Ready m δ u (slopeAt k m x x u) (pick v)
    (slopeAt k m x (x + δ • v) (pick v)) (slopeAt k m x x (pick v))

theorem slope_cont (k : Nine.Rates) (m : ℝ) :
    Continuous (fun p : Species × Species × X => slopeAt k m p.1 p.2.1 p.2.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [slopeAt,Nine.secant,frozen_apply,Nine.base,update,vec,Matrix.vecHead,Matrix.vecTail] <;> fun_prop

theorem near_regular {x v : Species} (hm : 0 < m)
    (hu : motion k m E R x ≠ 0) (hv : v ∈ directions) :
    ∀ᶠ p : ℝ × Species × Species in 𝓝 (0,x,v), regular k m E R p.1 p.2.1 p.2.2 := by
  let L := 𝓝 ((0:ℝ),x,v)
  have h : Tendsto id L (𝓝 ((0:ℝ),x,v)) := tendsto_id
  have hx := h.snd_nhds.fst_nhds
  have hy := h.snd_nhds.snd_nhds
  have hU := (motion_cont k m E R).continuousAt.tendsto.comp hx
  have hW := pick_cont.continuousAt.tendsto.comp hy
  have hd := h.fst_nhds.div (score_cont.continuousAt.tendsto.comp (hU.prodMk_nhds hW))
    (score_pos hu (pick_ne hv)).ne'
  rw [zero_div] at hd
  have hz := hx.add (hd.smul hy)
  rw [zero_smul,add_zero] at hz
  have hs := slope_cont k m
  have hc := hs.continuousAt.tendsto.comp (hx.prodMk_nhds (hx.prodMk_nhds hU))
  have ha := hs.continuousAt.tendsto.comp (hx.prodMk_nhds (hx.prodMk_nhds hW))
  have hb := hs.continuousAt.tendsto.comp (hx.prodMk_nhds (hz.prodMk_nhds hW))
  exact ready_near hm hu (pick_ne hv) hd hU hc hW hb ha

theorem uniform_regular (hm : 0 < m) (hs : IsCompact S)
    (hu : ∀ x ∈ S, motion k m E R x ≠ 0) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ x ∈ S, ∀ v ∈ directions, regular k m E R r x v := by
  let good := {p : ℝ × Species × Species | regular k m E R p.1 p.2.1 p.2.2}
  have sub : ({0} : Set ℝ) ×ˢ (S ×ˢ directions) ⊆ interior good := by
    rintro ⟨r,x,v⟩ ⟨(rfl : r = 0),hx,hv⟩
    exact mem_interior_iff_mem_nhds.mpr (near_regular hm (hu x hx) hv)
  obtain ⟨U,V,ho,_,hz,hv,h⟩ := generalized_tube_lemma isCompact_singleton
    (hs.prod directions_compact) isOpen_interior sub
  filter_upwards [ho.mem_nhds (hz (mem_singleton 0))] with r hr x hx v hw
  exact interior_subset (h (show (r,x,v) ∈ U ×ˢ V from ⟨hr,hv ⟨hx,hw⟩⟩))

theorem gap_zero (k : Nine.Rates) (m E R : ℝ) (x : Species) : gap k m E R x x = 0 := by
  have z : pick 0 = 0 := by ext i; fin_cases i <;> simp [pick,vec]
  have w (u : X) : wedge u 0 = 0 := by ext; simp [wedge]
  simp [gap,score,z,w]

theorem separate {p : Species} (hs : IsCompact S) (hne : S.Nonempty)
    (hu : ∀ x ∈ S, motion k m E R x ≠ 0)
    (ht : ∀ x ∈ S, envzCons x = envzCons p) (hp : p ∉ S) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ x ∈ S, r < gap k m E R x p := by
  have h : Continuous (fun x => gap k m E R x p) :=
    by simpa only [Function.comp_def,Function.uncurry,id_eq] using
      (gap_cont k m E R).comp (continuous_id.prodMk (continuous_const (y := p)))
  obtain ⟨x,hx,lo⟩ := hs.exists_isMinOn hne h.continuousOn
  have hn : pick (p-x) ≠ 0 := by
    intro he
    have z := pick_eq (x := p-x) (by rw [map_sub,ht x hx,sub_self]) he
    exact hp ((sub_eq_zero.mp z).symm ▸ hx)
  have pos : 0 < gap k m E R x p := score_pos (hu x hx) hn
  filter_upwards [gt_mem_nhds pos] with r hr y hy using lt_of_lt_of_le hr (lo hy)

#print axioms uniform_regular
#print axioms separate

end
end GlobalEnvZ.Area
