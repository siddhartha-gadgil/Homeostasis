import RadiiFiveGap
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d : ℝ} {x p : Species} {S : Set Species}

theorem five_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (cost : k 2*((k 0+k 1)/(m+k 0+k 1))+k 10 ≤ m) : Robust.good (k,m,E,R) := by
  obtain ⟨p,hp,_⟩ := Growth.unique_equilibrium hk hm he hr
  apply Robust.good_of_isolated (show Robust.valid (k,m,E,R) from ⟨hk,hm,he,hr⟩)
  intro S hc v hv w hw
  have h := Area.of_core hc ⟨v,hv⟩
  let f (q : Five × Five) (y : Species) := node (y-p) q.1-node (y-p) q.2
  have c (q : Five × Five) : Continuous (f q) := by unfold f node coord; fun_prop
  choose y hy best using fun q => h.compact.exists_isMaxOn h.ne (c q).continuousOn
  have : Nonempty Five := ⟨⟨0,by simp⟩⟩
  obtain ⟨⟨i,j⟩,hq⟩ := Finite.exists_max (fun q => f q (y q))
  let x := y (i,j)
  have hx : x ∈ S := hy _
  let s := node (x-p) i-node (x-p) j
  have box (z) (hz : z ∈ S) (a b : Five) : node (z-p) a-node (z-p) b ≤ s :=
    (best (a,b) hz).trans (hq (a,b))
  have ns : 0 ≤ s := by simpa using box x hx i i
  have upper := stock_peak hk hm h hp ns 1 (by
    intro z hz l hl
    have e : l ≠ 4 := by rintro rfl; simp at hl
    simpa using box z hz ⟨3,by simp⟩ ⟨l,e⟩)
  have lower := stock_peak hk hm h hp ns (-1) (by
    intro z hz l hl
    have e : l ≠ 4 := by rintro rfl; simp at hl
    simpa using box z hz ⟨l,e⟩ ⟨3,by simp⟩)
  have tx (z) (hz : z ∈ S) := (h.totals _ hz).trans (Critical.equilibrium_totals hm p hp.2).symm
  suffices small : s ≤ 0 by
    suffices all : ∀ z ∈ S, z = p from (all v hv).trans (all w hw).symm
    intro z hz
    have u := upper z hz
    have l := lower z hz
    apply equal (tx z hz) (by linarith only [u.1,l.1,small])
    have rep (a : Fin 6) : ∃ b : Five, node (z-p) a = node (z-p) b := by
      by_cases qa : a = 4
      · refine ⟨⟨5,by simp⟩,?_⟩
        simp [qa,node,coord]
        linarith only [u.2.1,l.2.1,small]
      exact ⟨⟨a,qa⟩,rfl⟩
    intro a b
    obtain ⟨aa,ea⟩ := rep a
    obtain ⟨bb,eb⟩ := rep b
    rw [ea,eb]
    exact (box z hz aa bb).trans small
  by_contra! ps
  have cp := add_pos (add_pos hm (hk 0)) (hk 1)
  let t := (k 0+k 1)/(m+k 0+k 1)*s
  have pt : 0 < t := mul_pos (div_pos (add_pos (hk 0) (hk 1)) cp) ps
  have te : (m+k 0+k 1)*t = (k 0+k 1)*s := by unfold t; rw [← mul_assoc,mul_div_cancel₀ _ cp.ne']
  have xs : |stock (x-p)| ≤ t := by
    rw [abs_le]
    constructor <;> apply le_of_mul_le_mul_left _ cp <;>
      linarith only [te,(upper x hx).2.2.2.1,(lower x hx).2.2.2.1]
  have hs : |node (x-p) 4-node (x-p) 5| < s := by
    rw [show node (x-p) 4-node (x-p) 5 = x 7-p 7 by simp [node,coord],abs_lt]
    constructor <;> linarith only [(upper x hx).2.2.1 ps,(lower x hx).2.2.1 ps]
  have money : k 2*t+k 10*s ≤ m*s := by unfold t; linarith only [mul_le_mul_of_nonneg_right cost ns]
  have xp : 0 ≤ p := fun a => (hp.1 a).le
  have gap := five_gap hk ((frame hk hm).rates (h.nn _ hx) xp) _ ps pt xs hs money i j (box x hx) rfl
  obtain ⟨z,hz,hd,stay⟩ := h.curve x hx
  have peak : IsLocalMax (fun r => node (z r-p) i-node (z r-p) j) 0 := by
    filter_upwards [stay] with r hr'
    change node (z r-p) i-node (z r-p) j ≤ node (z 0-p) i-node (z 0-p) j
    rw [hz]
    exact box _ hr' i j
  have diff := hasDerivAt_pi.mp (coord_deriv hd p 1)
  have e := peak.hasDerivAt_eq_zero ((diff i.val.castSucc).sub (diff j.val.castSucc))
  have rows := (frame hk hm).rows (E := E) (R := R) (h.nn _ hx) xp (tx _ hx)
  simp only [show velocity k m E R p = 0 from funext hp.2,sub_zero] at rows
  unfold s at gap
  unfold node at *
  linarith only [gap,e,rows i,rows j]

theorem sum_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (cost : k 2+k 10 ≤ m) : Robust.good (k,m,E,R) := by
  apply five_global hk hm he hr
  have cp := add_pos (add_pos hm (hk 0)) (hk 1)
  have q : (k 0+k 1)/(m+k 0+k 1) ≤ 1 := (div_le_one cp).mpr (by linarith)
  linarith only [cost,mul_le_mul_of_nonneg_left q (hk 2).le]

#print axioms five_global
#print axioms sum_global
end
end GlobalEnvZ.Width.Radii
