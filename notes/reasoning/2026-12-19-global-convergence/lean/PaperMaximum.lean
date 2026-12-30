import PaperEnergy
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {c p r z y l a t : ℝ}

variable {e h Y P U s : ℝ}

private theorem peak_zero {V J W H η : ℝ} (pe : 0 < e) (pd : 0 < d)
    (ph : 0 ≤ H) (pv : 0 ≤ V) (pt : 0 < T) (slow : (26*T)^2*η^2*(14*T) < e*d^2)
    (upper : H ≤ 14*T*V) (work : W^2 ≤ (26*T)^2*V) (flux : |J| ≤ η*Real.sqrt (H/e))
    (cost : d*V ≤ W*J) : V = 0 := by
  by_contra ne
  have vp := pv.lt_of_ne (Ne.symm ne)
  have j := mul_self_le_mul_self (abs_nonneg _) flux
  rw [← pow_two,sq_abs,← pow_two,mul_pow,Real.sq_sqrt (div_nonneg ph pe.le)] at j
  have l := mul_self_le_mul_self (mul_pos pd vp).le cost
  rw [← pow_two,← pow_two,mul_pow,mul_pow] at l
  have cmp := l.trans (mul_le_mul work j (sq_nonneg J) (by positivity))
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ pe] at cmp
  linarith only [cmp,mul_lt_mul_of_pos_right slow (sq_pos_of_pos vp),
    mul_le_mul_of_nonneg_left upper (show 0 ≤ (26*T)^2*V*η^2 by positivity)]

set_option maxHeartbeats 3000000 in
theorem maximum_core (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hp : Growth.PositiveSteady k m E R v) (hv : v ∈ S)
    (pt : 0 < T) (pe : 0 < e) (pd : 0 < d)
    (pay : (k 9+k 10)/D/k 8 ≤ (v 0/3)^2/(10*B^2))
    (slow : (26*T)^2*(speed k E R)^2*(14*T) < e*d^2)
    (test : ∀ u ∈ S, let z := u-v
      OutputRange (v 0/3) B v z ∧
      (regularWork k (v 0/3) v z-e/(k 8*v 0)*z 7)^2 ≤ (26*T)^2*deviation z ∧
      d*deviation z ≤ regularCorrected k m D (e/(k 8*v 0)) v u ∧
      e*((mobile z)^2+(Cut.total z)^2) ≤ directEnergy k e v z ∧
      directEnergy k e v z ≤ 14*T*deviation z) : S.Subsingleton := by
  let G := fun u => directEnergy k e v (u-v)
  let ε := e/(k 8*v 0)
  have pl : 0 < v 0/3 := by have := hp.1 0; positivity
  have eq : velocity k m E R v = 0 := funext hp.2
  have tv := hs.totals v hv
  have cont : ContinuousOn G S := by
    intro u hu
    have py := (test u hu).1.1.1
    have ps := (test u hu).1.2.1
    have pp := add_pos (hp.1 6) pl
    apply ContinuousAt.continuousWithinAt
    unfold G directEnergy regularBase chain regularStore entropy mobile Cut.total
    fun_prop (disch := first | exact py.ne' | exact ps.ne' | exact pp.ne' | norm_num)
  have non (u) (hu : u ∈ S) : 0 ≤ G u :=
    le_trans (by positivity) (test u hu).2.2.2.1
  have peak (u) (hu : u ∈ S) (mx : ∀ w ∈ S, G w ≤ G u) : deviation (u-v) = 0 := by
    obtain ⟨box,bound,loss,_,up⟩ := test u hu
    have lim (w) (hw : w ∈ S) :
        (mobile (w-v))^2+(Cut.total (w-v))^2 ≤ G u/e := by
      rw [le_div_iff₀ pe,mul_comm]
      exact (test w hw).2.2.2.1.trans (mx w hw)
    have cap := (pool_transfer hk hm hs hp tv
      (fun w hw => Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact
        (le_add_of_nonneg_right (sq_nonneg _)).trans (lim w hw)))
      (fun w hw => Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact
        (le_add_of_nonneg_left (sq_nonneg _)).trans (lim w hw))) hu).2
    rw [← abs_of_pos (hk 7),← abs_mul] at cap
    refine peak_zero pe pd (non u hu) (by unfold deviation; positivity) pt slow up bound cap ?_
    obtain ⟨x,hx,mem,dx⟩ := hs.lift u hu
    have der := dx 0
    rw [hx] at der
    have dz : HasDerivAt (fun r => x r-v) (velocity k m E R u) 0 := der.sub_const v
    have dv : vel k m E R u v = velocity k m E R u := by simp [vel,eq]
    obtain ⟨b,dd,bd⟩ := strict_balance hk hm pl (by ring) pay (hp.1 6).le (hs.nonneg u hu 0) box
      (x := fun r => x r-v) (t := 0) (by rw [dv]; exact dz) (by rw [hx])
    have a (i : Fin 8) := hasDerivAt_pi.mp dz i
    have g : HasDerivAt (fun r => Cut.total (x r-v)*(x r-v) 7)
        (twist (u-v) (velocity k m E R u)) 0 := by
      have f := ((a 6).add (a 7)).mul (a 7)
      simp only [Pi.add_apply,hx] at f
      exact f
    have loc : IsLocalMax (fun t => G (x t)) 0 := by
      apply Eventually.of_forall
      intro t
      dsimp only
      rw [hx]
      exact mx _ (mem t)
    have zero := loc.hasDerivAt_eq_zero (dd.sub (g.const_mul ε))
    rw [twist_eq eq] at zero
    unfold regularCorrected at loss
    unfold ε at zero
    dsimp only at loss zero
    linarith only [zero,bd,loss]
  obtain ⟨u,hu,mx⟩ := hs.compact.exists_isMaxOn ⟨v,hv⟩ cont
  have top : G u ≤ 0 := by
    have h := (test u hu).2.2.2.2
    rw [peak u hu (fun w hw => mx hw),mul_zero] at h
    exact h
  have all (w) (hw : w ∈ S) : deviation (w-v) = 0 :=
    peak w hw fun _ hy => (mx hy).trans (top.trans (non _ hw))
  have mag (w) (hw : w ∈ S) : mobile (w-v) = 0 ∧ Cut.total (w-v) = 0 := by
    have h := ((test w hw).2.2.2.1.trans (mx hw)).trans top
    have b := nonpos_of_mul_nonpos_right h pe
    constructor <;> apply sq_eq_zero_iff.mp <;> linarith only [b,sq_nonneg (mobile (w-v)),sq_nonneg (Cut.total (w-v))]
  have same (w) (hw : w ∈ S) : w = v := by
    have l := (pool_transfer hk hm hs hp tv (M:=0)
      (fun z hz => by rw [(mag z hz).1,abs_zero])
      (fun z hz => by change |Cut.total (z-v)| ≤ 0; rw [(mag z hz).2,abs_zero]) hw).1
    exact deviation_zero ⟨hs.nonneg _ hw,hs.totals _ hw⟩ ⟨hs.nonneg _ hv,tv⟩ (all w hw)
      (abs_nonpos_iff.mp l)
  exact fun _ h _ j => (same _ h).trans (same _ j).symm

#print axioms maximum_core
end
end GlobalEnvZ.Crossing.Net.SlowCore
