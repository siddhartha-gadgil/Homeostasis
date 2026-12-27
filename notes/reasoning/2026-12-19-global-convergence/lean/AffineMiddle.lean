import AffineOperators
import CaptureFamily0
import CaptureFamily1
import CaptureFamily2

namespace GlobalEnvZ.Priced
open Nine Set LeanTheory.CRN.Design
open Nucleotide (sample sample_order)
open Regulator (driven driven_eq drivenMap)
noncomputable section

def first : Family 4 21 := ⟨Family0.data,Family0.positive,by change 0 < 173; norm_num,
  axes _ rfl rfl,Family0.complete⟩
def second : Family 21 48 := ⟨Family1.data,Family1.positive,by change 0 < 173; norm_num,
  axes _ rfl rfl,Family1.complete⟩
def third : Family 48 78 := ⟨Family2.data,Family2.positive,by change 0 < 173; norm_num,
  axes _ rfl rfl,Family2.complete⟩

variable {b I l E R m : ℝ} {x : Species}

theorem Family.safe {lo hi : ℕ} (p : Family lo hi) (h₀ : lo < hi)
    (hb : 0 < b) (hi' : 0 < I) (hl : 0 < l) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (he : (1-s)/15 = l*x 6) (hg : b*x 4 ∈ Icc ((lo:ℝ)/60) ((hi:ℝ)/60))
    (y : Species) (hy : 0 ≤ y) :
    Flow.Safe (p.data.ball s) (oriented true (sample b I l) x y) := by
  have h := p.base_safe hs h₀ hg
  rw [he] at h
  have hc := (p.body hs).cv
  have safe (j : ℕ) (hj : j < 5) :
      Flow.Safe (p.data.ball s) (fun z => op lo hi j s z-z) := by
    refine ⟨1,one_pos,fun z hz => ?_⟩
    simpa using p.keep hs j hj z hz
  have h₁ := (safe 0 (by norm_num)).scale (mul_nonneg hb.le (hy 3))
  have h₂ := (safe 1 (by norm_num)).scale hi'.le
  have h₃ := (safe 2 (by norm_num)).scale (mul_nonneg hl.le (hy 0))
  have eq : (oriented true (sample b I l) x y : X → X) =
      (core (l*x 6) (b*x 4) : X → X) +
      (b*y 3) • (fun z => projection 1 z-z) + I • (fun z => clear z-z) +
      (l*y 0) • (fun z => projection 2 z-z) := by
    funext z
    have ec : clear z = vec (z 0) (z 1) (z 2) (z 3) (z 4) 0 := rfl
    change drivenMap (sample b I l) (l*x 6) (b*x 4) z +
      (b*y 3) • (projection 1 z-z) + (l*y 0) • (projection 2 z-z) = _
    simp only [Pi.add_apply,Pi.smul_apply,core,driven_eq,ec]
    ext i
    fin_cases i <;> simp [driven,vec,sample,K,-mul_eq_zero] <;> ring!
  rw [eq]
  exact Flow.Safe.add hc (Flow.Safe.add hc (Flow.Safe.add hc h h₁) h₂) h₃

def Supports (k : Nine.Rates) (x : Species) :=
  ∃ q : Witness k, ∀ y, 0 ≤ y → Flow.Safe q.ball (oriented true k x y)

theorem covers (hb : 0 < b) (hi : 0 < I) (hl : 0 < l) (hm : 0 ≤ m)
    (hx : Growth.PositiveSteady (sample b I l) m E R x) :
    Supports (sample b I l) x := by
  let k := sample b I l
  have ok := sample_order hb hi hl
  have outer (Q : ℝ) (hq : Nucleotide.Works k (b*x 4) Q) : Supports k x := by
    let q := ok.make (mul_pos hb (hx.1 4)) hq
    exact ⟨q.witness,q.safeAt hm hx rfl⟩
  by_cases slow : b*x 4 ≤ 4/60
  · exact outer (1/2) (Nucleotide.slow hi (by linarith) (by linarith))
  by_cases fast : 78/60 ≤ b*x 4
  · exact outer (8/5) (Nucleotide.fast hi (by linarith) (by linarith))
  let r := ok.regulator.config (le_refl (Regulator.G k))
  have bound : l*x 6 ≤ 1/15 := by
    have ht := capture ok.pos hm hx r.test.old.ja r.test.old.flux
    norm_num [sample,cap] at ht
    linarith
  let s := 1-15*(l*x 6)
  have hs : s ∈ Icc (0:ℝ) 1 := by
    unfold s
    constructor <;> linarith [mul_pos hl (hx.1 6)]
  have eq : (1-s)/15 = l*x 6 := by unfold s; ring
  have middle {i j : ℕ} (p : Family i j) (hij : i < j)
      (hg : b*x 4 ∈ Icc ((i:ℝ)/60) ((j:ℝ)/60)) : Supports k x := by
    exact ⟨{ r.witness with ball := p.data.ball s, body := p.body hs },
      p.safe hij hb hi hl hs eq hg⟩
  rcases le_total (b*x 4) (21/60) with e|e
  · exact middle first (by norm_num) (by constructor <;> norm_num <;> linarith)
  rcases le_total (b*x 4) (48/60) with f|f
  · exact middle second (by norm_num) (by constructor <;> norm_num <;> linarith)
  exact middle third (by norm_num) (by constructor <;> norm_num <;> linarith)

#print axioms covers
end
end GlobalEnvZ.Priced
