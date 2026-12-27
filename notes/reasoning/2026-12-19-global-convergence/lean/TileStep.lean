import TileData
import FaceBox

namespace GlobalEnvZ.Priced.Face
open Nine Flow Set Delivery
noncomputable section

set_option maxHeartbeats 1300000 in
def forward (r : Map) : X →L[ℝ] X :=
  LinearMap.toContinuousLinearMap {
    toFun := step r
    map_add' := by
      intro x y
      ext i
      fin_cases i <;> simp [step,field,bind,B,Z,P,U,Q,H,vec,-mul_eq_zero] <;> ring!
    map_smul' := by
      intro c x
      ext i
      fin_cases i <;> simp [step,field,bind,B,Z,P,U,Q,H,vec,-mul_eq_zero] <;> ring! }

theorem forward_lift (r : Map) (v : Row) :
    forward r (lift v) = (80000:ℝ)⁻¹ • lift (r.direct v) := by
  change step r _ = _
  ext i
  fin_cases i <;> simp [step,field,bind,B,Z,P,U,Q,H,vec,lift,Map.direct,-mul_eq_zero] <;> ring

variable {s L J G : ℝ} {a b : Map}

theorem direct (p : Delivery.Family) (hs : s ∈ Icc (0:ℝ) 1) (h : Direct p.data a b) :
    Safe (p.data.ball s) ((1-s) • field a + s • field b) := by
  let T := (1-s) • forward a + s • forward b
  have ht (v : X) : T v = (1-s) • forward a v + s • forward b v := rfl
  have he (v : Row) : T (lift v) =
      (1-s) • ((↑(80000:ℕ):ℝ)⁻¹ • lift (a.direct v)) +
      s • ((↑(80000:ℕ):ℝ)⁻¹ • lift (b.direct v)) := by
    rw [ht,forward_lift,forward_lift]
    norm_num
  have keep := p.data.preserve_pair s p.ok hs (p.body hs) (m := 80000) (by norm_num)
    (fun side => if side then b.direct else a.direct) h T he
  refine ⟨1/80000,by norm_num,fun x hx => ?_⟩
  convert keep x hx using 1
  change _ = (1-s) • step a x + s • step b x
  simp only [step,Pi.smul_apply,Pi.add_apply]
  module

def tileCorner (p : Delivery.Family) (j g l k : ℕ) :=
  Direct p.data ⟨800,j,g,l,0,0,0⟩ ⟨800,j,g,k,0,0,0⟩

theorem tilePoint (p : Delivery.Family) {j g l k : ℕ} (hs : s ∈ Icc (0:ℝ) 1)
    (eq : L = (1-s)*((l:ℝ)/800)+s*((k:ℝ)/800)) (h : tileCorner p j g l k) :
    Safe (p.data.ball s) (B L + ((j:ℝ)/800) • Z + ((g:ℝ)/800) • P) := by
  have e : B L = B 0 + L • bind := by
    funext x
    ext i
    fin_cases i <;> simp [B,bind,vec] <;> ring
  convert (direct p hs h).scale (by norm_num : (0:ℝ) ≤ 1/800) using 1
  rw [e,eq]
  norm_num [field]
  module

#print axioms tilePoint
end
end GlobalEnvZ.Priced.Face
