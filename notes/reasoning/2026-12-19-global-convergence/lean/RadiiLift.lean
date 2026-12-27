import RadiiGap
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M N d L : ℝ} {x p : Species} {S : Set Species}

def node (z : Species) : Six := fun i => coord 1 z i.castSucc
def stock (z : Species) := z 0+z 7

def Frame.rates (h : Frame k m M N d L) (hx : 0 ≤ x) (hp : 0 ≤ p) : Rates :=
  ⟨k 4,k 5*x 4,k 5*p 3,k 6,k 7,k 8*x 0,k 9,k 8*p 6,k 10,
    (h.pos 4).le,mul_nonneg (h.pos 5).le (hx 4),mul_nonneg (h.pos 5).le (hp 3),
    (h.pos 6).le,(h.pos 7).le,mul_nonneg (h.pos 8).le (hx 0),(h.pos 9).le,
    mul_nonneg (h.pos 8).le (hp 6),(h.pos 10).le⟩

theorem Frame.rows (h : Frame k m M N d L) (hx : 0 ≤ x) (hp : 0 ≤ p)
    (tx : envzCons x = envzCons p) (i : Fin 6) :
    node (velocity k m E R x - velocity k m E R p) i =
      flow k (h.rates hx hp) (node (x-p)) (stock (x-p)) i -
      m*node (x-p) i - k 4*(x 2-p 2) := by
  have a := congrFun tx 0
  have b := congrFun tx 1
  simp [envzCons] at a b
  have z : x 1 = p 0+p 1+p 2+p 3+p 5+p 7-x 0-x 2-x 3-x 5-x 7 := by linarith
  have r : x 4 = p 4+p 5+p 6+p 7-x 5-x 6-x 7 := by linarith
  fin_cases i <;> simp [node,coord,flow,rates,stock,velocity,envz_field] <;>
    simp only [z,r] <;> ring

theorem stock_row (tx : envzCons x = envzCons p) :
    stock (velocity k m E R x - velocity k m E R p) =
      k 1*(node (x-p) 3-node (x-p) 0)+k 0*(node (x-p) 4-node (x-p) 5)-
      (m+k 0+k 1)*stock (x-p) := by
  have a := congrFun tx 0
  simp [envzCons] at a
  have z : x 1 = p 0+p 1+p 2+p 3+p 5+p 7-x 0-x 2-x 3-x 5-x 7 := by linarith
  simp [node,coord,stock,velocity,envz_field,z]
  ring

theorem equal (tx : envzCons x = envzCons p) (hs : stock (x-p) = 0)
    (mx : ∀ i j, node (x-p) i-node (x-p) j ≤ 0) : x = p := by
  apply Width.injective (t := 1) one_pos tx
  have e (i : Fin 7) : ∃ j : Fin 6, coord 1 (x-p) i = node (x-p) j := by
    fin_cases i
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨5,rfl⟩
    exact ⟨5,by simp [node,coord,stock] at hs ⊢; linarith⟩
  intro i j
  obtain ⟨a,ea⟩ := e i
  obtain ⟨b,eb⟩ := e j
  rw [ea,eb]
  exact mx a b

#print axioms Frame.rows
#print axioms stock_row
end
end GlobalEnvZ.Width.Radii
