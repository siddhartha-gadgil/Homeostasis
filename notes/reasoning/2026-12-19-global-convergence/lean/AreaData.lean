import ConvexFlow
import LeanTheory.Certificates.KernelFact

namespace GlobalEnvZ.Area
abbrev Index := Fin 15
abbrev Space := Index → ℝ
abbrev Row := Index → ℤ
abbrev Terms := List (ℕ × ℤ)

structure Data where
  n : ℕ
  v : ℕ → Row
  price : ℕ → ℤ

namespace Data
variable (d : Data)

def total : Terms → Row
  | [] => 0
  | (i,a)::w => fun j => a*d.v i j + total w j

def cost : Terms → ℤ
  | [] => 0
  | (i,a)::w => |a| * d.price i + cost w

def valid (w : Terms) := w.all fun a => a.1 < d.n

def span (i : Index) (a : ℕ) (w : Terms) : Bool :=
  0 < a && d.valid w && (List.finRange 15).all fun j =>
    d.total w j == if j = i then (a : ℤ) else 0

def Spans := ∀ i : Index, ∃ a w, d.span i a w = true

def good (i : ℕ) (r : Row) (a : ℕ) (w : Terms) : Bool :=
  0 < a && d.valid w && d.cost w ≤ (a:ℤ)*2000*d.price i &&
    (List.finRange 15).all fun j => d.total w j == (a:ℤ)*r j

def Verified (f : Row → Row) := ∀ i, i < d.n → ∃ a w, d.good i (f (d.v i)) a w = true

end Data
end GlobalEnvZ.Area
