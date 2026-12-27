import DeliveryRule
namespace GlobalEnvZ.Priced.Moving
open Nine
noncomputable section

/-- At s = 2/J the endpoint columns interpolate in the complex coordinate. -/
structure Frame where
  start : ℕ → Row
  finish : ℕ → Row
  n : ℕ
  fixed : ℕ

namespace Frame
variable (p : Frame)

def data (s : Bool) : Data := ⟨p.n,if s then p.finish else p.start,fun _ _ => 1⟩

def matchCols (i : ℕ) : Bool :=
  (List.finRange 6).all (fun j => if j = 5 then
    (if i < p.fixed then p.start i j == p.finish i j else p.start i j == 0)
    else p.start i j == p.finish i j)

def image (i j : ℕ) (s : Bool) : Row :=
  let x := (p.data s).v i
  let a := x 0
  let z := x 1
  let t := x 2
  let h := x 3
  let w := x 4
  let c := x 5
  let cp := -a-z-t-h
  let rel := 2*p.finish i 5
  let binding := if j = 5 then a else 0
  match j with
  | 0 => ![100*(a+h+w),100*z,100*t,-100*w,100*w,100*c]
  | 1 => ![100*a,100*z,100*t,100*h,100*w,100*w]
  | 2 => ![100*a,100*z,100*t,100*h,100*w,100*cp]
  | 3 => ![100*a,100*z,100*t,100*h,100*w,if s then 50*cp else 0]
  | 6 => ![97*a,98*z,98*t,98*h+a,98*w,98*c]
  | 7 => ![100*a,100*(z+c),100*t,100*h,100*(w-c),0]
  | _ => ![99*a+z+2*h-binding,98*z+a+t+rel,98*t+z,98*h+binding,100*w+h-rel,99*c+cp-rel]

def reach (y : Row) (low s : Bool) (den : ℕ) (w : Terms) : Bool :=
  let d := p.data s
  d.valid w && d.bill false w ≤ den && (List.finRange 6).all fun j =>
    let a := 100*d.total w j
    let b := (den:ℤ)*y j
    if j = 5 then (if low then decide (a ≤ b) else decide (b ≤ a)) else a == b

def side (i j : ℕ) (low : Bool) (w : Proof) : Bool :=
  0 < w.den &&
  p.reach (p.image i j false) low false w.den w.left &&
  p.reach (p.image i j true) low true w.den w.right &&
  (p.data false).total w.left 5 + (p.data true).total w.right 5 ==
    (p.data true).total w.left 5 + (p.data false).total w.right 5

def rows (i j : ℕ) := ∃ u v, p.side i j true u = true ∧ p.side i j false v = true

def certified := ∀ i, i < p.n → p.matchCols i = true ∧
  ∀ j, j < (if i < p.fixed then 8 else 7) → p.rows i j

end Frame
end
end GlobalEnvZ.Priced.Moving
