import AffineCapture
namespace GlobalEnvZ.Priced.Equal
open Nine
noncomputable section

/-- In the strong family j=3,4 varies catalytic transfer and j=5 is
the extra reset. In the weak family j=3,4 varies capture. -/
def target (strong : Bool) (j : ℕ) (s : Bool) (x : Row) : Row :=
  let a := x 0
  let z := x 1
  let t := x 2
  let h := x 3
  let w := x 4
  let c := x 5
  let p := -a-z-t-h-c
  let transfer := if strong || j == 4 then p else 0
  let release := if !strong || j == 4 then c else 0
  let binding := if s then a else 0
  match j with
  | 0 => ![100*a,100*z,100*t,100*h,100*w,100*w]
  | 1 => ![100*a,100*z,100*t,100*h,100*w,0]
  | 2 => ![100*(a+h+w),100*z,100*t,-100*w,100*w,100*c]
  | 5 => ![100*a,100*z,100*t,100*h,100*w,100*(c+p)]
  | _ => ![99*a+z-binding+2*h,98*z+a+t+release,
      98*t+z,binding+98*h,100*w+h-release,100*c+transfer-release]

def verified (d : Data) (strong : Bool) : Prop :=
  ∀ i, i < d.n → ∀ j, j < (if strong then 6 else 5) → ∃ p,
    d.good i 100 (target strong j false (d.v i)) (target strong j true (d.v i)) p = true

structure Family (strong : Bool) where
  data : Data
  ok : data.priceOK = true
  pos : 0 < data.n
  axes : ∀ i : Fin 6, ∃ a w, data.axis i a w = true
  complete : verified data strong

end
end GlobalEnvZ.Priced.Equal
