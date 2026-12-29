import ALTables
import ALGrowth
noncomputable section
namespace Pairing.Work.Growth

def alLoP (n d : ℕ) (t : alTab) : ℕ :=
  let R := (n-1)*(n-2)*alD^2
  let X := alUpper (n-1) d t.x
  let Y := alUpper (n-1) 1 t.y
  let Z := alLower (n-1) d t.z
  let J := alDigit t.j (d-1)
  if d=1 then alD*R*(Z+R-(X+Y))
  else (J-alD)*R*(Z-X)

def alHiN (n d : ℕ) (t : alTab) : ℕ :=
  let R := (n-1)*(n-2)*alD^2
  let X := alUpper (n-1) d t.x
  let Y := alUpper (n-1) 1 t.y
  let J := alDigit t.j (d-1)
  if d=1 then alD*(X-R)*(Y-R)
  else (J+1-alD)*X*(Y-R)

end Pairing.Work.Growth
