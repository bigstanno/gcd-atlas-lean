import ACInterior
namespace Pairing.Work.Growth
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

def acFold (m : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 1 (fun i c => c * f i) m

def acDouble (m : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  acFold m (fun i => acFold m (fun j => if Nat.beq i j then 1 else f i j))

def acCutoff (m d i j k l : ℕ) : ℕ :=
  let z := acDen m i j k l
  if Nat.ble d z then z else d

def acHigh (m d : ℕ) : ℕ :=
  (acDouble m (fun i j => acCutoff m d i j i j))^(m*(m-1))

def acLow (m d : ℕ) : ℕ :=
  acDouble m (fun i j => acDouble m (fun k l => acCutoff m d i j k l))

end Pairing.Work.Growth
