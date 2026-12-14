import Std
/-!
Independent replay of the three published lines of Figure 3.
The predicates below do not assume a value table, a winner or a capacity.
They certify legality, scores, and the absence of either kind of move.
-/
namespace PG.Five
set_option maxRecDepth 9000
set_option maxHeartbeats 48000000

def squares := List.range 25
def adj (i j : Nat) : Bool :=
  i != j && i/5 ≤ j/5+1 && j/5 ≤ i/5+1 && i%5 ≤ j%5+1 && j%5 ≤ i%5+1
def valid (s : Nat) := squares.all fun i =>
  let a := squares.filter (adj i)
  !s.testBit i || 2 * a.countP s.testBit ≤ a.length
def pop (s : Nat) := squares.countP s.testBit
abbrev Action := Nat × Nat
def advance (turn : Bool) (s r : Nat) (a : Action) :=
  let drop := a.1
  let add := a.2
  let t := (s ^^^ drop) ||| add
  let u := (r ^^^ (r &&& drop)) ||| (if turn then add else 0)
  if drop < 2^25 && add < 2^25 && (s &&& drop == drop) &&
      (s &&& add == 0) && (pop drop ≤ 1) && (pop add == pop drop + 1) && valid t
  then some (t,u) else none

/-- Each unoccupied pair is tried in increasing order for every possible deletion. -/
def terminal (s : Nat) : Bool :=
  let free := squares.filter (fun i => !s.testBit i)
  free.all (fun i => !valid (s ||| (1 <<< i))) &&
    (squares.filter s.testBit).all fun x =>
      free.all fun i => free.all fun j =>
        j ≤ i || !valid ((s ^^^ (1 <<< x)) ||| (1 <<< i) ||| (1 <<< j))

def run (turn : Bool) (s r : Nat) : List Action → Option (Nat × Nat)
  | [] => if terminal s then some (pop r, pop (s ^^^ r)) else none
  | a::as => match advance turn s r a with
    | none => none
    | some (t,u) => run (!turn) t u as

def firstNine : List Action := [
  (0x0,0x1000), -- M
  (0x1000,0x1000001), -- M/AY
  (0x1,0x6), -- A/BC
  (0x2,0x11), -- B/AE
  (0x1,0x50000), -- A/QS
  (0x10000,0x280), -- Q/HJ
  (0x10,0x10040), -- E/GQ
  (0x4,0x2100), -- C/IN
  (0x10000,0x402) -- Q/BK
]
def line11 := firstNine ++ [
  (0x400,0x18000), -- K/PQ
  (0x1000000,0xa00000) -- Y/VX
]
def line13 := firstNine ++ [
  (0x2,0x801), -- B/AL
  (0x80,0x100004), -- H/CU
  (0x40000,0x600000), -- S/VW
  (0x200000,0x60000) -- V/RS
]
def line15 := firstNine ++ [
  (0x2,0x801), -- B/AL
  (0x80,0x100004), -- H/CU
  (0x40000,0x600000), -- S/VW
  (0x100,0x800008), -- I/DX
  (0x40,0x1002), -- G/BM
  (0x200,0x4010) -- J/EO
]

theorem end11 : run true 0 0 line11 = some (5,6) := by decide +kernel
theorem end13 : run true 0 0 line13 = some (6,7) := by decide +kernel
theorem end15 : run true 0 0 line15 = some (7,8) := by decide +kernel

#print axioms end11
#print axioms end13
#print axioms end15
end PG.Five
