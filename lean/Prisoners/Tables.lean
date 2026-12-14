import Std
/-!
Pure kernel evaluation of a whole family of 4 by 4 boards.
A row of the truth table is indexed by a 16-bit occupancy mask.
A column is a natural number with at most 65536 bits. No external solver.
-/
set_option maxHeartbeats 20000000
set_option maxRecDepth 8000
namespace PG

abbrev size : Nat := 2^16
def cells := List.range 16
def near (i j : Nat) : Bool :=
  i != j && i/4 ≤ j/4+1 && j/4 ≤ i/4+1 && i%4 ≤ j%4+1 && j%4 ≤ i%4+1
def nb (i : Nat) := cells.filter (near i)
def card (s : Nat) := cells.countP s.testBit
def Legal (s : Nat) : Prop :=
  s < size ∧ ∀ i ∈ cells, s.testBit i = true →
    2 * (nb i).countP s.testBit ≤ (nb i).length

def full : Nat := (1 <<< size) - 1
def inv (a : Nat) := full ^^^ a
def col (i : Nat) := (full / ((1 <<< (1 <<< i)) + 1)) <<< (1 <<< i)
def meet (l : List Nat) (f : Nat → Nat) := l.foldr (fun i z => f i &&& z) full
def join (l : List Nat) (f : Nat → Nat) := l.foldr (fun i z => f i ||| z) 0

/-- At least k of the indicated cells pass the test f. -/
def ge (f : Nat → Nat) : List Nat → Nat → Nat
  | [], 0 => full
  | [], _+1 => 0
  | _::_, 0 => full
  | i::is, k+1 => (f i &&& ge f is k) ||| ge f is (k+1)

def exactK (k : Nat) := ge col cells k &&& inv (ge col cells (k+1))
def valid := meet cells fun i =>
  inv (col i &&& ge col (nb i) ((nb i).length/2 + 1))
def layer (k : Nat) := valid &&& exactK k

theorem full_bit {s : Nat} (hs : s < size) : full.testBit s = true := by
  simp [full, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hs]
theorem inv_bit {s : Nat} (hs : s < size) (a : Nat) :
    (inv a).testBit s = !a.testBit s := by
  simp [inv, Nat.testBit_xor, full_bit hs]

private theorem columns :
    cells.all (fun i => col i == (full &&& (inv (col i) <<< (1 <<< i)))) = true := by
  decide +kernel

theorem col_bit {s i : Nat} (hs : s < size) (hi : i ∈ cells) :
    (col i).testBit s = s.testBit i := by
  have e := beq_iff_eq.mp (List.all_eq_true.mp columns i hi)
  rw [show (1:Nat) <<< i = 2^i by simp [Nat.shiftLeft_eq]] at e
  induction s using Nat.strongRecOn with
  | ind s ih =>
    rw [e, Nat.testBit_and, full_bit hs, Bool.true_and, Nat.testBit_shiftLeft]
    by_cases h : s ≥ 2^i
    · have hlt : s - 2^i < s := by have := Nat.two_pow_pos i; omega
      rw [decide_eq_true h, Bool.true_and, inv_bit (by omega), ih _ hlt (by omega)]
      exact (Nat.testBit_two_pow_add_eq (s-2^i) i).symm.trans
        (by rw [Nat.add_sub_of_le h])
    · rw [decide_eq_false h, Bool.false_and, Nat.testBit_lt_two_pow (by omega)]

theorem meet_bit {s : Nat} (hs : s < size) (l : List Nat) (f : Nat → Nat) :
    (meet l f).testBit s = true ↔ ∀ i ∈ l, (f i).testBit s = true := by
  induction l with
  | nil => simp [meet, full_bit hs]
  | cons i l ih =>
    change (f i &&& meet l f).testBit s = true ↔ _
    simp [Nat.testBit_and, ih]

theorem join_bit (s : Nat) (l : List Nat) (f : Nat → Nat) :
    (join l f).testBit s = true ↔ ∃ i ∈ l, (f i).testBit s = true := by
  induction l with
  | nil => simp [join]
  | cons i l ih =>
    change (f i ||| join l f).testBit s = true ↔ _
    simp [Nat.testBit_or, ih]

theorem ge_bit {s : Nat} (hs : s < size) (l : List Nat) (f : Nat → Nat) (k : Nat) :
    (ge f l k).testBit s = true ↔ k ≤ l.countP (fun i => (f i).testBit s) := by
  induction l generalizing k with
  | nil => cases k <;> simp [ge,full_bit hs]
  | cons i l ih =>
    cases k with
    | zero => simp [ge,full_bit hs]
    | succ k =>
      simp only [ge,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,
        ih, List.countP_cons]
      cases (f i).testBit s <;> simp <;> omega

theorem ge_col {s : Nat} (hs : s < size) (l : List Nat) (hl : ∀ i ∈ l, i ∈ cells)
    (k : Nat) : (ge col l k).testBit s = true ↔ k ≤ l.countP s.testBit := by
  rw [ge_bit hs]
  have ee : l.countP (fun i => (col i).testBit s) = l.countP s.testBit := by
    apply List.countP_congr
    exact fun i hi => by rw [col_bit hs (hl i hi)]
  rw [ee]

theorem neg_bit (b : Bool) : ((!b) = true) ↔ ¬(b = true) := by cases b <;> decide

theorem exact_bit {s : Nat} (hs : s < size) (k : Nat) :
    (exactK k).testBit s = true ↔ card s = k := by
  simp only [exactK, Nat.testBit_and,Bool.and_eq_true,inv_bit hs,neg_bit,ge_col hs cells (fun _ h => h),card]
  omega

theorem valid_bit {s : Nat} (hs : s < size) :
    valid.testBit s = true ↔ Legal s := by
  rw [valid,meet_bit hs,Legal,and_iff_right hs]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  have sub : ∀ j ∈ nb i, j ∈ cells := fun _ h => (List.mem_filter.mp h).1
  simp only [inv_bit hs,Nat.testBit_and,neg_bit,
    Bool.and_eq_true,col_bit hs hi,ge_col hs _ sub]
  by_cases e : s.testBit i = true <;> simp [e] <;> omega

theorem layer_bit {s : Nat} (hs : s < size) (k : Nat) :
    (layer k).testBit s = true ↔ Legal s ∧ card s = k := by
  rw [layer,Nat.testBit_and,Bool.and_eq_true,valid_bit hs,exact_bit hs]

theorem capTable : valid &&& ge col cells 10 = 0 := by decide +kernel
theorem capacity_le {s : Nat} (h : Legal s) : card s ≤ 9 := by
  have hn := congrArg (fun x : Nat => x.testBit s) capTable
  change (valid &&& ge col cells 10).testBit s = (0:Nat).testBit s at hn
  rw [Nat.testBit_and,(valid_bit h.1).mpr h,Bool.true_and] at hn
  apply Nat.le_of_not_gt
  intro bad
  have z := (ge_col h.1 cells (fun _ e => e) 10).mpr (show 10 ≤ card s by omega)
  simp [hn] at z

theorem capacity : (∃ s, Legal s ∧ card s = 9) ∧ ∀ s, Legal s → card s ≤ 9 := by
  refine ⟨⟨0xab0f, ?_⟩,fun _ h => capacity_le h⟩
  apply (layer_bit (by decide : 0xab0f < size) 9).mp
  decide +kernel
#print axioms capacity
end PG
