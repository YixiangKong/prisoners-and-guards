import Prisoners.Five
import Prisoners.Tables
/-!
A weighted three-row bound on the five-board. Each half checks the outer
two rows only. The middle row appears once in each half.
-/
namespace PG.Five
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

def outerT := List.range 10
def mid := (List.range 5).map (· + 10)
def outerB := (List.range 10).map (· + 15)
def window (a j : Nat) := a ≤ j ∧ j < a+15
def localCol (a j : Nat) := col (j-a)
def hood (i : Nat) := squares.filter (adj i)
def localValid (a : Nat) (rows : List Nat) := meet rows fun i =>
  inv (localCol a i &&& ge (localCol a) (hood i) ((hood i).length / 2 + 1))
def heavy (a : Nat) (rows : List Nat) :=
  localValid a rows &&& ge (localCol a) (rows ++ rows ++ mid) 16
def inWindow (a : Nat) (rows : List Nat) : Bool :=
  (rows ++ mid ++ rows.flatMap hood).all fun i =>
    decide (a ≤ i) && decide (i < a+15) && decide (i ∈ squares)

theorem top_check : inWindow 0 outerT = true ∧ heavy 0 outerT = 0 := by decide +kernel
theorem bottom_check : inWindow 10 outerB = true ∧ heavy 10 outerB = 0 := by decide +kernel

def stripe (a s : Nat) := (s >>> a) % 2^15
theorem stripe_lt (a s : Nat) : stripe a s < size := by
  have h : stripe a s < 2^15 := Nat.mod_lt _ (by decide)
  exact Nat.lt_trans h (by decide : 2^15 < size)

theorem on_stripe (s a i : Nat) (hi : window a i) :
    (localCol a i).testBit (stripe a s) = s.testBit i := by
  obtain ⟨l,u⟩ := hi
  have hc : i-a ∈ cells := List.mem_range.mpr (by omega)
  rw [localCol,col_bit (stripe_lt ..) hc,stripe,Nat.testBit_mod_two_pow,
      decide_eq_true (by omega : i-a < 15),Bool.true_and,Nat.testBit_shiftRight,Nat.add_sub_of_le l]

theorem stripe_ge (s a : Nat) (xs : List Nat) (h : ∀ i ∈ xs, window a i) (k : Nat) :
    (ge (localCol a) xs k).testBit (stripe a s) = true ↔ k ≤ xs.countP s.testBit := by
  rw [ge_bit (stripe_lt ..)]
  have eq : xs.countP (fun i => (localCol a i).testBit (stripe a s)) = xs.countP s.testBit := by
    apply List.countP_congr
    intro i hi
    rw [on_stripe s a i (h i hi)]
  rw [eq]

theorem weighted {s a : Nat} {rows : List Nat} (h : valid s = true)
    (test : inWindow a rows = true ∧ heavy a rows = 0) :
    2 * rows.countP s.testBit + mid.countP s.testBit ≤ 15 := by
  have all : ∀ i ∈ rows ++ mid ++ rows.flatMap hood, window a i ∧ i ∈ squares := by
    simpa only [inWindow,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,window] using test.1
  have ok : (localValid a rows).testBit (stripe a s) = true := by
    rw [localValid,meet_bit (stripe_lt ..)]
    intro i hi
    obtain ⟨wi,mi⟩ := all i (by simp [hi])
    have wh : ∀ j ∈ hood i, window a j := by
      intro j hj
      exact (all j (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,hi,hj⟩))).1
    rw [inv_bit (stripe_lt ..),neg_bit,Nat.testBit_and,Bool.and_eq_true,
      on_stripe _ _ _ wi,stripe_ge _ _ _ wh]
    rintro ⟨occ,bad⟩
    have chk := List.all_eq_true.mp h i mi
    change (!s.testBit i || decide (2*(hood i).countP s.testBit ≤ (hood i).length)) = true at chk
    simp only [occ,Bool.not_true,Bool.false_or,decide_eq_true_eq] at chk
    omega
  have wh : ∀ i ∈ rows ++ rows ++ mid, window a i := by
    intro i hi
    simp only [List.mem_append] at hi
    exact (all i (by simp only [List.mem_append]; grind)).1
  have z : ¬(heavy a rows).testBit (stripe a s) = true := by rw [test.2]; simp
  rw [heavy,Nat.testBit_and,ok,Bool.true_and,stripe_ge _ _ _ wh] at z
  simp only [List.countP_append] at z
  omega

theorem capacity : (∃ s, valid s = true ∧ pop s = 15) ∧ ∀ s, valid s = true → pop s ≤ 15 := by
  refine ⟨⟨0x1f07c1f,by decide +kernel⟩,?_⟩
  intro s h
  have t := weighted h top_check
  have b := weighted h bottom_check
  unfold pop
  rw [show squares = outerT ++ mid ++ outerB by decide +kernel,List.countP_append,List.countP_append]
  omega

#print axioms capacity
end PG.Five
