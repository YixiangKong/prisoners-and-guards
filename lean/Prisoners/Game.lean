import Prisoners.Tables
/-! The game and the meaning of a forced outcome. -/
namespace PG
set_option maxHeartbeats 2000000
abbrev Colour := Nat → Bool
def empty : Colour := fun _ => false
def removed (s t : Nat) (i : Nat) : Bool := s.testBit i && !t.testBit i
def lost (s t : Nat) := cells.countP (removed s t)

/-- An occupancy change is a placement or a removal followed by two
placements on formerly empty squares. Colours do not affect availability. -/
def Move (s t : Nat) : Prop := Legal t ∧ card t = card s + 1 ∧ lost s t ≤ 1
def Terminal (s : Nat) := ¬∃ t, Move s t
def owns (s : Nat) (r : Colour) (i : Nat) := s.testBit i && r i
def reds (s : Nat) (r : Colour) := cells.countP (owns s r)
def blues (s : Nat) (r : Colour) := cells.countP (fun i => s.testBit i && !r i)
def redLoss (s t : Nat) (r : Colour) :=
  cells.countP (fun i => removed s t i && r i)
def blueLoss (s t : Nat) (r : Colour) :=
  cells.countP (fun i => removed s t i && !r i)

/-- true is Red. Surviving prisoners retain their colours. -/
def paint (turn : Bool) (s t : Nat) (r : Colour) : Colour :=
  fun i => t.testBit i && (if s.testBit i then r i else turn)

/-- A finite strategy tree. An opponent node may not win vacuously
when the game has ended. No depth cutoff or default outcome is used. -/
inductive Forces (side : Bool) (goal : Nat → Nat → Prop) : Bool → Nat → Colour → Prop
  | stop {turn s r} : Terminal s → goal (reds s r) (blues s r) →
      Forces side goal turn s r
  | own {s r t} : Move s t → Forces side goal (!side) t (paint side s t r) →
      Forces side goal side s r
  | other {s r} : (∃ t, Move s t) →
      (∀ t, Move s t → Forces side goal side t (paint (!side) s t r)) →
      Forces side goal (!side) s r

theorem total (s : Nat) (r : Colour) : reds s r + blues s r = card s := by
  unfold reds blues card
  generalize cells = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.countP_cons,owns]
    rcases Bool.eq_false_or_eq_true (s.testBit i) with hs|hs <;> rcases Bool.eq_false_or_eq_true (r i) with hr|hr <;> simp [hs,hr] <;> omega

theorem lost_total (s t : Nat) (r : Colour) :
    redLoss s t r + blueLoss s t r = lost s t := by
  unfold redLoss blueLoss lost
  generalize cells = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.countP_cons]
    cases removed s t i <;> cases r i <;> simp <;> omega

theorem red_change {s t : Nat} (m : Move s t) (r : Colour) :
    reds t (paint true s t r) = reds s r + 1 + blueLoss s t r := by
  have e : reds t (paint true s t r) + card s =
      reds s r + card t + blueLoss s t r := by
    unfold reds card blueLoss
    generalize cells = l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.countP_cons,owns,paint,removed] at *
      rcases Bool.eq_false_or_eq_true (s.testBit i) with hs|hs <;> rcases Bool.eq_false_or_eq_true (t.testBit i) with ht|ht <;> rcases Bool.eq_false_or_eq_true (r i) with hr|hr <;> simp [hs,ht,hr] <;> omega
  rw [m.2.1] at e
  omega

theorem blue_change (s t : Nat) (r : Colour) :
    reds t (paint false s t r) + redLoss s t r = reds s r := by
  unfold reds redLoss
  generalize cells = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.countP_cons,owns,paint,removed] at *
    rcases Bool.eq_false_or_eq_true (s.testBit i) with hs|hs <;> rcases Bool.eq_false_or_eq_true (t.testBit i) with ht|ht <;> rcases Bool.eq_false_or_eq_true (r i) with hr|hr <;> simp [hs,ht,hr] <;> omega

theorem red_present (s t : Nat) (r : Colour) {i : Nat} (hi : i ∈ cells)
    (h : removed s t i = true) (hr : r i = true) : 1 ≤ redLoss s t r := by
  unfold redLoss
  apply List.countP_pos_iff.mpr
  exact ⟨i,hi,by simp [h,hr]⟩

theorem blue_present (s t : Nat) (r : Colour) {i : Nat} (hi : i ∈ cells)
    (h : removed s t i = true) (hr : r i = false) : 1 ≤ blueLoss s t r := by
  unfold blueLoss
  apply List.countP_pos_iff.mpr
  exact ⟨i,hi,by simp [h,hr]⟩

/-- Dual guarantees have a common terminal score. -/
theorem compatible {f g : Nat → Nat → Prop} {turn s r}
    (a : Forces true f turn s r) (b : Forces false g turn s r) :
    ∃ x y, f x y ∧ g x y := by
  induction a with
  | stop term h =>
    cases b with
    | stop _ h' => exact ⟨_,_,h,h'⟩
    | own m _ => exact False.elim (term ⟨_,m⟩)
    | other ex _ => exact False.elim (term ex)
  | own m _ ih =>
    cases b with
    | stop term _ => exact False.elim (term ⟨_,m⟩)
    | other _ all => exact ih (all _ m)
  | other ex _ ih =>
    cases b with
    | stop term _ => exact False.elim (term ex)
    | own m cont => exact ih _ m cont

end PG
