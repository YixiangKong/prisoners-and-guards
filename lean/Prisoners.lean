import Prisoners.Half
import Prisoners.Blue
/-! Exact game value on the four-by-four board, including fixed openings. -/
namespace PG

/-- The mask definition gives precisely a one-site addition or a deletion
and two additions. The two set differences are disjoint by definition. -/
theorem move_iff (s t : Nat) :
    Move s t ↔ Legal t ∧
      ((lost s t = 0 ∧ lost t s = 1) ∨ (lost s t = 1 ∧ lost t s = 2)) := by
  have z : card s + lost t s = card t + lost s t := by
    unfold card lost
    generalize cells = l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.countP_cons,removed]
      rcases Bool.eq_false_or_eq_true (s.testBit i) with hs|hs <;>
        rcases Bool.eq_false_or_eq_true (t.testBit i) with ht|ht <;>
        simp [hs,ht] <;> omega
  unfold Move
  exact and_congr_right fun _ => by omega

theorem Forces.weaken {player : Bool} {f g : Nat → Nat → Prop}
    {turn s r} (h : Forces player f turn s r) (e : ∀ a b, f a b → g a b) :
    Forces player g turn s r := by
  induction h with
  | stop fin h => exact .stop fin (e _ _ h)
  | own m _ ih => exact .own m ih
  | other ex _ ih => exact .other ex ih

def margin (a b : Nat) : Int := (a : Int) - (b : Int)

def valueAt (turn : Bool) (s : Nat) (r : Colour) (v : Int) : Prop :=
  (∀ d : Int, Forces true (fun a b => d ≤ margin a b) turn s r ↔ d ≤ v) ∧
  (∀ d : Int, Forces false (fun a b => margin a b ≤ d) turn s r ↔ v ≤ d)

theorem exact_of_guarantees {turn s r}
    (lo : Forces true lower turn s r) (hi : Forces false upper turn s r) :
    valueAt turn s r (-2) := by
  constructor
  · intro d
    constructor
    · intro h
      obtain ⟨a,b,f,g⟩ := compatible h hi
      unfold upper at g
      unfold margin at f
      omega
    · intro h
      exact lo.weaken fun a b e => by unfold lower at e; unfold margin; omega
  · intro d
    constructor
    · intro h
      obtain ⟨a,b,f,g⟩ := compatible lo h
      unfold lower at f
      unfold margin at g
      omega
    · intro h
      exact hi.weaken fun a b e => by unfold upper at e; unfold margin; omega

/-- A fixed legal opening at t still gives the same value. -/
theorem after_opening (t : Nat) (m : Move 0 t) :
    valueAt false t (paint true 0 t empty) (-2) := by
  have lo : Forces true lower false t (paint true 0 t empty) := by
    have ht := m.2.1
    have z : card 0 = 0 := by decide +kernel
    by_cases e : Terminal t
    · have := total t (paint true 0 t empty)
      have := red_change m empty
      exact .stop e (by unfold lower; omega)
    have ex : ∃ u, Move t u := Classical.byContradiction (fun h => e h)
    refine .other ex ?_
    intro u v
    have hu := v.2.1
    exact red_ind 1 u _ v.1 (by omega) (by omega) (by decide) (by omega)
  apply exact_of_guarantees lo
  cases blue_guarantee with
  | stop fin _ => exact False.elim (fin ⟨_,m⟩)
  | other _ all => exact all t m

theorem four_value : valueAt true 0 empty (-2) :=
  exact_of_guarantees red_guarantee blue_guarantee

theorem no_red_draw : ¬ Forces true (fun a b => b ≤ a) true 0 empty := by
  intro h
  obtain ⟨a,b,ge,le⟩ := compatible h blue_guarantee
  unfold upper at le
  omega

theorem meeting_score {a b : Nat} (lo : lower a b) (hi : upper a b) :
    a = 3 ∧ b = 5 := by unfold lower at lo; unfold upper at hi; omega

/-- Odd capacity and a forced Blue win occur together. -/
theorem counterexample :
    ((∃ s, Legal s ∧ card s = 9) ∧ ∀ s, Legal s → card s ≤ 9) ∧
    Forces false (fun a b => a < b) true 0 empty ∧
    ¬ Forces true (fun a b => b ≤ a) true 0 empty ∧
    valueAt true 0 empty (-2) ∧
    (∀ t, Move 0 t → valueAt false t (paint true 0 t empty) (-2)) :=
  ⟨capacity,blue_guarantee.weaken (fun a b e => by unfold upper at e; omega),
   no_red_draw,four_value,after_opening⟩

#print axioms move_iff
#print axioms after_opening
#print axioms four_value
#print axioms meeting_score
#print axioms counterexample
end PG
