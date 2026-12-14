import Prisoners.Patterns
import Prisoners.Red
namespace PG
set_option maxHeartbeats 10000000
set_option maxRecDepth 12000

theorem flag_bit {t : Nat} (ht : t < size) (b : Bool) :
    (flag b).testBit t = b := by cases b <;> simp [flag, full_bit ht]

theorem forward_sound {s t k : Nat} (m : Move s t) (hk : card s = k) :
    (forward s k).testBit t = true := by
  have ht := m.1.1
  rw [forward,Nat.testBit_and,Bool.and_eq_true,layer_bit ht,inv_bit ht,neg_bit,ge_bit ht]
  refine ⟨⟨m.1,by rw [m.2.1,hk]⟩, ?_⟩
  have e : cells.countP (fun i => (toDrop s i).testBit t) = lost s t := by
    apply List.countP_congr
    intro i hi
    rw [toDrop,Nat.testBit_and,flag_bit ht,inv_bit ht,col_bit ht hi,removed]
  rw [e]
  have := m.2.2
  omega

theorem from_drop {t : Nat} (ht : t < size) (u i : Nat) (hi : i ∈ cells) :
    (fromDrop u i).testBit t = removed t u i := by
  rw [fromDrop,Nat.testBit_and,flag_bit ht,col_bit ht hi,removed]

theorem response_sound {p q : Pattern} {t : Nat} (ht : t < size)
    (z : (responds p q).testBit t = true) :
    lost t q.1 = 1 ∧
    ∀ i ∈ cells, (removed t q.1 i = true ∨ q.2.testBit i = true) →
      t.testBit i = true ∧ (p.1.testBit i = false ∨ p.2.testBit i = true) := by
  have eq : cells.countP (fun i => (fromDrop q.1 i).testBit t) = lost t q.1 := by
    apply List.countP_congr
    intro i hi
    rw [from_drop ht _ _ hi]
  simp only [responds,Nat.testBit_and,Bool.and_eq_true,ge_bit ht,
    inv_bit ht,neg_bit,meet_bit ht,eq] at z
  refine ⟨by omega, ?_⟩
  intro i hi e
  have h := z.2 i hi
  simp only [allowed,Nat.testBit_or,inv_bit ht,from_drop ht _ _ hi,flag_bit ht,
    Nat.testBit_and,col_bit ht hi,Bool.or_eq_true, Bool.and_eq_true,neg_bit] at h
  simpa using h.resolve_left (fun hn => hn e)

theorem answer_exists (l : List Pattern) {p : Pattern} {t : Nat}
    (h : (answers p l).testBit t = true) :
    ∃ q ∈ l, (responds p q).testBit t = true := by
  induction l with
  | nil => simp [answers] at h
  | cons q l ih =>
    change (responds p q ||| answers p l).testBit t = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    cases h with
    | inl u => exact ⟨q,by simp,u⟩
    | inr u =>
      obtain ⟨a,b,c⟩ := ih u
      exact ⟨a,by simp [b],c⟩

theorem stage_ok {k : Nat} (hk : k < 4) : stage k = true := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with e|e|e|e <;> subst k
  · exact stage0
  · exact stage1
  · exact stage2
  · exact stage3

theorem member_ok {p : Pattern} {k : Nat} (le : k ≤ 4) (hp : p ∈ family k) :
    Legal p.1 ∧ card p.1 = 2*k ∧ (k=0 → p.1=0) ∧
      ∀ i, p.2.testBit i = true → p.1.testBit i = true := by
  have good : fits k p = true := by
    by_cases h : k = 4
    · subst k
      have g := List.all_eq_true.mp ends4 p hp
      rw [Bool.and_eq_true] at g
      exact g.1
    · have g := List.all_eq_true.mp (stage_ok (by omega : k < 4)) p hp
      rw [Bool.and_eq_true] at g
      exact g.1
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at good
  obtain ⟨⟨⟨sm,v⟩,e⟩,z⟩ := good
  obtain ⟨l,c⟩ := (layer_bit sm _).mp v
  refine ⟨l,c,fun h => by simpa [h] using z, ?_⟩
  intro i hi
  have eq := congrArg (fun x : Nat => x.testBit i) e
  simp [Nat.testBit_and,hi] at eq
  exact eq

def marked (p : Pattern) (r : Colour) :=
  ∀ i ∈ cells, p.2.testBit i = true → r i = true

theorem choose_reply {p : Pattern} {k : Nat} (hk : k < 4)
    (hp : p ∈ family k) {t : Nat} (m : Move p.1 t) {r : Colour} (mr : marked p r) :
    ∃ q ∈ family (k+1), Move t q.1 ∧ redLoss t q.1 (paint true p.1 t r) = 1 ∧
      marked q (paint false t q.1 (paint true p.1 t r)) := by
  have hp0 := member_ok (Nat.le_of_lt hk) hp
  have g := List.all_eq_true.mp (stage_ok hk) p hp
  rw [Bool.and_eq_true,beq_iff_eq] at g
  have ha := congrArg (fun x : Nat => x.testBit t) g.2
  change (forward p.1 (2*k) &&& inv (answers p (family (k+1)))).testBit t = _ at ha
  rw [Nat.testBit_and,forward_sound m hp0.2.1,Bool.true_and,inv_bit m.1.1] at ha
  have a : (answers p (family (k+1))).testBit t = true := by simpa using ha
  obtain ⟨q,hq,w⟩ := answer_exists _ a
  obtain ⟨loss,know⟩ := response_sound m.1.1 w
  obtain ⟨hu,sz,_,inside⟩ := member_ok (by omega) hq
  have isRed : ∀ i ∈ cells, (removed t q.1 i = true ∨ q.2.testBit i = true) →
      paint true p.1 t r i = true := by
    intro i hi h
    obtain ⟨ht,e⟩ := know i hi h
    rcases e with e|e
    · simp [paint,ht,e]
    · simp [paint,ht,mr i hi e]
  have hh := hp0.2.1
  have step := m.2.1
  refine ⟨q,hq,⟨hu,by omega,by omega⟩,?_,?_⟩
  · unfold redLoss
    rw [← loss]
    apply List.countP_congr
    intro i hi
    rw [Bool.and_eq_true]
    exact ⟨And.left,fun h => ⟨h,isRed i hi (.inl h)⟩⟩
  · intro i hi h
    have ht := (know i hi (.inr h)).1
    have old := isRed i hi (.inr h)
    unfold paint at old
    simp only [paint,inside i h,ht,if_true,Bool.true_and] at old ⊢
    exact old

def upper (a b : Nat) : Prop := a+b = 8 ∧ a+2 ≤ b

theorem blue_ind (k : Nat) (p : Pattern) (r : Colour) (le : k ≤ 4)
    (hp : p ∈ family k) (mr : marked p r)
    (keep : reds p.1 r + 1 ≤ k ∨ (k = 0 ∧ reds p.1 r = 0)) :
    Forces false upper true p.1 r := by
  obtain ⟨hs,hk,zero,_⟩ := member_ok le hp
  by_cases fin : k=4
  · subst k
    have g := List.all_eq_true.mp ends4 p hp
    rw [Bool.and_eq_true,beq_iff_eq] at g
    refine .stop ?_ ?_
    · rintro ⟨t,m⟩
      have eq := forward_sound m hk
      rw [show forward p.1 (2*4) = 0 from g.2] at eq
      simp at eq
    · have := total p.1 r
      unfold upper
      omega
  have lt : k < 4 := by omega
  refine .other (live hs hk zero (by omega)) ?_
  intro t m
  obtain ⟨q,hq,mq,kill,marks⟩ := choose_reply lt hp m mr
  refine .own mq ?_
  refine blue_ind (k+1) q _ (by omega) hq marks (.inl ?_)
  have change := blue_change t q.1 (paint true p.1 t r)
  have ch := red_change m r
  have tot := lost_total p.1 t r
  have lim := m.2.2
  change reds q.1 (paint false t q.1 (paint true p.1 t r)) + 1 ≤ k+1
  by_cases h : k=0
  · have es := zero h
    have rem : lost p.1 t = 0 := by
      rw [es]
      simp [lost,removed]
    omega
  · omega
termination_by 4-k
decreasing_by omega

theorem blue_guarantee : Forces false upper true 0 empty :=
  blue_ind 0 (0,0) empty (by decide) (by decide +kernel)
    (by simp [marked]) (.inr ⟨rfl,by decide +kernel⟩)

#print axioms blue_guarantee
end PG
