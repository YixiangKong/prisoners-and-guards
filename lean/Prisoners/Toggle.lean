import Prisoners.Game
namespace PG
set_option maxHeartbeats 4000000
theorem raised (s i : Nat) (h : s.testBit i = false) (j : Nat) :
    (2^i+s).testBit j = (decide (i=j) || s.testBit j) := by
  induction i generalizing s j with
  | zero =>
    rw [Nat.testBit_zero] at h
    have e : s % 2 = 0 := by simp at h; omega
    cases j with
    | zero => simp [Nat.testBit_zero, e] <;> omega
    | succ j =>
      rw [Nat.testBit_succ,Nat.testBit_succ, Nat.pow_zero, show (1+s)/2 = s/2 by omega]
      simp
  | succ i ih =>
    cases j with
    | zero =>
      rw [Nat.testBit_two_pow_add_gt (Nat.zero_lt_succ i)]
      simp
    | succ j =>
      rw [Nat.testBit_succ,Nat.testBit_succ, Nat.pow_succ, show (2^i*2+s)/2 = 2^i+s/2 by omega]
      rw [Nat.testBit_succ] at h
      simp [ih _ h]

theorem raised_lt {s i : Nat} (hs : s < size) (hi : i ∈ cells)
    (h : s.testBit i = false) : 2^i+s < size := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  have h1 : i < 16 := List.mem_range.mp hi
  have h2 : s < 2^j := Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) hj)
  simp [raised s i h,show i ≠ j by omega,Nat.testBit_lt_two_pow h2]

/-- Existential preimage of adding one formerly unoccupied cell other than x. -/
def addExcept (x P : Nat) : Nat := join cells fun i =>
  if i = x then 0 else inv (col i) &&& (P >>> (1 <<< i))

def catches (x : Nat) :=
  col x &&& (addExcept x (addExcept x valid) <<< (1 <<< x))

def blocked (x : Nat) := col x &&& inv (catches x)
def badLayers := (layer 2 ||| layer 4) &&& ge blocked cells 1
def badSix := layer 6 &&& ge blocked cells 2

theorem smallTable : badLayers = 0 := by decide +kernel
theorem sixTable : badSix = 0 := by decide +kernel

theorem add_sound {s x P : Nat} (hs : s < size) (e : (addExcept x P).testBit s = true) :
    ∃ i ∈ cells, i ≠ x ∧ s.testBit i = false ∧
      2^i+s < size ∧ P.testBit (2^i+s) = true := by
  obtain ⟨i,hi,h⟩ := (join_bit _ _ _).mp e
  by_cases hn : i=x
  · simp [hn] at h
  · simp only [if_neg hn, Nat.testBit_and,Bool.and_eq_true,inv_bit hs,col_bit hs hi,
      Bool.not_eq_true',Nat.testBit_shiftRight] at h
    have h0 : s.testBit i = false := by simpa using h.1
    exact ⟨i,hi,hn,h0,raised_lt hs hi h0,by simpa [Nat.shiftLeft_eq] using h.2⟩


theorem countMono {p q : Nat → Bool} {l : List Nat}
    (h : ∀ i ∈ l, p i = true → q i = true) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have a := h i (by simp)
    have b := ih (fun j hj => h j (by simp [hj]))
    simp only [List.countP_cons]
    split <;> split <;> first | omega | contradiction | solve_by_elim

theorem one_cell {i : Nat} (hi : i ∈ cells) :
    cells.countP (fun j => decide (i=j)) = 1 := by
  have d : cells.Nodup := List.nodup_range
  have h := d.count (a:=i)
  rw [if_pos hi] at h
  rw [← h, List.count_eq_countP]
  apply List.countP_congr
  intro j _
  rw [decide_eq_true_eq,beq_iff_eq]
  exact eq_comm

theorem card_raise {i s : Nat} (hi : i ∈ cells) (h : s.testBit i = false) :
    card (2^i+s) = card s + 1 := by
  rw [← one_cell hi]
  unfold card
  generalize cells = l
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.countP_cons,raised s i h]
    by_cases e : i = j
    · subst j; simp [h]; omega
    · simp [e]; omega

theorem catch_sound {s x : Nat} (hs : s < size) (hx : x ∈ cells)
    (hc : (catches x).testBit s = true) : ∃ t, Move s t ∧ removed s t x = true := by
  rw [catches, Nat.testBit_and, Bool.and_eq_true, col_bit hs hx, Nat.testBit_shiftLeft,
    Nat.shiftLeft_eq, Nat.one_mul] at hc
  have hle := Nat.ge_two_pow_of_testBit hc.1
  let a := s - 2^x
  have eq : 2^x+a = s := Nat.add_sub_of_le hle
  have az : a.testBit x = false := by
    have h := Nat.testBit_two_pow_add_eq a x
    rw [eq,hc.1] at h
    simpa using h.symm
  have small : a < size := Nat.lt_of_le_of_lt (Nat.sub_le ..) hs
  simp only [Bool.and_eq_true] at hc
  obtain ⟨i,hi,nix,ai,si,hit⟩ := add_sound (x:=x) (P:=addExcept x valid) small
    hc.2.2
  obtain ⟨j,hj,njx,aj,sj,ok⟩ := add_sound si hit
  refine ⟨2^j+(2^i+a), ⟨(valid_bit sj).mp ok, ?_, ?_⟩, ?_⟩
  · rw [card_raise hj aj,card_raise hi ai,← eq,card_raise hx az]
  · rw [← one_cell hx]
    apply countMono
    intro u _ hu
    by_cases e : x = u
    · exact decide_eq_true e
    · rw [removed,← eq,raised _ _ az,raised _ _ aj,raised _ _ ai] at hu
      simp [e] at hu
      have vv := hu.1.symm.trans hu.2.2.2
      cases vv
  · simp [removed,hc.1,raised _ _ aj,raised _ _ ai,njx,nix,az]

theorem few_blocked {s k : Nat} (h : Legal s) (hk : card s = 2*k)
    (lo : 1 ≤ k) (up : k ≤ 3) :
    cells.countP (fun i => (blocked i).testBit s) ≤ (if k=3 then 1 else 0) := by
  split
  next e =>
    subst k
    have l := (layer_bit h.1 6).mpr ⟨h,hk⟩
    have u : ¬badSix.testBit s = true := by simp [sixTable]
    rw [badSix,Nat.testBit_and,l,Bool.true_and,ge_bit h.1] at u
    omega
  next e =>
    have l : (layer 2 ||| layer 4).testBit s = true := by
      rw [Nat.testBit_or,Bool.or_eq_true,layer_bit h.1,layer_bit h.1]
      exact if a : k=1 then Or.inl ⟨h,by omega⟩ else Or.inr ⟨h,by omega⟩
    have u : ¬badLayers.testBit s = true := by simp [smallTable]
    rw [badLayers,Nat.testBit_and,l,Bool.true_and,ge_bit h.1] at u
    omega

theorem can_remove {s k : Nat} (h : Legal s) (hk : card s = 2*k)
    (lo : 1 ≤ k) (up : k ≤ 3) (p : Colour)
    (sub : ∀ i ∈ cells, p i = true → s.testBit i = true)
    (many : (if k=3 then 1 else 0) < cells.countP p) :
    ∃ t, Move s t ∧ ∃ i ∈ cells, p i = true ∧ removed s t i = true := by
  apply Classical.byContradiction
  intro bad
  have a := few_blocked h hk lo up
  have c : cells.countP p ≤ cells.countP (fun i => (blocked i).testBit s) := by
    apply countMono
    intro i hi hp
    rw [blocked,Nat.testBit_and,col_bit h.1 hi,sub i hi hp,Bool.true_and,inv_bit h.1,neg_bit]
    intro hc
    obtain ⟨t,m,rem⟩ := catch_sound h.1 hi hc
    exact bad ⟨t,m,i,hi,hp,rem⟩
  omega
end PG
