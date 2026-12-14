import Prisoners.Toggle
namespace PG
set_option maxHeartbeats 6000000

theorem initial : Legal 0 := by
  apply (valid_bit (s:=0) (by decide)).mp
  decide +kernel

theorem live {s k : Nat} (h : Legal s) (hk : card s = 2*k)
    (base : k=0 → s=0) (up : k ≤ 3) : ∃ t, Move s t := by
  by_cases e : k=0
  · have z := base e
    subst s
    refine ⟨1, ?_, by decide +kernel, by decide +kernel⟩
    apply (valid_bit (s:=1) (by decide)).mp
    decide +kernel
  have many : (if k=3 then 1 else 0) < card s := by split <;> omega
  obtain ⟨t,m,_⟩ := can_remove h hk (by omega) up s.testBit (fun _ _ hh => hh) many
  exact ⟨t,m⟩

theorem good_red {s k : Nat} (h : Legal s) (hk : card s = 2*k)
    (base : k=0 → s=0) (up : k ≤ 3) (r : Colour)
    (keep : k ≤ reds s r + 1) :
    ∃ t, Move s t ∧ k+1 ≤ reds t (paint true s t r) := by
  by_cases ok : k ≤ reds s r
  · obtain ⟨t,m⟩ := live h hk base up
    exact ⟨t,m,by rw [red_change m]; omega⟩
  have b := total s r
  have many : (if k=3 then 1 else 0) < blues s r := by split <;> omega
  obtain ⟨t,m,i,hi,hb,kill⟩ := can_remove h hk (by omega) up
    (fun i => s.testBit i && !r i) (by intro i _ hh; simp at hh; exact hh.1) many
  simp at hb
  have positive := blue_present s t r hi kill hb.2
  exact ⟨t,m,by rw [red_change m]; omega⟩

def lower (a b : Nat) : Prop := b ≤ a+2

/-- Red's inductive bound just before each Red turn. -/
theorem red_ind (k s : Nat) (r : Colour) (h : Legal s) (hk : card s = 2*k)
    (base : k=0 → s=0) (up : k ≤ 4) (keep : k ≤ reds s r + 1) :
    Forces true lower true s r := by
  by_cases e : k = 4
  · by_cases fin : Terminal s
    · have := total s r
      exact .stop fin (by unfold lower; omega)
    · have ex : ∃ t, Move s t := Classical.byContradiction (fun bad => fin bad)
      obtain ⟨t,m⟩ := ex
      refine .own m (.stop ?_ ?_)
      · rintro ⟨u,v⟩
        have := capacity_le v.1
        have := m.2.1
        have := v.2.1
        omega
      · have := total t (paint true s t r)
        have := m.2.1
        unfold lower
        have := red_change m r
        omega
  obtain ⟨t,m,rt⟩ := good_red h hk base (by omega) r keep
  refine .own m ?_
  have ht := m.2.1
  by_cases fin : Terminal t
  · have := total t (paint true s t r)
    exact .stop fin (by unfold lower; omega)
  · have ex : ∃ u, Move t u := Classical.byContradiction (fun bad => fin bad)
    refine .other ex ?_
    intro u v
    have hv := v.2.1
    have changed := blue_change t u (paint true s t r)
    have losses := lost_total t u (paint true s t r)
    have hdrop := v.2.2
    exact red_ind (k+1) u _ v.1 (by omega) (by omega) (by omega) (by simp only [Bool.not_true]; omega)
termination_by 4-k
decreasing_by omega

theorem red_guarantee : Forces true lower true 0 empty :=
  red_ind 0 0 empty initial (by decide +kernel) (by simp) (by decide) (by omega)

#print axioms red_guarantee
end PG
