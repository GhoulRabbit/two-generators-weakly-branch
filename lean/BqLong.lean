import BqCycles
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters
namespace RegularTree
namespace Branch

variable {X : Type}

variable {G K : Sg X} {c n l r : ℕ}

theorem moved_length {b : Aut X} {u : Row X l} (h : act b u.val ≠ u.val) : 0 < l := by
  by_contra! q
  have z := List.length_eq_zero_iff.mp (u.property.trans (Nat.eq_zero_of_le_zero q))
  exact h (by rw [z,act_nil])

theorem doubles [Finite X] (T : System G K c) {u : Row X l}
    {b : Aut X} (hb : b ∈ K) (move : act b u.val ≠ u.val) (v : Row X n)
    {a : Aut X} (ha : a ∈ K) :
    ∃ g ∈ K, 2 * period a v.val ≤ period g (v.val ++ u.val) := by
  obtain ⟨z,hz,e⟩ := return_choice u move a v.val
  let f := fun w => if w = v then z else (1 : Aut X)
  have hf (w) : f w ∈ K := by
    dsimp only [f]
    split
    · rcases hz with ht|ht <;> rw [ht]
      · exact K.one_mem
      · exact hb
    · exact K.one_mem
  refine ⟨a*layer f,K.mul_mem ha (T.patch_in Antichain.row hf),twist_move v u a f ?_ ?_⟩
  · intro i hi li
    refine ite_eq_right (fun r => ?_)
    have d := (returns a v.val i).mp (congrArg Subtype.val r)
    exact Nat.not_le.mpr li (Nat.le_of_dvd hi d)
  · rw [show f v = z from ite_eq_left rfl]
    exact e

theorem arbitrary_period [Finite X] (T : System G K c) {u : Row X l}
    {b : Aut X} (hb : b ∈ K) (move : act b u.val ≠ u.val) (j : ℕ) :
    ∃ a ∈ K, ∃ v : Row X (l*j), 2^j ≤ period a v.val := by
  induction j with
  | zero =>
    exact ⟨1,K.one_mem,⟨[],by simp⟩,period_pos _ _⟩
  | succ j ih =>
    obtain ⟨a,ha,v,hv⟩ := ih
    obtain ⟨g,hg,e⟩ := doubles T hb move v ha
    rw [Nat.mul_succ,pow_succ']
    exact ⟨g,hg,join v u,(Nat.mul_le_mul_left _ hv).trans e⟩

/-- Distinct positive differences. If the upper index grows, even
    the smallest new difference exceeds every previous difference. -/
def tick {r : ℕ} (i : Fin r) : ℕ := 2^i.val

theorem tick_pos (i : Fin r) : 0 < tick i := pow_pos (by decide) _

theorem tick_mono {i j : Fin r} (e : i < j) : tick i < tick j :=
  Nat.pow_lt_pow_right (by decide) e

theorem tick_inject : Function.Injective (@tick r) := by
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((tick_mono h).ne e)
  · exact h
  · exact False.elim ((tick_mono h).ne e.symm)

theorem tick_size (i : Fin r) : tick i < 2^r := Nat.pow_lt_pow_right (by decide) i.isLt

theorem tick_twice {i j : Fin r} (h : i < j) : 2 * tick i ≤ tick j := by
  unfold tick
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) h

theorem tick_eq {i j p q : Fin r} (h : j < i)
    (e : tick p = (tick i - tick j) + tick q) : p = i ∧ q = j := by
  have u := tick_mono h
  have l : q < p := by
    rcases lt_trichotomy q p with a|a|a
    · exact a
    · rw [a] at e
      omega
    · have := tick_mono a
      omega
  have v := tick_pos q
  have w := tick_pos j
  rcases lt_trichotomy p i with a|a|a
  · have := tick_twice h
    have := tick_twice a
    omega
  · exact ⟨a,tick_inject (by rw [a] at e;omega)⟩
  · have := tick_twice l
    have := tick_twice a
    omega

def Long (r : ℕ) (g : Aut X) (z : Row X n) : Prop := 2^(r+1) ≤ period g z.val

theorem long_distinct {g : Aut X} {z : Row X n} (h : Long r g z) {i j : ℕ}
    (a : i < 2^(r+1)) (b : j < 2^(r+1)) :
    act (g^i) z.val = act (g^j) z.val → i = j := by
  intro e
  unfold Long at h
  rcases lt_trichotomy i j with u|u|u
  · have d := (same_orbit_power g z.val u.le).mp e
    have := Nat.le_of_dvd (by omega : 0 < j-i) d
    omega
  · exact u
  · have d := (same_orbit_power g z.val u.le).mp e.symm
    have := Nat.le_of_dvd (by omega : 0 < i-j) d
    omega

theorem move_small {g : Aut X} {z : Row X n} (h : Long r g z) {i : ℕ}
    (p : 0 < i) (q : i < 2^(r+1)) : act (g^i) z.val ≠ z.val := by
  intro e
  have f := Nat.le_of_dvd p ((returns g z.val i).mp e)
  exact Nat.not_lt.mpr (le_trans h f) q

theorem tick_bound (i : Fin r) : tick i < 2^(r+1) := by
  rw [pow_succ']
  have := tick_size i
  omega

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.moved_length
#print axioms PatternCharacters.RegularTree.Branch.doubles
#print axioms PatternCharacters.RegularTree.Branch.arbitrary_period
#print axioms PatternCharacters.RegularTree.Branch.tick_pos
#print axioms PatternCharacters.RegularTree.Branch.tick_mono
#print axioms PatternCharacters.RegularTree.Branch.tick_inject
#print axioms PatternCharacters.RegularTree.Branch.tick_size
#print axioms PatternCharacters.RegularTree.Branch.tick_twice
#print axioms PatternCharacters.RegularTree.Branch.tick_eq
#print axioms PatternCharacters.RegularTree.Branch.long_distinct
#print axioms PatternCharacters.RegularTree.Branch.move_small
#print axioms PatternCharacters.RegularTree.Branch.tick_bound
