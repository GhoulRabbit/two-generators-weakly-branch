import BqKernel
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters
namespace RegularTree
namespace Branch

variable {X : Type}

def period (a : Aut X) (v : List X) : ℕ := Function.minimalPeriod (act a) v

theorem action_step (a : Aut X) (v : List X) (n : ℕ) :
    act (a^n) v = (act a)^[n] v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',act_mul,ih,Function.iterate_succ_apply']

theorem returns (a : Aut X) (v : List X) (n : ℕ) :
    act (a^n) v = v ↔ period a v ∣ n := by
  rw [action_step]
  exact Function.isPeriodicPt_iff_minimalPeriod_dvd

theorem home (a : Aut X) (v : List X) : act (a^period a v) v = v :=
  (returns a v _).mpr dvd_rfl

theorem period_pos [Finite X] (a : Aut X) (v : List X) : 0 < period a v := by
  let M := level X v.length
  let n := Nat.card (Aut X ⧸ M)
  have h : a^n ∈ M := by
    rw [← QuotientGroup.eq_one_iff,QuotientGroup.mk_pow]
    exact pow_card_eq_one'
  exact Nat.pos_of_dvd_of_pos ((returns a v n).mp (h v le_rfl))
    (Nat.card_pos (α := Aut X ⧸ M))

theorem period_dvd (a : Aut X) {v w : List X} (e : v <+: w) :
    period a v ∣ period a w := by
  obtain ⟨z,rfl⟩ := e
  apply (returns _ _ _).mp
  have h := home a (v++z)
  rw [below_act] at h
  exact List.append_inj_left h (length_preserved _ _)

theorem same_orbit_power (a : Aut X) (v : List X) {m n : ℕ} (h : m ≤ n) :
    act (a^m) v = act (a^n) v ↔ period a v ∣ n-m := by
  rw [← returns]
  have e : a^n = a^m * a^(n-m) := by rw [← pow_add,Nat.add_sub_of_le h]
  rw [e,act_mul,Equiv.apply_eq_iff_eq,eq_comm]

theorem agree_pow {n : ℕ} {a b : Aut X} (e : Agreement n a b) (j : ℕ) :
    Agreement n (a^j) (b^j) := by
  induction j with
  | zero => rw [pow_zero,pow_zero];exact same _ _
  | succ j ih => rw [pow_succ,pow_succ];exact ih.mul e

theorem period_eq {n : ℕ} {a b : Aut X} (e : Agreement n a b)
    {v : List X} (h : v.length ≤ n) : period a v = period b v := by
  apply Nat.dvd_antisymm
  · rw [← returns,eq_level (agree_pow e _) _ h,home]
  · rw [← returns,← eq_level (agree_pow e _) _ h,home]

/-- Change a return section exactly once, at the start of a circuit. -/
theorem twist_loop [Finite X] {n : ℕ} {v : Row X n} (a : Aut X) (b : Row X n → Aut X)
    (off : ∀ i, 0 < i → i < period a v.val → b (atRow (a^i) v) = 1)
    (w : List X) :
    act ((a * layer b) ^ period a v.val) (v.val ++ w) =
      act (a ^ period a v.val) (v.val ++ act (b v) w) := by
  suffices ∀ i, 0 < i → i ≤ period a v.val →
      act ((a * layer b) ^ i) (v.val ++ w) = act (a ^ i) (v.val ++ act (b v) w) from
    this _ (period_pos _ _) le_rfl
  intro i pos le
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases e : i = 0
    · subst i
      rw [pow_one,pow_one,act_mul,layer_on]
    have t := ih (by omega) (by omega)
    rw [pow_succ',pow_succ' a, act_mul,t,act_mul a,act_mul a,below_act (a^i)]
    change act a (act (layer b) ((atRow (a^i) v).val ++ _)) = _
    rw [layer_on,off _ (by omega) (by omega),act_one]
    rfl

theorem return_choice {l : ℕ} (u : Row X l) {b : Aut X} (e : act b u.val ≠ u.val)
    (a : Aut X) (v : List X) :
    ∃ z : Aut X, (z = 1 ∨ z = b) ∧
      act (a^period a v) (v ++ act z u.val) ≠ v ++ u.val := by
  by_cases q : act (a^period a v) (v ++ u.val) = v ++ u.val
  · refine ⟨b,Or.inr rfl,fun t => e (List.append_cancel_left (as := v) ?_)⟩
    exact (act (a^period a v)).injective (t.trans q.symm)
  · exact ⟨1,Or.inl rfl,q⟩

theorem twist_move [Finite X] {n l : ℕ} (v : Row X n) (u : Row X l)
    (a : Aut X) (b : Row X n → Aut X)
    (off : ∀ i, 0 < i → i < period a v.val → b (atRow (a^i) v) = 1)
    (h : act (a^period a v.val) (v.val ++ act (b v) u.val) ≠ v.val ++ u.val) :
    2 * period a v.val ≤ period (a * layer b) (v.val ++ u.val) := by
  have h' : Agreement n a (a * layer b) := by
    show a⁻¹ * (a * layer b) ∈ level X n
    rw [inv_mul_cancel_left]
    exact layer_le _
  have hd := period_dvd (a * layer b) (List.prefix_append v.val u.val)
  rw [← period_eq h' v.property.le] at hd
  have p := period_pos (a * layer b) (v.val ++ u.val)
  have e : period a v.val ≠ period (a * layer b) (v.val ++ u.val) := by
    intro e
    apply h
    rw [← twist_loop a b off,e,home]
  obtain ⟨t,ht⟩ := hd
  have s : 2 ≤ t := by
    by_contra! lt
    have w : t = 0 ∨ t = 1 := by omega
    rcases w with rfl|rfl
    · simp [ht] at p
    · simp [ht] at e
  rw [ht,mul_comm 2]
  exact Nat.mul_le_mul_left _ s

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.action_step
#print axioms PatternCharacters.RegularTree.Branch.returns
#print axioms PatternCharacters.RegularTree.Branch.home
#print axioms PatternCharacters.RegularTree.Branch.period_pos
#print axioms PatternCharacters.RegularTree.Branch.period_dvd
#print axioms PatternCharacters.RegularTree.Branch.same_orbit_power
#print axioms PatternCharacters.RegularTree.Branch.agree_pow
#print axioms PatternCharacters.RegularTree.Branch.period_eq
#print axioms PatternCharacters.RegularTree.Branch.twist_loop
#print axioms PatternCharacters.RegularTree.Branch.return_choice
#print axioms PatternCharacters.RegularTree.Branch.twist_move
