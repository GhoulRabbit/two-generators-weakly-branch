import BqScale
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch

variable {X : Type}

/-- Exact integer estimates, before taking logarithms. A and B are the
    cardinalities of the ambient cut and the alphabet for terminal data. -/
structure Ledger (d l n m A B u q a b r s : ℕ) : Prop where
  total : q ≤ u^(d^n) * A
  reverse : u^(d^n) ≤ q * (B^(cycles d l m+1))^(d^n)
  high : b ≤ u^s * A
  low : u^r ≤ a * (B^(cycles d l m+1))^r

variable {G H K N J : Sg X} {c k t n m l : ℕ} [Finite X]

theorem cap_upper (T : System G K c) (R : Kernel G N) (d : 2 ≤ Nat.card X)
    (h : H ≤ G) {s : Set (Row X n)} (p : Supports s H) (w : Row X n) :
    N.relIndex H ≤ (N.relIndex (arm K w.val))^Nat.card s *
      letters X ^ (Nat.card X ^ (n+c)) :=
  (upper_code T R h p w).trans (Nat.mul_le_mul_left _ (cut_bound d _))

theorem cap_lower (T : System G K c) (R : Kernel G N) (d : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆)
    {u : Row X l} {b : Aut X} (hb : b ∈ K) (move : act b u.val ≠ u.val)
    (h : Detected N (n+m)) (j : J ≤ G) {s : Set (Row X n)}
    (p : Includes s (hull ⁅K,K⁆) J) (w : Row X n) :
    N.relIndex (arm K w.val)^Nat.card s ≤ N.relIndex J *
      ((letters X ^ (Nat.card X ^ (t+1)))^(cycles (Nat.card X) l m+1))^Nat.card s := by
  let B := letters X ^ (Nat.card X ^ (t+1))
  have cut := h.fixes.trans (level_le (Nat.le_add_right n m))
  have lo : G ⊓ level X (n+(m+(t+1))) ≤ N := by
    rw [show n+(m+(t+1)) = n+m+1+t by omega]
    exact sandwich T R h dt
  obtain ⟨g,hg,f,hf,bf⟩ := cover T hb move m
  have bd (v : Row X n) :
      (privateKernel K N v.val).relIndex (project K N v cut) ≤
      B^(cycles (Nat.card X) l m) :=
    (arm_loss T R v cut h.fixes lo hg hf).trans
      ((Nat.pow_le_pow_left (cut_bound d _) _).trans
        (Nat.pow_le_pow_right (pow_pos (letters_pos X) _) bf))
  have ded : K ⊓ level X (t+1) ≤ hull ⁅K,K⁆ :=
    le_trans (inf_le_inf T.sub (level_le (Nat.le_succ t))) dt
  have q : (hull ⁅K,K⁆).relIndex K ≤ B := (index_below ded).trans (cut_bound d _)
  refine (lower_code T R j (derived_inside T) (finite_of_over ded) p cut w bd).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ q

theorem count_full (X : Type) [Finite X] (n : ℕ) :
    Nat.card (Set.univ : Set (Row X n)) = Nat.card X ^ n :=
  (Nat.card_congr (Equiv.Set.univ _)).trans (row_card n)

/-- A comparison for every pair of lower and upper sets in every
    finite quotient. All four estimates use the very same arm. -/
theorem capacity (T : System G K c) (R : Kernel G N) (d : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆)
    {u : Row X l} {b : Aut X} (hb : b ∈ K) (move : act b u.val ≠ u.val)
    (h : Detected N (n+m)) (j : J ≤ G) (i : H ≤ G)
    {r s : Set (Row X n)}
    (inc : Includes r (hull ⁅K,K⁆) J) (sup : Supports s H) (w : Row X n) :
    Ledger (Nat.card X) l n m (letters X ^ (Nat.card X ^ (n+c)))
      (letters X ^ (Nat.card X ^ (t+1))) (N.relIndex (arm K w.val))
      (N.relIndex G) (N.relIndex J) (N.relIndex H) (Nat.card r) (Nat.card s) := by
  have all : Includes (Set.univ : Set (Row X n)) (hull ⁅K,K⁆) G :=
    fun v _ _ hx => T.sub (T.localize v.val (derived_inside T hx))
  have a := cap_upper T R d le_rfl Supports.trivial w
  have e := cap_lower T R d dt hb move h le_rfl all w
  rw [count_full] at a e
  exact ⟨a,e,cap_upper T R d i sup w,cap_lower T R d dt hb move h j inc w⟩

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.cap_upper
#print axioms PatternCharacters.RegularTree.Branch.cap_lower
#print axioms PatternCharacters.RegularTree.Branch.count_full
#print axioms PatternCharacters.RegularTree.Branch.capacity
