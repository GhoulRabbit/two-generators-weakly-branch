import BqRate
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch

variable {X : Type}

variable {d l k a n m c t : ℕ}

def coeff (d l c t : ℕ) (L : ℝ) :=
  1 + (((d:ℝ)^c + 4*(d:ℝ)^(t+1))*L)/slope d l

theorem coeff_one (hd : 2 ≤ d) (l c t : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    1 ≤ coeff d l c t L :=
  le_add_of_nonneg_right (div_nonneg (by positivity) (slope_pos hd _).le)

theorem relative_error (hd : 2 ≤ d) (hl : 0 < l)
    (ha : l*a ≤ m) {y L : ℝ} (hL : 0 ≤ L) (lo : slope d l * (d:ℝ)^(n+m) ≤ y) :
    factor d l ^ a * y + (d:ℝ)^(n+c)*L +
      2*(d:ℝ)^n*(((cycles d l m:ℝ)+1)*((d:ℝ)^(t+1)*L)) ≤
      coeff d l c t L * factor d l ^ a * y := by
  have p := factor_pos hd hl
  have v := slope_pos hd l
  have z : 0 ≤ ((d:ℝ)^c + 4*(d:ℝ)^(t+1))*L := by positivity
  have q := mul_le_mul_of_nonneg_right (rate_lower hd hl
    (show a ≤ m from le_trans (by simpa using Nat.mul_le_mul_right a hl) ha))
    (show 0 ≤ (d:ℝ)^(n+c)*L by positivity)
  have u := mul_le_mul_of_nonneg_right (cycle_small hd hl ha)
    (show 0 ≤ 2*(d:ℝ)^n*((d:ℝ)^(t+1)*L) by positivity)
  have e := mul_le_mul_of_nonneg_left lo
    (show 0 ≤ (((d:ℝ)^c+4*(d:ℝ)^(t+1))*L)/slope d l * factor d l ^ a by positivity)
  rw [← mul_assoc _ (slope d l) _, mul_right_comm _ _ (slope d l),
    div_mul_cancel₀ _ v.ne',pow_add (d:ℝ) n m] at e
  rw [pow_add (d:ℝ) n c] at q ⊢
  unfold coeff
  linarith only [q,u,e]

variable [Finite X] {G K N H J : Sg X}

theorem cylinder_error (T : System G K c) (R : Kernel G N) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆)
    {u : Row X l} {b : Aut X} (hb : b ∈ K) (move : act b u.val ≠ u.val)
    (h : Detected N (n+m)) (j : J ≤ G) (i : H ≤ G) (w : Row X n)
    {r s : Set (Row X n)}
    (inc : Includes r (hull ⁅K,K⁆) J) (sup : Supports s H)
    (lk : l ≤ n+m) (ha : l*a ≤ m)
    {α : ℝ} (pa : 0 ≤ α) (qa : α ≤ 1)
    (low : (α-factor (Nat.card X) l ^ a)*(Nat.card X:ℝ)^n ≤ (Nat.card r:ℝ))
    (high : (Nat.card s:ℝ) ≤ (α+factor (Nat.card X) l ^ a)*(Nat.card X:ℝ)^n) :
    let e := coeff (Nat.card X) l c t (bits (letters X)) *
      factor (Nat.card X) l ^ a * mass N G
    α*mass N G - e ≤ mass N J ∧ mass N H ≤ α*mass N G + e := by
  have hl := moved_length move
  have e := capacity T R hd dt hb move h j i inc sup w
  have p := (letters_pos X).ne'
  have f := R.fin ((T.arm_in w.val).trans T.sub)
  have q := take_logs e (pow_ne_zero _ p) (pow_ne_zero _ p) f
    (R.fin le_rfl) (R.fin j) (R.fin i)
  rw [bits_pow,bits_pow,Nat.cast_pow,Nat.cast_pow] at q
  have rd : (Nat.card r:ℝ) ≤ (Nat.card X:ℝ)^n := by
    have t : Nat.card r ≤ Nat.card X^n :=
      (Nat.card_le_card_of_injective (fun v : r => (v.val : Row X n))
        Subtype.val_injective).trans (row_card _).le
    exact_mod_cast t
  have p0 := bits_nonneg p
  obtain ⟨x,y⟩ := squeeze_counts q pa qa (pow_pos (factor_pos hd hl) _).le
    (pow_le_one₀ (factor_pos hd hl).le (factor_range hd hl).2.le)
    (bits_nonneg f) (by positivity) (by positivity) (by positivity) low high rd
  have t' := relative_error (c := c) (t := t) hd hl ha p0
    (lower_growth T R hd hb move lk h)
  exact ⟨le_trans (sub_le_sub_left t' _) x,y.trans (add_le_add_right t' _)⟩

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.coeff_one
#print axioms PatternCharacters.RegularTree.Branch.relative_error
#print axioms PatternCharacters.RegularTree.Branch.cylinder_error
