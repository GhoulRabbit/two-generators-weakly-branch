import BqLogs
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch

variable {X : Type}

variable {d l k a n m c t : ℕ}

def factor (d l : ℕ) : ℝ := ((d:ℝ)^l - 1) / (d:ℝ)^l

theorem real_base (hd : 2 ≤ d) : 2 ≤ (d:ℝ) := by exact_mod_cast hd

theorem base_unit (hd : 2 ≤ d) : 1 ≤ (d:ℝ) := by linarith [real_base hd]

theorem block_big (hd : 2 ≤ d) (hl : 0 < l) : 2 ≤ (d:ℝ)^l := by
  exact_mod_cast (show 2 ≤ d^l from hd.trans (Nat.le_self_pow hl.ne' _))

theorem factor_range (hd : 2 ≤ d) (hl : 0 < l) :
    1/2 ≤ factor d l ∧ factor d l < 1 := by
  have p := block_big hd hl
  have e : 0 < (d:ℝ)^l := by linarith
  rw [factor,le_div_iff₀ e,div_lt_iff₀ e]
  constructor <;> linarith

theorem factor_pos (hd : 2 ≤ d) (hl : 0 < l) : 0 < factor d l :=
  lt_of_lt_of_le (by norm_num) (factor_range hd hl).1

theorem rate_lower (hd : 2 ≤ d) (hl : 0 < l) (ha : a ≤ m) :
    1 ≤ factor d l ^ a * (d:ℝ)^m := by
  have e : 1 ≤ factor d l * (d:ℝ) :=
    le_trans (by norm_num : (1:ℝ) ≤ 1/2 * 2) (mul_le_mul
      (factor_range hd hl).1 (real_base hd) (by norm_num) (factor_pos hd hl).le)
  have w := one_le_pow₀ (n := a) e
  rw [mul_pow] at w
  exact w.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (base_unit hd) ha)
    (pow_pos (factor_pos hd hl) _).le)

theorem cycle_eq (hd : 2 ≤ d) (m : ℕ) :
    (cycles d l m : ℝ) = factor d l ^ (m/l) * (d:ℝ)^m := by
  have u : (d:ℝ)^m = (d:ℝ)^(m%l) * ((d:ℝ)^l)^(m/l) := by
    rw [← pow_mul,← pow_add,Nat.mod_add_div]
  have pd : (d:ℝ) ≠ 0 := by linarith [real_base hd]
  have e : 1 ≤ d^l := one_le_pow₀ (by omega)
  unfold cycles factor
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_sub e,Nat.cast_one,
    Nat.cast_pow,u,div_pow,mul_left_comm,div_mul_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ pd))]

theorem cycle_small (hd : 2 ≤ d) (hl : 0 < l) (ha : l*a ≤ m) :
    (cycles d l m : ℝ)+1 ≤ 2*(factor d l ^ a * (d:ℝ)^m) := by
  have w : a ≤ m/l := (Nat.le_div_iff_mul_le hl).mpr (by rwa [mul_comm])
  have y : a ≤ m := le_trans (by simpa using Nat.mul_le_mul_right a hl) ha
  have e := mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (factor_pos hd hl).le (factor_range hd hl).2.le w)
    (show 0 ≤ (d:ℝ)^m by positivity)
  rw [cycle_eq hd]
  linarith only [e,rate_lower hd hl y]

def slope (d l : ℕ) := bits 2 / (d:ℝ)^l

theorem slope_pos (hd : 2 ≤ d) (l : ℕ) : 0 < slope d l := by
  have h : 0 < bits 2 := Real.log_pos (by norm_num)
  have e : 0 < (d:ℝ) := by linarith [real_base hd]
  exact div_pos h (pow_pos e _)

theorem lower_growth [Finite X] {G K N : Sg X}
    (T : System G K c) (R : Kernel G N) (hd : 2 ≤ Nat.card X)
    {u : Row X l} {b : Aut X} (hb : b ∈ K) (hm : act b u.val ≠ u.val)
    (hk : l ≤ k) (h : Detected N k) :
    slope (Nat.card X) l * (Nat.card X:ℝ)^k ≤ mass N G := by
  have cut : N ≤ level X ((k-l)+l) := by rw [Nat.sub_add_cancel hk];exact h.fixes
  have q := bits_mono (by positivity) (size_lower T R hb hm cut)
  rw [bits_pow,Nat.cast_pow] at q
  apply le_trans _ q
  have p : 0 < (Nat.card X:ℝ) := by linarith [real_base hd]
  have e : (Nat.card X:ℝ)^k = (Nat.card X:ℝ)^l * (Nat.card X:ℝ)^(k-l) := by
    rw [← pow_add,Nat.add_sub_of_le hk]
  rw [slope,e,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ p.ne'),mul_comm]

theorem upper_growth [Finite X] {G K N : Sg X}
    (T : System G K c) (R : Kernel G N) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) (h : Detected N k) :
    mass N G ≤ ((Nat.card X:ℝ)^(t+1)*bits (letters X)) * (Nat.card X:ℝ)^k := by
  have r := bits_mono (R.fin le_rfl) (size_upper T R hd h dt)
  rw [bits_pow,Nat.cast_pow,show k+1+t = t+1+k by omega,pow_add] at r
  exact r.trans (by ring_nf;exact le_rfl)

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.real_base
#print axioms PatternCharacters.RegularTree.Branch.base_unit
#print axioms PatternCharacters.RegularTree.Branch.block_big
#print axioms PatternCharacters.RegularTree.Branch.factor_range
#print axioms PatternCharacters.RegularTree.Branch.factor_pos
#print axioms PatternCharacters.RegularTree.Branch.rate_lower
#print axioms PatternCharacters.RegularTree.Branch.cycle_eq
#print axioms PatternCharacters.RegularTree.Branch.cycle_small
#print axioms PatternCharacters.RegularTree.Branch.slope_pos
#print axioms PatternCharacters.RegularTree.Branch.lower_growth
#print axioms PatternCharacters.RegularTree.Branch.upper_growth
