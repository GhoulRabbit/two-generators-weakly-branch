import BqCylinders
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters
namespace RegularTree
namespace Branch

variable {X : Type}

def bits (q : ℕ) := Real.log (q:ℝ)

def mass (N H : Sg X) := bits (N.relindex H)

theorem bits_nonneg {q : ℕ} (h : q ≠ 0) : 0 ≤ bits q :=
  Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))

theorem bits_mono {p q : ℕ} (hp : p ≠ 0) (h : p ≤ q) : bits p ≤ bits q :=
  Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hp)) (by exact_mod_cast h)

theorem bits_pow (d n : ℕ) : bits (d^n) = (n:ℝ) * bits d := by
  rw [bits,Nat.cast_pow,Real.log_pow,bits]

theorem bits_times {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bits (a*b) = bits a + bits b := by
  simp only [bits,Nat.cast_mul]
  rw [Real.log_mul (by exact_mod_cast ha) (by exact_mod_cast hb)]

theorem mass_le [Finite X] {G H J N : Sg X} (R : Kernel G N)
    (h : H ≤ J) (j : J ≤ G) : mass N H ≤ mass N J :=
  bits_mono (R.fin (h.trans j)) (Subgroup.relindex_le_of_le_right h (R.fin j))

theorem mass_ge [Finite X] {G H N : Sg X} (R : Kernel G N) (h : H ≤ G) :
    0 ≤ mass N H := bits_nonneg (R.fin h)

structure LogLedger (D z y a b r s C E : ℝ) : Prop where
  total : y ≤ D*z + C
  reverse : D*z ≤ y + D*E
  high : b ≤ s*z + C
  low : r*z ≤ a + r*E

theorem take_logs {d l n m A B u q a b r s : ℕ}
    (e : Ledger d l n m A B u q a b r s)
    (ca : A ≠ 0) (cb : B ≠ 0) (hu : u ≠ 0) (hq : q ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    LogLedger ((d:ℝ)^n) (bits u) (bits q) (bits a) (bits b) r s
      (bits A) (((cycles d l m : ℝ) + 1) * bits B) := by
  have h1 := bits_mono hq e.total
  have h2 := bits_mono (pow_ne_zero _ hu) e.reverse
  have h3 := bits_mono hb e.high
  have h4 := bits_mono (pow_ne_zero _ hu) e.low
  rw [bits_times (pow_ne_zero _ hu) ca,bits_pow,Nat.cast_pow] at h1
  rw [bits_times hq (pow_ne_zero _ (pow_ne_zero _ cb)),bits_pow,bits_pow,bits_pow,
      Nat.cast_pow,Nat.cast_succ] at h2
  rw [bits_times (pow_ne_zero _ hu) ca,bits_pow] at h3
  rw [bits_times ha (pow_ne_zero _ (pow_ne_zero _ cb)),bits_pow,bits_pow,bits_pow,
      Nat.cast_succ] at h4
  exact ⟨h1,h2,h3,h4⟩

/-- The lower and upper sets can be different. -/
theorem squeeze_counts {D z y a b r s C E α δ : ℝ}
    (h : LogLedger D z y a b r s C E)
    (hA : 0 ≤ α) (hB : α ≤ 1) (hδ : 0 ≤ δ) (hd : δ ≤ 1)
    (hz : 0 ≤ z) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (lo : (α-δ)*D ≤ r) (hi : s ≤ (α+δ)*D) (rd : r ≤ D) :
    α*y - (δ*y + C + 2*D*E) ≤ a ∧ b ≤ α*y + (δ*y + C + 2*D*E) := by
  have l := mul_le_mul_of_nonneg_right lo hz
  have u := mul_le_mul_of_nonneg_right hi hz
  have p := mul_le_mul_of_nonneg_left h.total hA
  have q := mul_le_mul_of_nonneg_left h.reverse hδ
  have w := mul_le_mul_of_nonneg_left h.reverse hA
  have v := mul_le_mul_of_nonneg_right rd hE
  have ce := mul_le_mul_of_nonneg_right hB hC
  have e := mul_le_mul_of_nonneg_right hd (mul_nonneg hD hE)
  have j := mul_le_mul_of_nonneg_right hB (mul_nonneg hD hE)
  constructor
  · linarith only [h.low,l,p,q,v,ce,e]
  · linarith only [h.high,u,w,q,e,j]

theorem density {d a n r s : ℕ} {b : Digits d} {α δ : ℝ} (p : Tracks b α)
    (ha : a ≤ n) (lo : r = b.size a * d^(n-a)) (hi : s ≤ (b.size a+1) * d^(n-a))
    (suff : 1 ≤ δ * (d:ℝ)^a) :
    (α-δ)*(d:ℝ)^n ≤ (r:ℝ) ∧ (s:ℝ) ≤ (α+δ)*(d:ℝ)^n := by
  have q : (d:ℝ)^n = (d:ℝ)^a * (d:ℝ)^(n-a) := by rw [← pow_add,Nat.add_sub_of_le ha]
  have e := (p a)
  have g : 0 ≤ (d:ℝ)^(n-a) := by positivity
  constructor
  · rw [lo,Nat.cast_mul,Nat.cast_pow,q,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) g
  · apply le_trans (Nat.cast_le.mpr hi)
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,q,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) g

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.bits_nonneg
#print axioms PatternCharacters.RegularTree.Branch.bits_mono
#print axioms PatternCharacters.RegularTree.Branch.bits_pow
#print axioms PatternCharacters.RegularTree.Branch.bits_times
#print axioms PatternCharacters.RegularTree.Branch.mass_le
#print axioms PatternCharacters.RegularTree.Branch.mass_ge
#print axioms PatternCharacters.RegularTree.Branch.take_logs
#print axioms PatternCharacters.RegularTree.Branch.squeeze_counts
#print axioms PatternCharacters.RegularTree.Branch.density
