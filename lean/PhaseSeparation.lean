import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Distinguishing countably many invariant pieces by the phase of a shift. -/
namespace BranchPhase

/-- A positive divisor of a power of b cannot see the factor 1 + b*u. -/
theorem remove_unit {t b u x : ℤ} {n : ℕ} (ht : t ∣ b ^ n)
    (hx : t ∣ x * (1 + b * u)) : t ∣ x := by
  suffices ∀ j : ℕ, t ∣ x * b ^ j → t ∣ x from
    this n (dvd_mul_of_dvd_right ht x)
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro h
    apply ih
    have h' := dvd_mul_of_dvd_left hx (b ^ j)
    rw [show x * (1 + b * u) * b ^ j = x * b ^ j + x * b ^ (j+1) * u by ring] at h'
    have h'' := dvd_sub h' (dvd_mul_of_dvd_left h u)
    simpa only [add_sub_cancel_right] using h''

/-- A nonzero first differing digit prevents a collision even when the actual
period has some, but not all, prime factors of b. -/
theorem exclude {b t c z : ℤ} {j n : ℕ} (hb : 1 < b)
    (smooth : t ∣ b ^ n) (size : (b^2)^(j+1) ≤ t)
    (div : c ∣ b)
    (digit : (b^2)^(j+1) ∣ z - (b^2)^j * c) : ¬ t ∣ z := by
  intro hz
  obtain ⟨k,hk⟩ := digit
  obtain ⟨a,ha⟩ := div
  have decomp : z = (b^2)^j * c * (1 + b * (a * k)) := by
    rw [pow_succ _ j] at hk
    calc
      z = (b^2)^j*c + (b^2)^j*b^2*k := by linarith
      _ = _ := by rw [ha]; ring
  rw [decomp] at hz
  have h1 := remove_unit smooth hz
  have m : t ∣ (b^2)^j*b := by
    rw [show (b^2)^j*b = (b^2)^j*c*a by rw [mul_assoc _ c a, ← ha]]
    exact dvd_mul_of_dvd_left h1 a
  have bpos : 0 < (b^2)^j := by positivity
  have zpos : 0 < (b^2)^j*b := by positivity
  have ht := Int.le_of_dvd zpos m
  rw [pow_succ _ j] at size
  exact (not_le_of_gt (mul_lt_mul_of_pos_left (show b < b^2 by nlinarith) bpos))
    (size.trans ht)

/-- A shift reserved for block i misses every occupied phase difference in
another block j. u is the offset coefficient, v a difference of phase digits,
w absorbs the list address, and e records the two types of positions. -/
theorem separate {b t u v w e : ℤ} {i j n : ℕ} (hb : 1 < b)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hne : i ≠ j)
    (smooth : t ∣ b ^ n) (size : (b^2)^(j+1) ≤ t)
    (du : u ∣ b) (dv : e = 1 → v ∣ b) (de : e ≠ 1 → 1-e ∣ b) :
    ¬ t ∣ (1+(b^2)^i*u+(b^2)^(i+1)*w) - (e+(b^2)^j*v) := by
  have hpow : 1 < b^2 := by nlinarith
  by_cases he : e = 1
  · subst e
    rcases lt_or_gt_of_ne hne with h | h
    · apply exclude (j:=i) hb smooth
        (le_trans (pow_le_pow_right₀ hpow.le (Nat.succ_le_succ h.le)) size) du
      rw [show (1+(b^2)^i*u+(b^2)^(i+1)*w) - (1+(b^2)^j*v) - (b^2)^i*u =
        (b^2)^(i+1)*w - (b^2)^j*v by ring]
      exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left (pow_dvd_pow _ h) _)
    · apply exclude hb smooth size (c:=-v) (by simpa using dv rfl)
      rw [show (1+(b^2)^i*u+(b^2)^(i+1)*w) - (1+(b^2)^j*v) - (b^2)^j*(-v) =
        (b^2)^i*u + (b^2)^(i+1)*w by ring]
      exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ h) _)
        (dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.succ_le_succ h.le)) _)
  · apply exclude (j:=0) hb smooth (le_trans (pow_le_pow_right₀ hpow.le (by omega)) size) (de he)
    rw [show (1+(b^2)^i*u+(b^2)^(i+1)*w) - (e+(b^2)^j*v) - (b^2)^0*(1-e) =
      (b^2)^i*u + (b^2)^(i+1)*w - (b^2)^j*v by ring]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _))
      (dvd_mul_of_dvd_left (pow_dvd_pow _ hj) _)


/-- A single factorial multiple accommodates all signed differences in the
finite phase alphabet, with no restriction on the number of blocks. -/
theorem signed_digit {b c : ℤ} {m : ℕ} (base : (m.factorial:ℤ) ∣ b)
    (hc : c ≠ 0) (small : -(m:ℤ) ≤ c ∧ c ≤ m) : c ∣ b := by
  apply dvd_trans _ base
  rw [Int.ofNat_dvd_right]
  apply Nat.dvd_factorial (Int.natAbs_pos.mpr hc)
  have h1 := Int.natCast_natAbs c
  have h2 := abs_le.mpr small
  omega

/-- The occupied phases are a bounded digit times R^j, plus a flag, with
R = b^2. Different flags have different digits. No phase in a foreign block
can be shifted onto another occupied phase of that block. -/
theorem no_overlap {b t u x y a a' w : ℤ} {i j n m : ℕ}
    (hb : 1 < b) (base : (m.factorial:ℤ) ∣ b) (hm : 2 ≤ m)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hne : i ≠ j)
    (smooth : t ∣ b ^ n) (size : (b^2)^(j+1) ≤ t)
    (hu : 1 ≤ u ∧ u ≤ m) (hx : 1 ≤ x ∧ x ≤ m) (hy : 1 ≤ y ∧ y ≤ m)
    (ha : 0 ≤ a ∧ a ≤ 1) (ha' : 0 ≤ a' ∧ a' ≤ 1)
    (color : x = y → a = a') :
    ¬ (a + (b^2)^j*x + (1+(b^2)^i*u+(b^2)^(i+1)*w)) ≡
      (a' + (b^2)^j*y) [ZMOD t] := by
  intro col
  apply separate (i:=i) (j:=j) (u:=u) (w:=w) (v:=y-x) (e:=a'-a)
    hb hi hj hne smooth size
  · apply signed_digit base <;> omega
  · intro h
    apply signed_digit base <;> omega
  · intro h
    apply signed_digit base <;> omega
  · have d := Int.modEq_iff_dvd.mp col.symm
    convert d using 1
    ring

end BranchPhase

#print axioms BranchPhase.remove_unit
#print axioms BranchPhase.exclude
#print axioms BranchPhase.separate
#print axioms BranchPhase.signed_digit
#print axioms BranchPhase.no_overlap
