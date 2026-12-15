import PhaseSeparation

/-! Pairing two entries by a shift, simultaneously on countably many blocks. -/
namespace BranchPhase

/-- The possible offsets are 0,1 for first copies and 3,4 for second copies.
The high digit of the tag dominates all within-copy digit differences. -/
theorem pair_read {b t u x y a a' s s' : ℤ} {i j n m : ℕ}
    (hb : 1 < b) (base : (m.factorial:ℤ) ∣ b) (hm : 7 ≤ m)
    (hi : 1 ≤ i) (hj : 1 ≤ j)
    (smooth : t ∣ b ^ n) (size : (b^2)^(j+1) ≤ t)
    (hu : 1 ≤ u ∧ 2*u ≤ m)
    (hx : 1 ≤ x ∧ x ≤ u) (hy : 1 ≤ y ∧ y ≤ u)
    (ha : 0 ≤ a ∧ a ≤ 1) (ha' : 0 ≤ a' ∧ a' ≤ 1)
    (hs : 0 ≤ s ∧ s ≤ 1) (hs' : 0 ≤ s' ∧ s' ≤ 1)
    (collision : a + 3*s + (b^2)^j*(x+s*u) + (3+(b^2)^i*u) ≡
      (a' + 3*s' + (b^2)^j*(y+s'*u)) [ZMOD t]) :
    i = j ∧ s = 0 ∧ s' = 1 ∧ a = a' ∧ x = y := by
  have hpow : 1 < b^2 := by nlinarith
  have h := Int.modEq_iff_dvd.mp collision.symm
  have low : a + 3*s + 3 = a' + 3*s' := by
    by_contra hh
    refine exclude (j:=0) hb smooth
      (le_trans (pow_le_pow_right₀ hpow.le (by omega)) size)
      (c:=a+3*s+3-(a'+3*s')) (signed_digit base (by omega) (by omega)) ?_ h
    rw [show a + 3*s + (b^2)^j*(x+s*u) + (3+(b^2)^i*u) -
      (a' + 3*s' + (b^2)^j*(y+s'*u)) - (b^2)^0*(a+3*s+3-(a'+3*s')) =
      (b^2)^i*u + (b^2)^j*(x+s*u-y-s'*u) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow _ hj) _)
  have h0 : s = 0 := by omega
  have h1 : s' = 1 := by omega
  have hh : a = a' := by omega
  subst s s' a'
  have diff : t ∣ (b^2)^i*u - (b^2)^j*(u+y-x) := by
    convert h using 1
    ring
  have ij : i = j := by
    by_contra neq
    apply separate (i:=i) (j:=j) (u:=u) (v:=u+y-x) (w:=0) (e:=1)
      hb hi hj neq smooth size
    · apply signed_digit base <;> omega
    · intro _
      apply signed_digit base <;> omega
    · simp
    · convert diff using 1
      ring
  subst j
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  by_contra ne
  refine exclude hb smooth size (c:=x-y) (signed_digit base (by omega) (by omega)) ?_ diff
  rw [show (b^2)^i*u - (b^2)^i*(u+y-x) - (b^2)^i*(x-y) = 0 by ring]
  exact dvd_zero _

end BranchPhase
#print axioms BranchPhase.pair_read
