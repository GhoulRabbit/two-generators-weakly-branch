import BqRelative
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters
namespace RegularTree
namespace Branch

variable {X : Type}

/-- A power saving follows from one geometric contraction per block,
    with no restriction on which quotient sizes occur. -/
theorem convert_rate {A B θ : ℝ} (ha : 1 ≤ A) (hb : 1 ≤ B)
    (ht : 0 < θ) (lt : θ < 1) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ a : ℕ, ∀ y : ℝ,
      0 ≤ y → y ≤ A * B^a → θ^a * y ≤ A * y^(1-η) := by
  have bp : 0 < B := by linarith
  have ap : 0 < A := by linarith
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr bp) lt
  let u := j+2
  have hp : 0 < u := by dsimp only [u];omega
  have hu : θ^u * B ≤ 1 := (le_div_iff₀ bp).mp
    ((pow_le_pow_of_le_one ht.le lt.le (by dsimp [u];omega)).trans hj.le)
  have up : 1 < (u:ℝ) := by exact_mod_cast (by dsimp [u];omega : 1 < u)
  let η : ℝ := 1/(u:ℝ)
  have eta : η*(u:ℝ) = 1 := div_mul_cancel₀ _ (by linarith)
  refine ⟨η,one_div_pos.mpr (by linarith),(div_lt_iff₀ (show 0 < (u:ℝ) by linarith)).mpr (by linarith),?_⟩
  intro a y y0 y1
  have small : θ^a * y^η ≤ A := by
    apply le_of_pow_le_pow_left₀ hp.ne' ap.le
    rw [mul_pow,← Real.rpow_mul_natCast y0,eta,Real.rpow_one,← pow_mul,
      mul_comm a u,pow_mul]
    apply le_trans (mul_le_mul_of_nonneg_left y1 (by positivity))
    rw [mul_left_comm,← mul_pow]
    refine le_trans (mul_le_of_le_one_right ap.le (pow_le_one₀ (by positivity) hu)) ?_
    simpa using (pow_le_pow_right₀ ha (show 1 ≤ u from hp))
  rcases eq_or_lt_of_le y0 with e|e
  · rw [← e,mul_zero]
    exact mul_nonneg ap.le (Real.rpow_nonneg le_rfl _)
  have b := mul_le_mul_of_nonneg_right small (Real.rpow_nonneg y0 (1-η))
  rwa [mul_assoc,← Real.rpow_add e,show η+(1-η) = 1 by ring,Real.rpow_one] at b

variable {d s k a n m : ℕ}

def height (s k : ℕ) := k/(2*s) - 1

theorem height_upper (hs : 0 < s) (k : ℕ) : k ≤ 4*s + (2*s)*height s k := by
  have e := Nat.lt_mul_div_succ k (show 0 < 2*s from by omega)
  have z := Nat.mul_le_mul_left (2*s)
    (show k/(2*s)+1 ≤ height s k+2 by unfold height;omega)
  rw [Nat.mul_add (2*s) (height s k) 2] at z
  omega

theorem height_plan (hs : 0 < s) (hk : 2*s ≤ k) :
    ∃ n m : ℕ, k = n+m ∧ s*(height s k+1) ≤ n ∧ n ≤ m := by
  have p : 1 ≤ k/(2*s) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hk)
  let n := s * (k/(2*s))
  have v : 2*n ≤ k := by
    rw [show 2*n = k/(2*s)*(2*s) by dsimp [n];ring]
    exact Nat.div_mul_le_self k (2*s)
  exact ⟨n,k-n,by omega,by rw [height,Nat.sub_add_cancel p],by omega⟩

theorem rate_choice (hd : 2 ≤ d) (hs : 0 < s) {θ U : ℝ}
    (ht : 0 < θ) (lt : θ < 1) (hU : 0 ≤ U) :
    ∃ A η : ℝ, 1 ≤ A ∧ 0 < η ∧ η < 1 ∧ ∀ k : ℕ, ∀ y : ℝ,
      0 ≤ y → y ≤ U*(d:ℝ)^k →
      θ^(height s k) * y ≤ A * y^(1-η) := by
  let A := 1 + U*(d:ℝ)^(4*s)
  have h : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hb := one_le_pow₀ (base_unit hd) (n := 2*s)
  obtain ⟨η,p,q,v⟩ := convert_rate h hb ht lt
  refine ⟨A,η,h,p,q,?_⟩
  intro k y hy e
  apply v _ _ hy
  refine e.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (base_unit hd) (height_upper hs k)) hU).trans ?_)
  rw [pow_add,pow_mul (d:ℝ) (2*s) (height s k),← mul_assoc]
  apply mul_le_mul_of_nonneg_right
  · exact le_add_of_nonneg_left zero_le_one
  · positivity

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.convert_rate
#print axioms PatternCharacters.RegularTree.Branch.height_upper
#print axioms PatternCharacters.RegularTree.Branch.height_plan
#print axioms PatternCharacters.RegularTree.Branch.rate_choice
