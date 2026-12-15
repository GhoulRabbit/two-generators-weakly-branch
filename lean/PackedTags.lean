import PhaseSeparation

/-! Addresses of unequal lengths can be read at different, nonnested periods.
Each address is a tree word, least significant letter first. -/
namespace PackedTags
open BranchPhase

def digits (R : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::w => a + R * digits R w

def apart : List ℤ → List ℤ → Prop
  | a::x,b::y => a ≠ b ∨ apart x y
  | _,_ => False

def fits (m : ℕ) (x : List ℤ) : Prop := ∀ a ∈ x, 0 ≤ a ∧ a ≤ m

/-- A nonzero first letter difference, after removal of a common prefix. -/
theorem first_digit {x y : List ℤ} {m : ℕ} (R : ℤ)
    (hx : fits m x) (hy : fits m y) (h : apart x y) :
    ∃ (k : ℕ) (c : ℤ), k < x.length ∧ k < y.length ∧ c ≠ 0 ∧
     (-(m:ℤ) ≤ c ∧ c ≤ m) ∧ R^(k+1) ∣ digits R x - digits R y - R^k*c := by
  induction x generalizing y with
  | nil => cases y <;> simp [apart] at h
  | cons a x ih =>
    cases y with
    | nil => simp [apart] at h
    | cons b y =>
      rw [apart] at h
      by_cases ne : a ≠ b
      · have af := hx a (by simp)
        have bf := hy b (by simp)
        refine ⟨0,a-b,by simp,by simp,by omega,by omega,?_⟩
        simp only [digits, pow_one, pow_zero, one_mul]
        exact ⟨digits R x - digits R y, by ring⟩
      · obtain ⟨k,c,hxk,hyk,cn,cm,w,hw⟩ :=
          ih (fun z hz => hx z (by simp [hz])) (fun z hz => hy z (by simp [hz]))
            (h.resolve_left ne)
        refine ⟨k+1,c,by simpa,by simpa,cn,cm,w,?_⟩
        rw [digits, digits, not_ne_iff.mp ne]
        rw [show b + R * digits R x - (b + R * digits R y) - R^(k+1) * c =
               R * (digits R x - digits R y - R^k*c) by ring, hw]
        ring

/-- A shift may carry an arbitrary multiple of the addressing modulus.
The period bound is imposed only at the target. -/
theorem distinct {b t : ℤ} {m n : ℕ} {x y : List ℤ}
    (hb : 1 < b) (fact : (m.factorial:ℤ) ∣ b)
    (ht : t ∣ b^n) (size : (b^2)^(y.length+1) ≤ t)
    (hx : fits m x) (hy : fits m y) (h : apart x y) (w : ℤ) :
    ¬ t ∣ b^2 * digits (b^2) x + (b^2)^(x.length+1)*w - b^2 * digits (b^2) y := by
  obtain ⟨k,c,ux,uy,cn,cm,u,hu⟩ := first_digit (b^2) hx hy h
  apply exclude (j:=k+1) hb ht
    (le_trans (pow_le_pow_right₀ (by nlinarith) (Nat.succ_le_succ uy)) size)
    (signed_digit fact cn cm)
  rw [show b^2 * digits (b^2) x + (b^2)^(x.length+1)*w - b^2 * digits (b^2) y -
     (b^2)^(k+1)*c = b^2 * (digits (b^2) x - digits (b^2) y - (b^2)^k*c) +
       (b^2)^(x.length+1)*w by ring, hu]
  exact dvd_add ⟨u,by ring⟩ (dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.succ_le_succ ux)) _)

theorem low {b t v z : ℤ} {m n l : ℕ}
    (hb : 1 < b) (fact : (m.factorial:ℤ) ∣ b)
    (ht : t ∣ b^n) (size : (b^2)^(l+1) ≤ t)
    (bound : -(m:ℤ) ≤ v ∧ v ≤ m) (digit : b^2 ∣ z - v)
    (col : t ∣ z) : v = 0 := by
  by_contra ne
  have h : 1 < b^2 := by nlinarith
  exact exclude (j:=0) hb ht (le_trans (pow_le_pow_right₀ h.le (by omega)) size)
    (signed_digit fact ne bound) (by simpa using digit) col


/-- A packed address with a single small offset, including the spacing
term used when storing long lists. -/
theorem address {b t : ℤ} {m n : ℕ} {x y : List ℤ}
    (hb : 1 < b) (fact : (m.factorial:ℤ) ∣ b)
    (ht : t ∣ b^n) (size : (b^2)^(y.length+1) ≤ t)
    (hx : fits m x) (hy : fits m y) (code : x ≠ y → apart x y) (w : ℤ)
    (col : t ∣ b^2 * digits (b^2) x + (b^2)^(x.length+1)*w - b^2 * digits (b^2) y) :
    x = y := by
  by_contra ne
  exact distinct hb fact ht size hx hy (code ne) w col

/-- Reading the outer copy. f and g are small offsets of the inner phases.
a and a' flag the two types of inner phases and s,s' distinguish the copies. -/
theorem outer {b t u f g a a' s s' : ℤ} {m n : ℕ} {x y : List ℤ}
    (hb : 1 < b) (fact : (m.factorial:ℤ) ∣ b)
    (ht : t ∣ b^n) (size : (b^2)^(y.length+1) ≤ t)
    (hx : fits m x) (hy : fits m y) (code : x ≠ y → apart x y)
    (hu : 1 ≤ u ∧ 8*u ≤ m)
    (hf : 1 ≤ f ∧ f ≤ u) (hg : 1 ≤ g ∧ g ≤ u)
    (color : f = g → a = a')
    (hs : 0 ≤ s ∧ s ≤ 1) (hs' : 0 ≤ s' ∧ s' ≤ 1)
    (col : f + 3*u*s + b^2*(a+s)*digits (b^2) y + (3*u + b^2*digits (b^2) x)
     ≡ g + 3*u*s' + b^2*(a'+s')*digits (b^2) y [ZMOD t]) :
    x = y ∧ s = 0 ∧ s' = 1 ∧ f = g := by
  have dd := Int.modEq_iff_dvd.mp col.symm
  have lo : f + 3*u*s + 3*u - (g + 3*u*s') = 0 := by
    refine low hb fact ht size ?_ ?_ dd
    · rcases (show s=0 ∨ s=1 by omega) with h|h <;>
        rcases (show s'=0 ∨ s'=1 by omega) with hh|hh <;>
        simp only [h,hh,mul_zero,mul_one] <;> omega
    · exact ⟨(a+s)*digits (b^2) y + digits (b^2) x - (a'+s')*digits (b^2) y, by ring⟩
  obtain ⟨h,k,e⟩ : s = 0 ∧ s' = 1 ∧ f = g := by
    rcases (show s=0 ∨ s=1 by omega) with h|h <;>
      rcases (show s'=0 ∨ s'=1 by omega) with hh|hh <;>
      simp only [h,hh,mul_zero,mul_one] at lo <;> omega
  refine ⟨?_,h,k,e⟩
  specialize color e
  subst s s' a' g
  apply address hb fact ht size hx hy code 0
  convert dd using 1
  ring

/-- The low offsets are i and M(i+1), with 1 ≤ i < M. -/
def mark (M i a : ℤ) := if a = 0 then i else M*(i+1)

theorem low_pair {M i j c a a' : ℤ}
    (hi : 1 ≤ i ∧ i < M) (hj : 1 ≤ j ∧ j < M)
    (hc : 1 ≤ c ∧ c < M)
    (ha : 0 ≤ a ∧ a ≤ 1) (ha' : 0 ≤ a' ∧ a' ≤ 1)
    (h : mark M i a + (M*(c+1)-c) = mark M j a') :
    a = 0 ∧ a' = 1 ∧ i = c ∧ j = c := by
  have mp : 0 < M := by omega
  have hin : M ≤ M*i := by nlinarith
  have hcn : M ≤ M*c := by nlinarith
  have d : ∀ z : ℤ, -M < z → z < M → M ∣ z → z=0 := by
    intro z l r hv
    rcases lt_trichotomy z 0 with hz|hz|hz
    · have := Int.le_of_dvd (by omega : 0 < -z) (dvd_neg.mpr hv)
      omega
    · exact hz
    · have := Int.le_of_dvd hz hv
      omega
  rcases (show a'=0 ∨ a'=1 by omega) with h'|h'
  · by_cases hh : a = 0 <;> simp [mark,h',hh] at h <;> nlinarith
  rcases (show a=0 ∨ a=1 by omega) with h0|h0
  · simp [mark,h',h0] at h
    have hic : i-c = 0 := d (i-c) (by omega) (by omega) ⟨j-c, by linarith⟩
    have he : M*(c+1) = M*(j+1) := by linarith
    have := mul_left_cancel₀ (ne_of_gt mp) he
    omega
  · simp [mark,h',h0] at h
    have := d c (by omega) (by omega) ⟨i+c+1-j, by linarith⟩
    omega

theorem inner {b t w M i j c a a' : ℤ} {m n : ℕ} {x y : List ℤ}
    (hb : 1 < b) (fact : (m.factorial:ℤ) ∣ b)
    (ht : t ∣ b^n) (size : (b^2)^(y.length+1) ≤ t)
    (hx : fits m x) (hy : fits m y) (code : x ≠ y → apart x y)
    (hi : 1 ≤ i ∧ i < M) (hj : 1 ≤ j ∧ j < M) (hc : 1 ≤ c ∧ c < M)
    (ha : 0 ≤ a ∧ a ≤ 1) (ha' : 0 ≤ a' ∧ a' ≤ 1)
    (cap : 8*M^2 ≤ m)
    (col : mark M i a + b^2*a*digits (b^2) y + (M*(c+1)-c + b^2*digits (b^2) x +
           (b^2)^(x.length+1)*w) ≡ mark M j a' + b^2*a'*digits (b^2) y [ZMOD t]) :
    x = y ∧ a = 0 ∧ a' = 1 ∧ i = c ∧ j = c := by
  have dd := Int.modEq_iff_dvd.mp col.symm
  have hh : mark M i a + (M*(c+1)-c) - mark M j a' = 0 := by
    refine low hb fact ht size ?_ ?_ dd
    · unfold mark
      split_ifs <;> constructor <;> nlinarith
    · refine ⟨a*digits (b^2) y + digits (b^2) x + (b^2)^x.length*w -
          a'*digits (b^2) y, ?_⟩
      ring
  have eq := low_pair hi hj hc ha ha' (sub_eq_zero.mp hh)
  refine ⟨?_,eq⟩
  apply address hb fact ht size hx hy code w
  obtain ⟨r,s,u,v⟩ := eq
  subst a a' i j
  simp only [mark,if_true,one_ne_zero,if_false] at dd
  convert dd using 1
  ring

end PackedTags
#print axioms PackedTags.first_digit
#print axioms PackedTags.distinct
#print axioms PackedTags.low

#print axioms PackedTags.address
#print axioms PackedTags.outer
#print axioms PackedTags.low_pair
#print axioms PackedTags.inner
