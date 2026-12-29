import BqPower
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch

variable {X : Type}

variable [Finite X] [Nonempty X] {G K H N : Sg X} {c k a n m l t s p q r : ℕ}

def Bracket (N G H : Sg X) (α e : ℝ) : Prop :=
  α * mass N G - e ≤ mass N (hull ⁅H,H⁆) ∧
  mass N (hull ⁅H,H⁆) ≤ mass N H ∧ mass N H ≤ α * mass N G + e

omit [Finite X] [Nonempty X] in
theorem Bracket.weaken {α e f : ℝ} (h : Bracket N G H α e) (le : e ≤ f) :
    Bracket N G H α f :=
  ⟨(sub_le_sub_left le _).trans h.1,h.2.1,h.2.2.trans (add_le_add_right le _)⟩

theorem large_level (T : System G K c) (R : Kernel G N) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆)
    {u : Row X l} {b : Aut X} (hb : b ∈ K) (move : act b u.val ≠ u.val)
    (h : Detected N (n+m)) (hi : H ≤ G) (cl : hull H ≤ H)
    (key : Key X (Nat.card X)) (digits : Digits (Nat.card X))
    (support : Local (route key digits) H)
    (supply : Fills (route key digits) (address digits) p q K H)
    (enough : scale (Nat.card X) p q * (a+1) ≤ n)
    (ha : a ≤ n) (hl : l ≤ n) (blocks : l*a ≤ m)
    {α : ℝ} (pa : 0 ≤ α) (qa : α ≤ 1) (plan : Tracks digits α) :
    Bracket N G H α (coeff (Nat.card X) l c t (bits (letters X)) *
      factor (Nat.card X) l ^ a * mass N G) := by
  have e := high_support key digits ha support
  have f := low_contains key digits ha enough supply
  have bound := rate_lower hd (moved_length move) (le_refl a)
  have v := derived_closed_le cl
  obtain ⟨w,z⟩ := density plan ha (leaf_card key digits ha) (high_card key digits ha) bound
  have o := cylinder_error T R hd dt hb move h (v.trans hi) hi (seed X n) f e
    (hl.trans (Nat.le_add_right _ _)) blocks pa qa w z
  exact ⟨o.1,mass_le R v hi,o.2⟩

theorem all_levels (T : System G K c) (R : Kernel G N) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆)
    {u : Row X l} {b : Aut X} (hb : b ∈ K) (move : act b u.val ≠ u.val)
    (h : Detected N k) (hi : H ≤ G) (cl : hull H ≤ H)
    (key : Key X (Nat.card X)) (digits : Digits (Nat.card X))
    (support : Local (route key digits) H)
    (supply : Fills (route key digits) (address digits) p q K H)
    (big : scale (Nat.card X) p q ≤ s) (long : l ≤ s)
    {α : ℝ} (pa : 0 ≤ α) (qa : α ≤ 1) (plan : Tracks digits α) :
    Bracket N G H α (coeff (Nat.card X) l c t (bits (letters X)) *
      factor (Nat.card X) l ^ (height s k) * mass N G) := by
  have pos := lt_of_lt_of_le (moved_length move) long
  by_cases hk : 2*s ≤ k
  · obtain ⟨n,m,rfl,e,d⟩ := height_plan pos hk
    have w : s ≤ n := le_trans (by rw [Nat.mul_succ];omega) e
    have j : height s (n+m) ≤ n := by
      have a := Nat.mul_le_mul_right (height s (n+m)+1) pos
      rw [Nat.one_mul] at a
      omega
    refine large_level T R hd dt hb move h hi cl key digits support supply
      ((Nat.mul_le_mul_right _ big).trans e) j (long.trans w) ?_ pa qa plan
    exact (Nat.mul_le_mul long (Nat.le_succ (height s (n+m)))).trans (e.trans d)
  · have ht : height s k = 0 := by rw [height,Nat.div_eq_of_lt (by omega)]
    rw [ht,pow_zero,mul_one]
    have u := mass_ge R (show G ≤ G from le_rfl)
    have z := mass_ge R ((derived_closed_le cl).trans hi)
    have w := mass_le R hi le_rfl
    have m := mass_le R (derived_closed_le cl) hi
    have a := mul_le_mul_of_nonneg_right qa u
    have v := mul_le_mul_of_nonneg_right (coeff_one hd l c t
      (bits_nonneg (letters_pos X).ne')) u
    exact ⟨by linarith only [a,v,z],m,by linarith only [w,v,mul_nonneg pa u]⟩

/-- Quantifiers in the order required for simultaneous strong dimension.
    The sharpening to r+1 uses one signal, not two shifted lists. -/
theorem uniform_dimension (T : System G K c) (d : 2 ≤ Nat.card X)
    (f : Fin r → K) (gen : Generates f) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η < 1 ∧
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∃ y : Fin (r+1) → Aut X,
      span y ≤ K ∧ ∀ N : Sg X, Kernel G N →
      Bracket N G (span y) α (C * mass N G ^ (1-η)) := by
  obtain ⟨l,u,b,hb,move⟩ := T.mover d
  obtain ⟨t,dt⟩ := T.derived_open f gen
  obtain ⟨p,q,make⟩ := compress T d f gen
  let s := scale (Nat.card X) p q + l
  have hl := moved_length move
  have hs : 0 < s := by dsimp [s];omega
  have u0 := bits_nonneg (letters_pos X).ne'
  let U := (Nat.card X:ℝ)^(t+1)*bits (letters X)
  have hu : 0 ≤ U := mul_nonneg (by positivity) u0
  obtain ⟨A,η,hA,hη,lη,rate⟩ := rate_choice d hs (factor_pos d hl)
    (factor_range d hl).2 hu
  let D := coeff (Nat.card X) l c t (bits (letters X))
  have pos : 0 < D := lt_of_lt_of_le zero_lt_one (coeff_one d l c t u0)
  refine ⟨D*A,η,mul_pos pos (lt_of_lt_of_le zero_lt_one hA),hη,lη,?_⟩
  intro α hα α1
  obtain ⟨v,hv⟩ := make_digits d hα α1
  let key : Key X (Nat.card X) := ⟨(Finite.equivFin X).symm,by omega⟩
  obtain ⟨y,hy,sup,inc⟩ := make (routes key v) (addr_inj v)
  refine ⟨y,hy,?_⟩
  intro N R
  obtain ⟨k,hk⟩ := R.detected T d
  have h := all_levels T R d dt hb move hk (hy.trans T.sub) (hull_hull _) key v sup inc
    (show scale (Nat.card X) p q ≤ s from Nat.le_add_right ..) (Nat.le_add_left ..) hα α1 hv
  apply h.weaken
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (rate k _ (mass_ge R le_rfl)
    (upper_growth T R d dt hk)) pos.le

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.Bracket.weaken
#print axioms PatternCharacters.RegularTree.Branch.large_level
#print axioms PatternCharacters.RegularTree.Branch.all_levels
#print axioms PatternCharacters.RegularTree.Branch.uniform_dimension
