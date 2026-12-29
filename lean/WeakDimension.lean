import WeakUniform

/- Growth -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} [Finite X] {K G H N : Sg X} {l k n t : ℕ}
theorem image_lower (T : Branching G K) (R : Kernel G N)
    {u : Row X l} {b : Aut X} (hb : b ∈ K) (moved : act b u.val ≠ u.val)
    (cut : N ≤ level X (n+l)) : 2^(Nat.card X ^ n) ≤ N.relIndex G := by
  let f := fun (x : Row X n → Bool) (v : Row X n) => if x v then b else (1 : Aut X)
  have ok (x : Row X n → Bool) : layer (f x) ∈ G := by
    apply T.leq
    apply layer_in
    intro i
    apply T.copy
    dsimp only [f]
    split
    · exact hb
    · exact K.one_mem
  let z := fun x : Row X n → Bool => Branch.view N (H := G) ⟨_,ok x⟩
  have inj : Function.Injective z := by
    intro x y e
    have h : (layer (f x))⁻¹ * layer (f y) ∈ level X (n+l) := cut (view_eq.mp e)
    funext v
    have g := eq_level h (v.val ++ u.val) (by rw [List.length_append,v.property,u.property])
    rw [layer_on,layer_on] at g
    have r := List.append_cancel_left g
    dsimp only [f] at r
    cases e₁ : x v <;> cases e₂ : y v <;> simp [e₁,e₂,moved,Ne.symm moved] at r ⊢
  have := R.views (show G ≤ G from le_rfl)
  have ch := Nat.card_le_card_of_injective z inj
  rw [Nat.card_fun,row_card] at ch
  simpa only [Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool,view_card] using ch

theorem growth
    (T : Branching G K) (R : Kernel G N) (hd : 2 ≤ Nat.card X)
    {u : Row X l} {b : Aut X} (hb : b ∈ K) (hm : act b u.val ≠ u.val)
    (hk : l ≤ k) (h : N ≤ level X k) :
    slope (Nat.card X) l * (Nat.card X:ℝ)^k ≤ mass N G := by
  have cut : N ≤ level X ((k-l)+l) := by rw [Nat.sub_add_cancel hk];exact h
  have q := bits_mono (by positivity) (image_lower T R hb hm cut)
  rw [bits_pow,Nat.cast_pow] at q
  apply le_trans _ q
  have p : 0 < (Nat.card X:ℝ) := by linarith [real_base hd]
  have e : (Nat.card X:ℝ)^k = (Nat.card X:ℝ)^l * (Nat.card X:ℝ)^(k-l) := by
    rw [← pow_add,Nat.add_sub_of_le hk]
  rw [slope,e,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ p.ne'),mul_comm]


def levels (G : Sg X) (m : ℕ) := G ⊓ level X m

omit [Finite X] in
theorem level_ok (G : Sg X) (m : ℕ) : Kernel G (levels G m) := by
  refine ⟨inf_le_left,?_,m,le_rfl⟩
  intro x hx a ha
  exact ⟨stable_self _ hx ha.1,Subgroup.Normal.conj_mem (H := level X m) a ha.2 x⟩

open Filter Topology

theorem level_growth (hd : 2 ≤ Nat.card X) (B : Branching G K) :
    Tendsto (fun n => mass (levels G n) G) atTop atTop := by
  obtain ⟨l,u,b,hb,e⟩ := B.moves
  have z : Tendsto (fun i : ℕ => (Nat.card X:ℝ)^i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by linarith [real_base hd])
  have t := z.const_mul_atTop (slope_pos hd l)
  refine tendsto_atTop_mono' _ ?_ t
  exact (eventually_ge_atTop l).mono fun i hi =>
    growth B (level_ok G i) hd hb e hi inf_le_right

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Comparison -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} [Finite X] {K G H N : Sg X} {l k t : ℕ} {C η α : ℝ}

omit [Finite X] in
theorem nonzero_mass (e : mass N G ≠ 0) : bits 2 ≤ mass N G := by
  have h : 2 ≤ N.relIndex G := by
    by_contra! p
    have y : N.relIndex G = 0 ∨ N.relIndex G = 1 := by omega
    apply e
    rcases y with q|q <;> simp [mass,bits,q]
  exact bits_mono (by decide) h

theorem capacity_lower (T : Branching G K) (R : Kernel G N) (hd : 2 ≤ Nat.card X)
    {u : Row X l} {b : Aut X} (hb : b ∈ K) (hm : act b u.val ≠ u.val)
    (h : N ≤ level X k) (e : mass N G ≠ 0) :
    slope (Nat.card X) l * (Nat.card X:ℝ)^k ≤ mass N G := by
  rcases le_total l k with a|a
  · exact growth T R hd hb hm a h
  have p : 0 < (Nat.card X:ℝ) := by linarith [real_base hd]
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (base_unit hd) a) (slope_pos hd l).le)
  rw [slope,div_mul_cancel₀ _ (pow_pos p _).ne']
  exact nonzero_mass e

def widened (d l t : ℕ) (C η : ℝ) := C * ((d:ℝ)^t / slope d l)^(1-η)

theorem widened_pos {d : ℕ} (hd : 2 ≤ d) (l t : ℕ) (p : 0 < C) (η : ℝ) :
    0 < widened d l t C η := by
  have dp : 0 < (d:ℝ) := by linarith [real_base hd]
  exact mul_pos p (Real.rpow_pos_of_pos (div_pos (pow_pos dp t) (slope_pos hd l)) _)

theorem relative (T : Branching G K) (R : Kernel G N) (hd : 2 ≤ Nat.card X)
    {u : Row X l} {b : Aut X} (hb : b ∈ K) (hm : act b u.val ≠ u.val)
    (c : 0 < C) (e : η < 1) (ha : 0 ≤ α) (h1 : α ≤ 1)
    (hi : H ≤ G) (cl : hull H ≤ H) (h : N ≤ level X k)
    (z : Bracket N G H α (C*((Nat.card X:ℝ)^(k+t))^(1-η))) :
    Bracket N G H α (widened (Nat.card X) l t C η * mass N G ^ (1-η)) := by
  by_cases q : mass N G = 0
  · apply (trivial_bracket R hi cl ha h1).weaken
    rw [q,Real.zero_rpow (sub_pos.mpr e).ne',mul_zero]
  have s := slope_pos hd l
  have y := capacity_lower T R hd hb hm h q
  have w : (Nat.card X:ℝ)^(k+t) ≤ ((Nat.card X:ℝ)^t/slope (Nat.card X) l) * mass N G := by
    rw [pow_add,mul_comm,div_mul_eq_mul_div,le_div_iff₀ s,mul_assoc,mul_comm _ (slope _ _)]
    exact mul_le_mul_of_nonneg_left y (by positivity)
  apply z.weaken
  have a := Real.rpow_le_rpow (by positivity) w (sub_pos.mpr e).le
  rw [Real.mul_rpow (by positivity) (mass_ge R le_rfl)] at a
  rw [widened,mul_assoc]
  exact mul_le_mul_of_nonneg_left a c.le

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Dimensions -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} [Finite X] {K G H : Sg X} {r c : ℕ}

theorem level_limits (B : Branching G K) (hd : 2 ≤ Nat.card X)
    {C η α : ℝ} (c : 0 < C) (e : η < 1) (p : 0 < η) (ha : 0 ≤ α) (h1 : α ≤ 1)
    (hi : H ≤ G) (cl : hull H ≤ H)
    (z : ∀ m, Bracket (levels G m) G H α (C*((Nat.card X:ℝ)^m)^(1-η))) :
    Strong (levels G) G H α ∧ Strong (levels G) G (hull ⁅H,H⁆) α := by
  obtain ⟨l,u,b,hb,hm⟩ := B.moves
  have a (m : ℕ) := relative (t:=0) B (level_ok G m) hd hb hm c e ha h1 hi cl
    (k:=m) inf_le_right (z m)
  have h := level_growth hd B
  let D := widened (Nat.card X) l 0 C η
  exact ⟨log_ratio_limit (C:=D) p h (fun i =>
    ⟨(a i).1.trans (a i).2.1,(a i).2.2⟩),
    log_ratio_limit (C:=D) p h (fun i =>
    ⟨(a i).1,(a i).2.1.trans (a i).2.2⟩)⟩

/-- Theorem 1.1, including the limiting assertion for the same pair. -/
theorem two_generators (B : Branching G K) (hd : 2 ≤ Nat.card X) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η < 1 ∧
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∃ f : Fin 2 → Aut X, span f ≤ G ∧
      (∀ (M : ℕ) (N : Sg X), Kernel G N → G ⊓ level X M ≤ N →
        Bracket N G (span f) α (C*((Nat.card X:ℝ)^M)^(1-η))) ∧
      Strong (levels G) G (span f) α ∧ Strong (levels G) G (hull ⁅span f,span f⁆) α := by
  obtain ⟨C,η,hC,hη,small,w⟩ := all_images B hd
  refine ⟨C,η,hC,hη,small,?_⟩
  intro α ha h1
  obtain ⟨f,hf,y⟩ := w α ha h1
  exact ⟨f,hf,y,level_limits B hd hC small hη ha h1 hf (hull_hull _)
    (fun m => y m _ (level_ok G m) le_rfl)⟩

/-- The regular case, assuming the open branching subgroup has
a finite tuple of topological generators. -/
theorem regular (T : System G K c) (hd : 2 ≤ Nat.card X)
    (v : Fin r → K) (gen : Generates v) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η < 1 ∧
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∃ f : Fin 2 → Aut X, span f ≤ G ∧
      (∀ N : Sg X, Kernel G N → Bracket N G (span f) α (C*mass N G^(1-η))) ∧
      ∀ N : ℕ → Sg X, Filtration G N →
        Strong N G (span f) α ∧ Strong N G (hull ⁅span f,span f⁆) α := by
  have : Nonempty X := (Nat.card_pos_iff.mp (show 0 < Nat.card X by omega)).1
  obtain ⟨l,u,b,hb,hm⟩ := T.mover hd
  have nz : K ≠ ⊥ := by
    intro e
    rw [e,Subgroup.mem_bot] at hb
    exact hm (by rw [hb,act_one])
  have B : Branching G K :=
    ⟨T.complete,T.transitive,T.sub,nz,fun x _ h => T.localize x h⟩
  obtain ⟨t,dt⟩ := T.derived_open v gen
  obtain ⟨C,η,hC,hη,small,w⟩ := all_images B hd
  let D := widened (Nat.card X) l (1+t) C η
  refine ⟨D,η,widened_pos hd _ _ hC _,hη,small,?_⟩
  intro α ha h1
  obtain ⟨f,hf,y⟩ := w α ha h1
  have full (N : Sg X) (R : Kernel G N) :
      Bracket N G (span f) α (D*mass N G^(1-η)) := by
    obtain ⟨k,h⟩ := R.detected T hd
    have cut := sandwich T R h dt
    rw [add_assoc] at cut
    exact relative B R hd hb hm hC small ha h1 hf (hull_hull _) h.fixes (y _ N R cut)
  exact ⟨f,hf,full,fun N h => from_quotients hη full N h.normal (index_growth T hd h)⟩

end Weak
end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.Weak.image_lower
#print axioms PatternCharacters.RegularTree.Branch.Weak.growth
#print axioms PatternCharacters.RegularTree.Branch.Weak.level_ok
#print axioms PatternCharacters.RegularTree.Branch.Weak.level_growth
#print axioms PatternCharacters.RegularTree.Branch.Weak.nonzero_mass
#print axioms PatternCharacters.RegularTree.Branch.Weak.capacity_lower
#print axioms PatternCharacters.RegularTree.Branch.Weak.widened_pos
#print axioms PatternCharacters.RegularTree.Branch.Weak.relative
#print axioms PatternCharacters.RegularTree.Branch.Weak.level_limits
#print axioms PatternCharacters.RegularTree.Branch.Weak.two_generators
#print axioms PatternCharacters.RegularTree.Branch.Weak.regular
