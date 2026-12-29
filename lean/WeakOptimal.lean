import WeakDimension

/- Cyclic -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} [Finite X] {G : Sg X} {g : Aut X} {m : ℕ}

omit [Finite X] in
theorem only_one (f : Fin 1 → Aut X) : span f ≤ hull (Subgroup.zpowers (f 0)) := by
  apply hull_mono
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,rfl⟩
  rw [Subsingleton.elim i 0]
  exact Subgroup.mem_zpowers _

theorem cyclic_image (g : Aut X) (m : ℕ) :
    ∀ x ∈ hull (Subgroup.zpowers g), ∃ k : Fin ((Nat.card X).factorial^m),
      Agreement m (g^k.val) x := by
  let a := window X m g
  let D := (Nat.card X).factorial^m
  have pos : 0 < D := pow_pos (Nat.factorial_pos _) _
  have p : a^D = 1 := by
    rw [show a = window X m g by rfl,← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (freeze g (dvd_refl _))
  have dv := orderOf_dvd_of_pow_eq_one p
  have o : 0 < (orderOf a : ℤ) := by
    exact_mod_cast Nat.pos_of_dvd_of_pos dv pos
  intro x hx
  obtain ⟨y,hy,e⟩ := hx m
  obtain ⟨z,rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  have d := Int.emod_nonneg z o.ne'
  have t := (Int.toNat_lt d).mpr (Int.emod_lt_of_pos z o)
  refine ⟨⟨_,t.trans_le (Nat.le_of_dvd pos dv)⟩,Agreement.trans ?_ e⟩
  unfold Agreement
  apply QuotientGroup.eq.mp
  change window X m (g^(z%(orderOf a:ℤ)).toNat) = window X m (g^z)
  rw [map_pow,map_zpow,← zpow_natCast,Int.toNat_of_nonneg d]
  exact zpow_mod_orderOf a z

theorem single_size (f : Fin 1 → Aut X) (h : span f ≤ G) (m : ℕ) :
    (levels G m).relIndex (span f) ≤ (Nat.card X).factorial^m := by
  let a := f 0
  have p : a ∈ span f := into_hull _ (Subgroup.subset_closure ⟨0,rfl⟩)
  let e : Fin ((Nat.card X).factorial^m) → View (levels G m) (span f) :=
    fun i => Branch.view _ ⟨a^i.val,(span f).pow_mem p _⟩
  have s : Function.Surjective e := by
    intro x
    obtain ⟨k,hk⟩ := cyclic_image a m x.out.val (only_one f x.out.property)
    refine ⟨k,Eq.trans ?_ x.out_eq⟩
    apply view_eq.mpr
    exact ⟨G.mul_mem (G.inv_mem (G.pow_mem (h p) k.val)) (h x.out.property),hk⟩
  simpa only [view_card,fin_count] using Nat.card_le_card_of_surjective e s

theorem one_cost (d : ℕ) (hd : 2 ≤ d) (n : ℕ) :
    (n:ℝ) ≤ 2*((d:ℝ)^n)^((1:ℝ)-1/2) := by
  have p : ∀ i : ℕ, (i:ℝ)^2 ≤ 4*(2:ℝ)^i := by
    intro i
    induction i with
    | zero => norm_num
    | succ i ih =>
      rw [Nat.cast_succ,pow_succ (2:ℝ) i]
      by_cases h : 3 ≤ i
      · have y : 3 ≤ (i:ℝ) := by exact_mod_cast h
        nlinarith [mul_self_nonneg ((i:ℝ)-3)]
      · have v : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases v with rfl|rfl|rfl <;> norm_num
  have q := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (real_base hd) n
  apply le_of_pow_le_pow_left₀ (show (2:ℕ) ≠ 0 by decide) (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity)]
  norm_num
  linarith [p n]

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Minimum -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} [Finite X] {G K : Sg X}

/-- One topological generator always gives zero. -/
theorem optimal (B : Branching G K) (hd : 2 ≤ Nat.card X)
    (f : Fin 1 → Aut X) (h : span f ≤ G) : Strong (levels G) G (span f) 0 := by
  let L := bits (Nat.card X).factorial
  have l : 0 ≤ L := bits_nonneg (Nat.factorial_pos _).ne'
  let C := 1+2*L
  have c : 0 < C := by unfold C;linarith
  apply (level_limits B hd c (by norm_num : (1:ℝ)/2 < 1)
    (by norm_num) le_rfl zero_le_one h (hull_hull _) _).1
  intro m
  have y := level_ok G m
  have d := derived_closed_le (hull_hull (Subgroup.closure (Set.range f)))
  have dg : hull ⁅span f,span f⁆ ≤ G := d.trans h
  have a := bits_mono (y.fin h) (single_size f h m)
  rw [bits_pow] at a
  unfold Bracket
  rw [zero_mul,zero_add,zero_sub]
  refine ⟨(neg_nonpos.mpr (by positivity)).trans (mass_ge y dg),mass_le y d h,?_⟩
  apply le_trans a
  have u := mul_le_mul_of_nonneg_right (one_cost _ hd m) l
  exact u.trans (by
    unfold C
    have e : 0 ≤ ((Nat.card X:ℝ)^m)^((1:ℝ)-1/2) := by positivity
    linarith only [e])

end Weak
end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.Weak.only_one
#print axioms PatternCharacters.RegularTree.Branch.Weak.cyclic_image
#print axioms PatternCharacters.RegularTree.Branch.Weak.single_size
#print axioms PatternCharacters.RegularTree.Branch.Weak.one_cost
#print axioms PatternCharacters.RegularTree.Branch.Weak.optimal
