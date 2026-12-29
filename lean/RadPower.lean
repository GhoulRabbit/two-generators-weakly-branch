import RadStabilization
noncomputable section
open scoped BigOperators
namespace PatternCharacters

namespace Tower

variable {G X : Type} [Group G] (T : Tower G X)


open scoped QuotientGroup

/-- The congruence closure of the abstract derived subgroup inside H. -/
def NearDerived (H : Subgroup G) (g : H) : Prop :=
  ∀ n, ∃ d ∈ commutator H, (↑(d⁻¹ * g) : G) ∈ T.L n

/-- The full group-theoretic conclusion, simultaneously in every
    intermediate subgroup, with no character separation assumption. -/
theorem uniform_powers [Finite X] :
    ∃ E : ℕ, 0 < E ∧ ∀ H : Subgroup G, T.L 0 ≤ H →
      ∀ g : H, T.NearDerived H (g ^ E) := by
  classical
  let := Fintype.ofFinite X
  obtain ⟨E,hE,b⟩ := T.character_bound
  refine ⟨E,hE,?_⟩
  intro H hH g n
  let J : T.Rooms := ⟨H,hH⟩
  let p : H →* Group.Abelianization H := Group.Abelianization.of
  let M := (T.L n).subgroupOf H
  let R := M.map p
  let q := (QuotientGroup.mk' R).comp p
  have q0 (x : H) (hx : (x:G) ∈ T.L n) : q x = 1 := by
    exact (QuotientGroup.eq_one_iff (N := R) (p x)).mpr ⟨x,hx,rfl⟩
  have hzero : (Additive.ofMul (q (g^E))) = 0 := by
    apply CharacterModule.eq_zero_of_character_apply
    intro c
    let χ := fun x : G => if hx : x ∈ H then
      c (Additive.ofMul (q ⟨x,hx⟩)) else 0
    have he (a : H) : χ a = c (Additive.ofMul (q a)) := by
      simp only [χ,dite_eq_left a.property]
    have hc : T.AtLevel J n χ := by
      constructor
      · intro a ha d hd
        change a ∈ H at ha
        change d ∈ H at hd
        have e (v w : H) : χ (v*w : H) = χ v + χ w := by
          rw [he,he,he,map_mul]
          exact map_add c _ _
        exact e ⟨a,ha⟩ ⟨d,hd⟩
      · intro x hx
        have h := hH (T.below (Nat.zero_le n) hx)
        have ht := he ⟨x,h⟩
        rw [q0 ⟨x,h⟩ hx] at ht
        exact ht.trans (map_zero c)
    rw [← he, Subgroup.coe_pow, hc.1.pow g.property E]
    exact b n J χ hc g g.property
  have eq : q (g^E) = 1 := congrArg Additive.toMul hzero
  obtain ⟨v,hv,ev⟩ := (QuotientGroup.eq_one_iff (N := R) (p (g^E))).mp eq
  refine ⟨g^E*v⁻¹,?_,?_⟩
  · rw [← Group.Abelianization.ker_of,MonoidHom.mem_ker]
    change p (g ^ E * v⁻¹) = 1
    rw [map_mul,map_inv,ev,mul_inv_cancel]
  · rw [show (g^E*v⁻¹)⁻¹*g^E = v by group]
    exact hv

end Tower

end PatternCharacters
end

#print axioms PatternCharacters.Tower.uniform_powers
