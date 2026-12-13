import RadOrbit
noncomputable section
open scoped BigOperators
namespace PatternCharacters

namespace Tower

variable {G X : Type} [Group G] (T : Tower G X)


/-- A character factoring through the indicated finite level. -/
def AtLevel (H : T.Rooms) (n : ℕ) (χ : G → Torus) :=
  AddOn H.val χ ∧ Kills (T.L n) χ

theorem lower_outer (H : T.Rooms) {m n : ℕ} (h : m ≤ n)
    {χ : G → Torus} (hc : T.AtLevel H m χ) : T.AtLevel H n χ :=
  ⟨hc.1,hc.2.mono (T.below h)⟩

abbrev Inputs (H : T.Rooms) := {p : ℕ × (G → Torus) // T.AtLevel H p.1 p.2}

theorem stabilize [Finite X] (H : T.Rooms) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ χ, T.AtLevel H (n+1) χ →
      ∃ ψ : G → Torus, T.AtLevel H n ψ ∧
        ∀ x, ∃ ξ : G → Torus, T.AtLevel (T.child H x) n ξ ∧
          ∀ k ∈ T.L 0, ξ k = (χ-ψ) (T.put x k) := by
  classical
  haveI := T.normal 0
  haveI := T.finite 0
  choose P fin code ext using
    fun x => finite_extension_codes (T.L 0) (T.child H x).val (T.child H x).property
  letI (x : X) : Finite (P x) := fin x
  let tuple : T.Inputs H → (∀ x, P x) := fun i x =>
    code x ⟨fun k => i.val.2 (T.put x k),T.child_invar H x i.property.1⟩
  obtain ⟨N,bound⟩ := finite_choices tuple (fun i => i.val.1)
  refine ⟨N,?_⟩
  intro n hn χ hc
  let i : T.Inputs H := ⟨(n+1,χ),hc⟩
  obtain ⟨j,he,hj⟩ := bound i
  have hψ := T.lower_outer H (le_trans hj hn) j.property
  refine ⟨j.val.2,hψ,?_⟩
  intro x
  obtain ⟨ξ,hξ,hk⟩ := ext x _ _ (congrFun he.symm x)
  refine ⟨ξ,⟨hξ,?_⟩,hk⟩
  intro k h
  have h0 := T.below (Nat.zero_le n) h
  have e : ξ k = χ (T.put x k) - j.val.2 (T.put x k) := hk k h0
  rw [e,hc.2 _ (T.put_mem x h),hψ.2 _ (T.step n (T.put_mem x h)),sub_self]

/-- Once the obstruction tuples have appeared, each deeper character
    is a shallower character plus the orbit transfers from its children. -/
theorem generation [Fintype X] :
    ∃ N : ℕ, ∀ n ≥ N, ∀ H : T.Rooms, ∀ χ, T.AtLevel H (n+1) χ →
      ∃ (ψ : G → Torus) (ξ : X → G → Torus),
        T.AtLevel H n ψ ∧ (∀ x, T.AtLevel (T.child H x) n (ξ x)) ∧
        χ = ψ + T.transfer H ξ := by
  classical
  choose depth h using T.stabilize
  obtain ⟨N,b⟩ := finite_bound depth
  refine ⟨N+1,?_⟩
  intro n hn H χ hc
  obtain ⟨ψ,hψ,hx⟩ := h H n (le_trans (b H) (by omega)) χ hc
  choose ξ hv ha using hx
  have ht := T.transfer_add H (fun x => (hv x).1)
  have hd := T.assembled H ((hc.1.sub hψ.1).sub ht) (by
    intro x k hk
    rw [Pi.sub_apply,T.transfer_put H (fun y => (hv y).1) (hc.1.sub hψ.1) ha x k hk,sub_self])
  refine ⟨χ - T.transfer H ξ,ξ,⟨hc.1.sub ht,?_⟩,hv,(sub_add_cancel _ _).symm⟩
  intro g hg
  have e := hd g (T.below (show 1 ≤ n by omega) hg)
  rw [Pi.sub_apply,Pi.sub_apply,hψ.2 _ hg,sub_zero] at e
  exact e

theorem character_bound [Fintype X] :
    ∃ E : ℕ, 0 < E ∧ ∀ n (H : T.Rooms) χ, T.AtLevel H n χ →
      ∀ g ∈ H.val, E • χ g = 0 := by
  obtain ⟨N,generate⟩ := T.generation
  haveI := T.normal N
  haveI := T.finite N
  let E := (T.L N).index
  refine ⟨E,Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := T.L N)),?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H χ hc g hg
    by_cases h : n ≤ N
    · rw [← hc.1.pow hg E]
      exact hc.2 _ (T.below h ((T.L N).pow_index_mem g))
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨ψ,ξ,hψ,hξ,rfl⟩ := generate n (by omega) H χ hc
      rw [Pi.add_apply,smul_add,ih n (by omega) H ψ hψ g hg,zero_add,transfer,Finset.smul_sum]
      exact Finset.sum_eq_zero (fun x _ => ih n (by omega) _ _ (hξ (T.base H x))
        _ (T.arrow_mem H hg x))

end Tower

end PatternCharacters
end

#print axioms PatternCharacters.Tower.lower_outer
#print axioms PatternCharacters.Tower.stabilize
#print axioms PatternCharacters.Tower.generation
#print axioms PatternCharacters.Tower.character_bound
