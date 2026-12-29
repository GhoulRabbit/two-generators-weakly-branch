import BqPeriod
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters

private theorem perm_inv_act {Y : Type*} (a : Equiv.Perm Y) (x : Y) :
    a⁻¹ (a x) = x := a.symm_apply_apply x

namespace RegularTree
namespace Branch

variable {X : Type}

variable {G K : Sg X} {c n m : ℕ}

def sameK (K : Sg X) (n : ℕ) : Setoid (Row X n) where
  r v w := ∃ g ∈ K, act g v.val = w.val
  iseqv := by
    refine ⟨fun _ => ⟨1,K.one_mem,rfl⟩,?_,?_⟩
    · rintro _ _ ⟨g,hg,h⟩
      exact ⟨g⁻¹,K.inv_mem hg,Equiv.Perm.inv_eq_iff_eq.mpr h.symm⟩
    · rintro _ _ _ ⟨g,hg,e⟩ ⟨a,ha,r⟩
      exact ⟨a*g,K.mul_mem ha hg,by rw [act_mul,e,r]⟩

abbrev Orbits (K : Sg X) (n : ℕ) := Quotient (sameK K n)

def orbit (K : Sg X) (v : Row X n) : Orbits K n := Quotient.mk _ v

theorem same_orbit {v w : Row X n} :
    orbit K v = orbit K w ↔ ∃ g ∈ K, act g v.val = w.val :=
  Quotient.eq

def parent (n : ℕ) (w : Row X (n+m)) : Row X n := (split w).choose

theorem parent_eq (w : Row X (n+m)) : ∃ u, w = join (parent n w) u :=
  (split w).choose_spec

theorem parent_join (v : Row X n) (w : Row X m) : parent n (join v w) = v := by
  obtain ⟨u,h⟩ := parent_eq (join v w)
  exact (join_inj h).1.symm

def down (K : Sg X) (n m : ℕ) : Orbits K (n+m) → Orbits K n :=
  Quotient.lift (fun v => orbit K (parent n v)) (by
    rintro v w ⟨g,hg,h⟩
    obtain ⟨u,hu⟩ := parent_eq v
    obtain ⟨z,hz⟩ := parent_eq w
    have e : act g ((parent n v).val ++ u.val) = (parent n w).val ++ z.val :=
      (congrArg (fun x : Row X (n+m) => act g x.val) hu.symm).trans
        (h.trans (congrArg Subtype.val hz))
    rw [below_act] at e
    exact same_orbit.mpr ⟨g,hg,List.append_inj_left e
      (by rw [length_preserved,(parent n v).property,(parent n w).property])⟩)

theorem down_join (v : Row X n) (u : Row X m) :
    down K n m (orbit K (join v u)) = orbit K v := congrArg _ (parent_join v u)

theorem down_onto [Nonempty X] (K : Sg X) (n m : ℕ) : Function.Surjective (down K n m) := by
  intro z
  obtain ⟨v,rfl⟩ := Quotient.exists_rep z
  exact ⟨orbit K (join v (seed X m)),down_join _ _⟩

def FreeBelow (K : Sg X) (n : ℕ) : Prop :=
  ∀ v : Row X n, ∀ x y : List X, x.length = y.length →
    ∃ g ∈ K, act g (v.val ++ x) = v.val ++ y

variable [Finite X] [Nonempty X]

theorem orbit_bound (T : System G K c) (n : ℕ) :
    Nat.card (Orbits K n) ≤ (level X c).index := by
  choose a ha ea using T.transitive (seed X n)
  let f := fun z : Orbits K n => (QuotientGroup.mk ((a z.out)⁻¹) : Aut X ⧸ level X c)
  have hf : Function.Injective f := by
    intro x y h
    have e : a x.out * (a y.out)⁻¹ ∈ level X c := by
      have u := (QuotientGroup.eq (s := level X c)
        (a := (a x.out)⁻¹) (b := (a y.out)⁻¹)).mp h
      rwa [inv_inv] at u
    have w : orbit K y.out = orbit K x.out := by
      refine same_orbit.mpr ⟨_,T.deep ⟨G.mul_mem (ha _) (G.inv_mem (ha _)),e⟩,?_⟩
      rw [act_mul,← ea y.out,act_inv,perm_inv_act,ea]
    exact (x.out_eq.symm.trans w.symm).trans y.out_eq
  exact Nat.card_le_card_of_injective f hf

theorem stable_depth (T : System G K c) : ∃ n, FreeBelow K n := by
  let r := fun i => Nat.card (Orbits K i)
  have b : BddAbove (Set.range r) := by
    refine ⟨(level X c).index,?_⟩
    rintro _ ⟨i,rfl⟩
    exact orbit_bound T i
  obtain ⟨k,hk⟩ := Nat.sSup_mem (Set.range_nonempty r) b
  have inject (m : ℕ) : Function.Injective (down K k m) := by
    let := Fintype.ofFinite (Orbits K k)
    let := Fintype.ofFinite (Orbits K (k+m))
    apply ((Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨down_onto K k m,?_⟩).1
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
    exact Nat.le_antisymm ((le_csSup b (Set.mem_range_self (k+m))).trans hk.ge)
      (Nat.card_le_card_of_surjective _ (down_onto K k m))
  refine ⟨k,?_⟩
  intro v x y e
  have eq : orbit K (join v (⟨x,e⟩ : Row X y.length)) = orbit K (join v ⟨y,rfl⟩) := by
    apply inject
    rw [down_join,down_join]
  exact same_orbit.mp eq

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.same_orbit
#print axioms PatternCharacters.RegularTree.Branch.parent_eq
#print axioms PatternCharacters.RegularTree.Branch.parent_join
#print axioms PatternCharacters.RegularTree.Branch.down_join
#print axioms PatternCharacters.RegularTree.Branch.down_onto
#print axioms PatternCharacters.RegularTree.Branch.orbit_bound
#print axioms PatternCharacters.RegularTree.Branch.stable_depth
