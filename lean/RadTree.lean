import RadPower
noncomputable section
open scoped BigOperators
namespace PatternCharacters

namespace RegularTree

variable {X : Type}


private theorem tree_apply_inv {Y : Type*} (a : Equiv.Perm Y) (x : Y) :
    a (a⁻¹ x) = x := a.apply_symm_apply x

private theorem tree_inv_apply {Y : Type*} (a : Equiv.Perm Y) (x : Y) :
    a⁻¹ (a x) = x := a.symm_apply_apply x

/-- Automorphisms of the word tree, acting on the left. Every vertex
    maps its children bijectively onto the children of its image. -/
def actors (X : Type) : Subgroup (Equiv.Perm (List X)) where
  carrier := {a | a [] = [] ∧ ∀ v, ∃ p : Equiv.Perm X,
    ∀ x, a (v ++ [x]) = a v ++ [p x]}
  one_mem' := ⟨rfl,fun _ => ⟨1,fun _ => rfl⟩⟩
  mul_mem' := by
    rintro a b ⟨ha,ea⟩ ⟨hb,eb⟩
    refine ⟨by simp [ha,hb],?_⟩
    intro v
    obtain ⟨p,hp⟩ := ea (b v)
    obtain ⟨q,hq⟩ := eb v
    exact ⟨p*q,fun x => by simp only [Equiv.Perm.mul_apply,hq,hp]⟩
  inv_mem' := by
    rintro a ⟨ha,ea⟩
    refine ⟨Equiv.Perm.inv_eq_iff_eq.mpr ha.symm,?_⟩
    intro v
    obtain ⟨p,hp⟩ := ea (a⁻¹ v)
    refine ⟨p⁻¹,fun x => ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq,hp,tree_apply_inv,tree_apply_inv]

abbrev Aut (X : Type) := ↥(actors X)
def act (a : Aut X) : Equiv.Perm (List X) := a.val

@[simp] theorem act_nil (a : Aut X) : act a [] = [] := a.property.1

@[simp] theorem act_mul (a b : Aut X) (w : List X) :
    act (a*b) w = act a (act b w) := rfl

@[simp] theorem act_one (w : List X) : act (1 : Aut X) w = w := rfl

@[simp] theorem act_inv (a : Aut X) : act a⁻¹ = (act a)⁻¹ := rfl

theorem length_preserved (a : Aut X) (w : List X) :
    (act a w).length = w.length := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w x ih =>
    obtain ⟨p,hp⟩ := a.property.2 w
    change ∀ x, act a (w ++ [x]) = act a w ++ [p x] at hp
    simp [hp,ih]

def label (a : Aut X) (w : List X) : Equiv.Perm X := (a.property.2 w).choose
theorem edge (a : Aut X) (w : List X) (x : X) :
    act a (w ++ [x]) = act a w ++ [label a w x] :=
  (a.property.2 w).choose_spec x

theorem first (a : Aut X) (x : X) : act a [x] = [label a [] x] := by
  simpa using edge a [] x

def headAction : Aut X →* Equiv.Perm X := MonoidHom.mk' (fun a => label a []) (by
  intro a b
  ext x
  have h := first (a*b) x
  rw [act_mul,first,first] at h
  exact (List.cons.inj h.symm).1)

theorem cons_action (a : Aut X) (x : X) (v : List X) :
    act a (x::v) = headAction a x :: (act a (x::v)).tail := by
  induction v using List.reverseRecOn with
  | nil =>
    rw [first]
    rfl
  | append_singleton v i ih =>
    have e : x :: (v ++ [i]) = (x::v) ++ [i] := rfl
    rw [e,edge]
    conv_lhs => lhs; rw [ih]
    have h : act a (x::v) ≠ [] := by
      intro k
      rw [k] at ih
      cases ih
    rw [List.tail_append_of_ne_nil h]
    rfl

def subPerm (a : Aut X) (x : X) : Equiv.Perm (List X) where
  toFun v := (act a (x::v)).tail
  invFun v := (act a⁻¹ (headAction a x::v)).tail
  left_inv v := by
    dsimp only
    rw [← cons_action,act_inv,tree_inv_apply]
    rfl
  right_inv v := by
    dsimp only
    have h := cons_action a⁻¹ (headAction a x) v
    rw [map_inv,tree_inv_apply] at h
    rw [← h,act_inv,tree_apply_inv]
    rfl

def sectionAt (a : Aut X) (x : X) : Aut X := by
  refine ⟨subPerm a x,?_,?_⟩
  · change (act a [x]).tail = []
    rw [first]
    rfl
  intro v
  refine ⟨label a (x::v),?_⟩
  intro i
  have h : act a (x::v) ≠ [] := by
    intro k
    have e := cons_action a x v
    rw [k] at e
    cases e
  change (act a ((x::v) ++ [i])).tail = (act a (x::v)).tail ++ _
  rw [edge,List.tail_append_of_ne_nil h]

theorem cons (a : Aut X) (x : X) (v : List X) :
    act a (x::v) = headAction a x :: act (sectionAt a x) v :=
  cons_action a x v

theorem section_one (x : X) : sectionAt 1 x = 1 := by
  apply Subtype.ext
  exact Equiv.Perm.ext (fun _ => rfl)

theorem section_mul (a b : Aut X) (x : X) :
    sectionAt (a*b) x = sectionAt a (headAction b x) * sectionAt b x := by
  apply Subtype.ext
  apply Equiv.Perm.ext
  intro v
  have h := cons (a*b) x v
  rw [act_mul,cons b,cons a] at h
  exact (List.cons.inj h).2.symm

theorem unique (a b : Aut X) (h : headAction a = headAction b)
    (s : sectionAt a = sectionAt b) : a = b := by
  apply Subtype.ext
  apply Equiv.Perm.ext
  intro v
  change act a v = act b v
  cases v with
  | nil => simp
  | cons x v => rw [cons,cons b,h,s]

end RegularTree

end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.act_nil
#print axioms PatternCharacters.RegularTree.act_mul
#print axioms PatternCharacters.RegularTree.act_one
#print axioms PatternCharacters.RegularTree.act_inv
#print axioms PatternCharacters.RegularTree.length_preserved
#print axioms PatternCharacters.RegularTree.edge
#print axioms PatternCharacters.RegularTree.first
#print axioms PatternCharacters.RegularTree.cons_action
#print axioms PatternCharacters.RegularTree.cons
#print axioms PatternCharacters.RegularTree.section_one
#print axioms PatternCharacters.RegularTree.section_mul
#print axioms PatternCharacters.RegularTree.unique
