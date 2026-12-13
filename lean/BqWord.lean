import RadPattern
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters
namespace RegularTree
namespace Branch

variable {X : Type}

abbrev Row (X : Type) (h : ℕ) := {v : List X // v.length = h}

theorem row_card [Finite X] (n : ℕ) :
    Nat.card (Row X n) = Nat.card X ^ n := by
  letI := Fintype.ofFinite X
  change Nat.card (List.Vector X n) = _
  rw [Nat.card_congr (Equiv.vectorEquivFin X n)]
  simp [Nat.card_eq_fintype_card, Fintype.card_fun]

instance rowFinite [Finite X] (n : ℕ) : Finite (Row X n) :=
  Finite.of_injective (Equiv.vectorEquivFin X n) (Equiv.vectorEquivFin X n).injective

def atRow (a : Aut X) {n : ℕ} (v : Row X n) : Row X n :=
  ⟨act a v.val, (length_preserved _ _).trans v.property⟩

@[simp] theorem at_mul (a b : Aut X) {n : ℕ} (v : Row X n) :
    atRow (a*b) v = atRow a (atRow b v) := rfl

@[simp] theorem at_one {n : ℕ} (v : Row X n) : atRow 1 v = v := rfl

def join {h n : ℕ} (v : Row X h) (w : Row X n) : Row X (h+n) :=
  ⟨v.val ++ w.val, by simp [v.property,w.property]⟩

theorem split {h n : ℕ} (z : Row X (h+n)) :
    ∃ v : Row X h, ∃ w : Row X n, z = join v w := by
  refine ⟨⟨z.val.take h,by simp [z.property]⟩,⟨z.val.drop h,by simp [z.property]⟩,?_⟩
  exact Subtype.ext (List.take_append_drop _ _).symm

theorem join_inj {h n : ℕ} {v u : Row X h} {w z : Row X n}
    (e : join v w = join u z) : v = u ∧ w = z := by
  have h := List.append_inj (congrArg Subtype.val e)
    (v.property.trans u.property.symm)
  exact ⟨Subtype.ext h.1,Subtype.ext h.2⟩

theorem below_act (a : Aut X) (v w : List X) :
    act a (v ++ w) = act a v ++ act (readSection a v) w := by
  induction v generalizing a with
  | nil => simp [readSection]
  | cons x v ih =>
    rw [List.cons_append,cons,cons a,ih,readSection,List.cons_append]

theorem preserves_prefix (a : Aut X) {v w : List X} (e : v <+: w) :
    act a v <+: act a w := by
  obtain ⟨s,rfl⟩ := e
  rw [below_act]
  exact List.prefix_append _ _

theorem prefix_iff (a : Aut X) (v w : List X) :
    act a v <+: act a w ↔ v <+: w := by
  refine ⟨fun e => ?_,preserves_prefix a⟩
  simpa using preserves_prefix a⁻¹ e

theorem sec_append (a : Aut X) (v w : List X) :
    readSection a (v ++ w) = readSection (readSection a v) w := by
  induction v generalizing a with
  | nil => rfl
  | cons x v ih => exact ih (sectionAt a x)

theorem ext_tree {a b : Aut X} (e : ∀ v, act a v = act b v) : a = b :=
  Subtype.ext (Equiv.Perm.ext e)

theorem ext_level {n : ℕ} {a b : Aut X} (e : ∀ v : List X, v.length ≤ n → act a v = act b v) :
    a⁻¹ * b ∈ level X n := by
  intro v hv
  rw [act_mul,← e v hv,act_inv,Equiv.Perm.inv_apply_self]

theorem eq_level {n : ℕ} {a b : Aut X} (e : a⁻¹ * b ∈ level X n) :
    ∀ v : List X, v.length ≤ n → act a v = act b v := by
  intro v hv
  have h := e v hv
  rw [act_mul,act_inv,Equiv.Perm.inv_eq_iff_eq] at h
  exact h.symm

theorem extension [Nonempty X] (w : List X) {n : ℕ} (hw : w.length ≤ n) :
    ∃ v : List X, v.length = n ∧ w <+: v := by
  refine ⟨w ++ List.replicate (n-w.length) (Classical.arbitrary X),?_,List.prefix_append _ _⟩
  simp only [List.length_append,List.length_replicate]
  omega

theorem level_iff_row [Nonempty X] {a : Aut X} {n : ℕ} :
    a ∈ level X n ↔ ∀ v : Row X n, act a v.val = v.val := by
  refine ⟨fun ha v => ha _ v.property.le,?_⟩
  intro ha w hw
  obtain ⟨v,hv,s,hvs⟩ := extension w hw
  subst v
  have h : act a (w ++ s) = w ++ s := ha ⟨_,hv⟩
  rw [below_act] at h
  exact List.append_inj_left h (length_preserved a w)

theorem level_add {a : Aut X} {n t : ℕ} :
    a ∈ level X (n+t) ↔ a ∈ level X n ∧ ∀ v : Row X n, readSection a v.val ∈ level X t := by
  constructor
  · intro ha
    have f := level_le (Nat.le_add_right n t) ha
    refine ⟨f,?_⟩
    intro v w hw
    have e := ha (v.val ++ w) (by rw [List.length_append,v.property]; omega)
    rw [below_act,f _ v.property.le] at e
    exact List.append_cancel_left e
  · rintro ⟨f,g⟩ w hw
    by_cases l : w.length ≤ n
    · exact f _ l
    let v : Row X n := ⟨w.take n, by rw [List.length_take];omega⟩
    have e : v.val ++ w.drop n = w := List.take_append_drop _ _
    exact e ▸ (show act a (v.val ++ w.drop n) = v.val ++ w.drop n by
      rw [below_act,f _ v.property.le,g v _ (by rw [List.length_drop];omega)])

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.row_card
#print axioms PatternCharacters.RegularTree.Branch.at_mul
#print axioms PatternCharacters.RegularTree.Branch.at_one
#print axioms PatternCharacters.RegularTree.Branch.split
#print axioms PatternCharacters.RegularTree.Branch.join_inj
#print axioms PatternCharacters.RegularTree.Branch.below_act
#print axioms PatternCharacters.RegularTree.Branch.preserves_prefix
#print axioms PatternCharacters.RegularTree.Branch.prefix_iff
#print axioms PatternCharacters.RegularTree.Branch.sec_append
#print axioms PatternCharacters.RegularTree.Branch.ext_tree
#print axioms PatternCharacters.RegularTree.Branch.ext_level
#print axioms PatternCharacters.RegularTree.Branch.eq_level
#print axioms PatternCharacters.RegularTree.Branch.extension
#print axioms PatternCharacters.RegularTree.Branch.level_iff_row
#print axioms PatternCharacters.RegularTree.Branch.level_add
