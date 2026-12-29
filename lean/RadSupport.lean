import RadTree
import Mathlib.Data.Fintype.Option
noncomputable section
open scoped BigOperators
namespace PatternCharacters

namespace RegularTree

variable {X : Type}


private theorem box_apply_inv {Y : Type*} (a : Equiv.Perm Y) (x : Y) :
    a (a⁻¹ x) = x := a.apply_symm_apply x

private theorem box_inv_apply {Y : Type*} (a : Equiv.Perm Y) (x : Y) :
    a⁻¹ (a x) = x := a.symm_apply_apply x

/- Place a group element on one branch with trivial action elsewhere. -/
open scoped Classical in
def inside (x : X) (a : Aut X) (y : X) := if y = x then a else 1

def boxFun (x : X) (a : Aut X) : List X → List X
  | [] => []
  | y::v => y::act (inside x a y) v

theorem boxCancel (x : X) (a : Aut X) (w : List X) :
    boxFun x a⁻¹ (boxFun x a w) = w := by
  classical
  cases w with
  | nil => rfl
  | cons y v =>
    by_cases h : y = x
    · simp [boxFun,inside,h]
    · simp [boxFun,inside,h]

def boxPerm (x : X) (a : Aut X) : Equiv.Perm (List X) where
  toFun := boxFun x a
  invFun := boxFun x a⁻¹
  left_inv := boxCancel x a
  right_inv := by intro v; simpa using boxCancel x a⁻¹ v

def box (x : X) (a : Aut X) : Aut X := by
  refine ⟨boxPerm x a,rfl,?_⟩
  intro v
  cases v with
  | nil =>
    refine ⟨1,fun y => ?_⟩
    exact congrArg (List.cons y) (act_nil (inside x a y))
  | cons y v =>
    exact ⟨label (inside x a y) v,fun z => congrArg (List.cons y) (edge (inside x a y) v z)⟩

theorem box_root (x : X) (a : Aut X) : headAction (box x a) = 1 := by
  ext y
  have h := cons (box x a) y []
  exact (List.cons.inj h).1.symm

theorem box_sec (x : X) (a : Aut X) (y : X) :
    sectionAt (box x a) y = inside x a y := by
  apply Subtype.ext
  exact Equiv.Perm.ext (fun _ => rfl)

/-- The pointwise stabilizer through level n. -/
def level (X : Type) (n : ℕ) : Subgroup (Aut X) where
  carrier := {a | ∀ v : List X, v.length ≤ n → act a v = v}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro a b ha hb v hv
    rw [act_mul,hb v hv,ha v hv]
  inv_mem' := by
    intro a ha v hv
    rw [act_inv, Equiv.Perm.inv_eq_iff_eq]
    exact (ha _ hv).symm

theorem level_le {m n : ℕ} (h : m ≤ n) : level X n ≤ level X m :=
  fun _ ha v hv => ha v (le_trans hv h)

instance level_normal (n : ℕ) : (level X n).Normal := by
  constructor
  intro a ha g v hv
  rw [act_mul,act_mul,ha _ ((length_preserved g⁻¹ v).le.trans hv),
    act_inv,box_apply_inv]

theorem level_step (n : ℕ) (a : Aut X) :
    a ∈ level X (n+1) ↔ headAction a = 1 ∧ ∀ x, sectionAt a x ∈ level X n := by
  constructor
  · intro h
    constructor
    · ext x
      have e := h [x] (by simp)
      rw [cons] at e
      exact (List.cons.inj e).1
    · intro x v hv
      have e := h (x::v) (Nat.succ_le_succ hv)
      rw [cons] at e
      exact (List.cons.inj e).2
  · rintro ⟨p,j⟩ v hv
    cases v with
    | nil => exact act_nil a
    | cons x v =>
      rw [cons,p,Equiv.Perm.one_apply,j x v (Nat.le_of_succ_le_succ hv)]

theorem finite_level_words [Finite X] (n : ℕ) :
    Finite {v : List X // v.length ≤ n} := by
  induction n with
  | zero =>
    refine Finite.of_injective (fun _ => ()) ?_
    intro v w _
    exact Subtype.ext ((List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero v.property)).trans
      (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero w.property)).symm)
  | succ n ih =>
    let := Fintype.ofFinite X
    let := Fintype.ofFinite {v : List X // v.length ≤ n}
    let f : Option (X × {v : List X // v.length ≤ n}) → {v : List X // v.length ≤ n+1}
      | .none => ⟨[],Nat.zero_le _⟩
      | .some (x,v) => ⟨x::v.val,Nat.succ_le_succ v.property⟩
    refine Finite.of_surjective f ?_
    rintro ⟨w,hw⟩
    cases w with
    | nil => exact ⟨none,rfl⟩
    | cons x v => exact ⟨some (x,⟨v,Nat.le_of_succ_le_succ hw⟩),rfl⟩

instance level_index [Finite X] (n : ℕ) : (level X n).FiniteIndex := by
  let := finite_level_words (X := X) n
  let f := fun q : Aut X ⧸ level X n => fun v : {v : List X // v.length ≤ n} =>
    (⟨act q.out v,by rw [length_preserved];exact v.property⟩ : {w : List X // w.length ≤ n})
  have : Finite (Aut X ⧸ level X n) := by
    refine Finite.of_injective f ?_
    intro q r e
    have eq : QuotientGroup.mk q.out = (QuotientGroup.mk r.out : Aut X ⧸ level X n) := by
      apply QuotientGroup.eq.mpr
      intro v hv
      have h : act q.out v = act r.out v := congrArg Subtype.val (congrFun e ⟨v,hv⟩)
      rw [act_mul,act_inv,← h,box_inv_apply]
    exact q.out_eq.symm.trans (eq.trans r.out_eq)
  exact Subgroup.finiteIndex_of_finite_quotient

end RegularTree

end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.boxCancel
#print axioms PatternCharacters.RegularTree.box_root
#print axioms PatternCharacters.RegularTree.box_sec
#print axioms PatternCharacters.RegularTree.level_le
#print axioms PatternCharacters.RegularTree.level_step
#print axioms PatternCharacters.RegularTree.finite_level_words
