import BqWord
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch

variable {X : Type}

def place : List X → Aut X → Aut X
  | [],a => a
  | x::v,a => box x (place v a)

@[simp] theorem place_nil (a : Aut X) : place [] a = a := rfl

theorem place_append (v w : List X) (a : Aut X) :
    place (v ++ w) a = place v (place w a) := by
  induction v with
  | nil => rfl
  | cons x v ih => rw [List.cons_append,place,ih,place]

@[simp] theorem place_on (v : List X) (a : Aut X) (w : List X) :
    act (place v a) (v ++ w) = v ++ act a w := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    rw [List.cons_append,place,cons,box_root,Equiv.Perm.one_apply,box_sec]
    rw [inside,ite_eq_left rfl,ih,List.cons_append]

theorem place_off {v w : List X} (a : Aut X) (e : ¬ v <+: w) :
    act (place v a) w = w := by
  induction v generalizing w with
  | nil => exact False.elim (e List.nil_prefix)
  | cons x v ih =>
    cases w with
    | nil => simp
    | cons y w =>
      rw [place,cons,box_root,Equiv.Perm.one_apply,box_sec]
      by_cases h : y = x
      · subst y
        have h : ¬ v <+: w := by
          rintro ⟨z,rfl⟩
          exact e ⟨z,rfl⟩
        rw [inside,ite_eq_left rfl,ih h]
      · rw [inside,ite_eq_right h,act_one]

theorem place_st (v : List X) (a : Aut X) :
    place v a ∈ level X v.length := by
  intro w hw
  by_cases e : v <+: w
  · have h := e.eq_of_length_le hw
    subst w
    simpa using place_on v a []
  · exact place_off a e

theorem place_sec (v : List X) (a : Aut X) :
    readSection (place v a) v = a := by
  apply ext_tree
  intro w
  have h := place_on v a w
  rw [below_act,place_st v a v le_rfl] at h
  exact List.append_cancel_left h

theorem place_injective (v : List X) : Function.Injective (place v) := by
  intro a b h
  simpa only [place_sec] using congrArg (fun g => readSection g v) h

theorem place_mul (v : List X) (a b : Aut X) :
    place v (a*b) = place v a * place v b := by
  apply ext_tree
  intro w
  rw [act_mul]
  by_cases e : v <+: w
  · obtain ⟨t,rfl⟩ := e
    rw [place_on,place_on,place_on,act_mul]
  · rw [place_off _ e,place_off _ e,place_off _ e]

def putAt (v : List X) : Aut X →* Aut X :=
  MonoidHom.mk' (place v) (place_mul v)

@[simp] theorem putAt_apply (v : List X) (a : Aut X) : putAt v a = place v a := rfl

@[simp] theorem place_one (v : List X) : place v 1 = 1 := (putAt v).map_one

@[simp] theorem place_inv (v : List X) (a : Aut X) :
    place v a⁻¹ = (place v a)⁻¹ := (putAt v).map_inv a

theorem place_pow (v : List X) (a : Aut X) (n : ℕ) :
    place v (a^n) = (place v a)^n := (putAt v).map_pow a n

theorem place_commutator (v : List X) (a b : Aut X) :
    place v ⁅a,b⁆ = ⁅place v a,place v b⁆ := by
  simp only [commutatorElement_def,place_mul,place_inv]

theorem place_conj (a : Aut X) (v : List X) (b : Aut X) :
    a * place v b * a⁻¹ =
      place (act a v) (readSection a v * b * (readSection a v)⁻¹) := by
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply ext_tree
  intro w
  rw [act_mul,act_mul]
  by_cases e : v <+: w
  · obtain ⟨t,rfl⟩ := e
    rw [place_on,below_act,below_act a v t,place_on,act_mul,act_inv]
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply, act_mul]
  · rw [place_off _ e,place_off _ (mt (prefix_iff _ _ _).mp e)]

/-- Two words are on distinct branches. -/
def apart (v w : List X) : Prop := ¬ (v <+: w) ∧ ¬ (w <+: v)

theorem apart.symm {v w : List X} (h : apart v w) : apart w v := ⟨h.2,h.1⟩

theorem apart.extend {v w : List X} (h : apart v w) (s t : List X) :
    apart (v ++ s) (w ++ t) := by
  have d : ∀ u, v <+: u → w <+: u → False := by
    intro u hv hw
    exact (List.prefix_or_prefix_of_prefix hv hw).elim h.1 h.2
  exact ⟨fun e => d _ ((List.prefix_append _ _).trans e) (List.prefix_append _ _),
    fun e => d _ (List.prefix_append _ _) ((List.prefix_append _ _).trans e)⟩

theorem apart.below {v w : List X} (h : apart v w) (s : List X) : ¬ v <+: w ++ s := by
  simpa using (h.extend [] s).1

theorem apart_row {h : ℕ} {v w : Row X h} (e : v ≠ w) : apart v.val w.val :=
  ⟨fun a => e (Subtype.ext (a.eq_of_length (v.property.trans w.property.symm))),
   fun a => e (Subtype.ext (a.eq_of_length (w.property.trans v.property.symm)).symm)⟩

theorem disjoint_commute {v w : List X} (e : apart v w) (a b : Aut X) :
    Commute (place v a) (place w b) := by
  show place v a * place w b = place w b * place v a
  apply ext_tree
  intro t
  rw [act_mul,act_mul]
  by_cases hv : v <+: t
  · obtain ⟨z,rfl⟩ := hv
    rw [place_off b (e.symm.below z),place_on,place_off _ (e.symm.below _)]
  by_cases hw : w <+: t
  · obtain ⟨z,rfl⟩ := hw
    rw [place_off _ hv,place_on,place_off _ (e.below _)]
  rw [place_off _ hv,place_off _ hw,place_off _ hv]

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.place_nil
#print axioms PatternCharacters.RegularTree.Branch.place_append
#print axioms PatternCharacters.RegularTree.Branch.place_on
#print axioms PatternCharacters.RegularTree.Branch.place_off
#print axioms PatternCharacters.RegularTree.Branch.place_st
#print axioms PatternCharacters.RegularTree.Branch.place_sec
#print axioms PatternCharacters.RegularTree.Branch.place_injective
#print axioms PatternCharacters.RegularTree.Branch.place_mul
#print axioms PatternCharacters.RegularTree.Branch.putAt_apply
#print axioms PatternCharacters.RegularTree.Branch.place_one
#print axioms PatternCharacters.RegularTree.Branch.place_inv
#print axioms PatternCharacters.RegularTree.Branch.place_pow
#print axioms PatternCharacters.RegularTree.Branch.place_commutator
#print axioms PatternCharacters.RegularTree.Branch.place_conj
#print axioms PatternCharacters.RegularTree.Branch.apart.symm
#print axioms PatternCharacters.RegularTree.Branch.apart.extend
#print axioms PatternCharacters.RegularTree.Branch.apart.below
#print axioms PatternCharacters.RegularTree.Branch.apart_row
#print axioms PatternCharacters.RegularTree.Branch.disjoint_commute
