import RadSupport
noncomputable section
open scoped BigOperators
namespace PatternCharacters

namespace RegularTree

variable {X : Type}


def readSection (a : Aut X) : List X → Aut X
  | [] => a
  | x::w => readSection (sectionAt a x) w

theorem read_one (v : List X) : readSection (1 : Aut X) v = 1 := by
  induction v with
  | nil => rfl
  | cons x v ih => rw [readSection,section_one,ih]

theorem read_mul (a b : Aut X) (v : List X) :
    readSection (a*b) v = readSection a (act b v) * readSection b v := by
  induction v generalizing a b with
  | nil => simp [readSection]
  | cons x v ih => rw [readSection,section_mul,ih,cons,readSection,readSection]

theorem read_inv (a : Aut X) (v : List X) :
    readSection a⁻¹ v = (readSection a (act a⁻¹ v))⁻¹ := by
  have h := read_mul a a⁻¹ v
  rw [mul_inv_cancel,read_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- P is the preimage of the allowed patterns under restriction to a
    finite level, expressed as a subgroup of all tree automorphisms. -/
def permitted (P : Subgroup (Aut X)) : Subgroup (Aut X) where
  carrier := {a | ∀ v, readSection a v ∈ P}
  one_mem' := fun v => by rw [read_one]; exact P.one_mem
  mul_mem' := by
    intro a b ha hb v
    rw [read_mul]
    exact P.mul_mem (ha _) (hb _)
  inv_mem' := by
    intro a ha v
    rw [read_inv]
    exact P.inv_mem (ha _)

def sub (P : Subgroup (Aut X)) (a : permitted P) (x : X) : permitted P :=
  ⟨sectionAt a.val x,fun v => a.property (x::v)⟩

def fixThrough (P : Subgroup (Aut X)) (n : ℕ) : Subgroup (permitted P) :=
  (level X n).subgroupOf (permitted P)

instance fix_normal (P : Subgroup (Aut X)) (n : ℕ) : (fixThrough P n).Normal :=
  Subgroup.normal_subgroupOf

instance fix_index [Finite X] (P : Subgroup (Aut X)) (n : ℕ) :
    (fixThrough P n).FiniteIndex := by
  unfold fixThrough
  exact Subgroup.instFiniteIndex_subgroupOf _ _

theorem box_ok {P : Subgroup (Aut X)} {m : ℕ} (hm : level X (m+1) ≤ P)
    (x : X) (a : permitted P) (ha : a ∈ fixThrough P m) :
    box x a.val ∈ permitted P := by
  classical
  have h (y : X) : sectionAt (box x a.val) y = inside x a.val y := box_sec _ _ _
  intro v
  cases v with
  | nil =>
    apply hm
    apply (level_step m _).mpr
    refine ⟨box_root x a.val,?_⟩
    intro y
    rw [readSection,h]
    by_cases e : y = x
    · simpa only [inside,ite_eq_left e] using (show a.val ∈ level X m from ha)
    · simpa only [inside,ite_eq_right e] using (level X m).one_mem
  | cons y v =>
    rw [readSection,h]
    by_cases e : y = x
    · simpa only [inside,ite_eq_left e] using a.property v
    · simp only [inside,ite_eq_right e,read_one]
      exact P.one_mem

/-- The actual recursion beginning at any depth m with St(m+1) ≤ P. -/
def system [Finite X] (P : Subgroup (Aut X)) (m : ℕ) (hm : level X (m+1) ≤ P) :
    Tower (permitted P) X where
  root := headAction.comp (permitted P).subtype
  sec := sub P
  sec_one x := Subtype.ext (section_one x)
  sec_mul a b x := Subtype.ext (section_mul a.val b.val x)
  unique a b e h := Subtype.ext (unique _ _ e (funext fun x => congrArg Subtype.val (congrFun h x)))
  L n := fixThrough P (m+n)
  normal n := fix_normal _ _
  finite n := fix_index _ _
  step n := fun _ ha => level_le (Nat.le_succ (m+n)) ha
  peel n a := level_step (m+n) a.val
  localize x k hk := by
    classical
    refine ⟨⟨box x k.val,box_ok hm x k hk⟩,box_root _ _,?_,?_⟩
    · exact Subtype.ext ((box_sec x k.val x).trans (ite_eq_left rfl))
    · intro y e
      exact Subtype.ext ((box_sec x k.val y).trans (ite_eq_right e))

theorem finite_type_power [Finite X] {P : Subgroup (Aut X)} {m : ℕ}
    (hm : level X (m+1) ≤ P) :
    ∃ E : ℕ, 0 < E ∧ ∀ H : Subgroup (permitted P), fixThrough P m ≤ H →
      ∀ g : H, ∀ n, ∃ d ∈ commutator H,
        (↑(d⁻¹ * g^E) : permitted P) ∈ fixThrough P n := by
  obtain ⟨E,hE,h⟩ := (system P m hm).uniform_powers
  refine ⟨E,hE,?_⟩
  intro H hH g n
  obtain ⟨d,hd,e⟩ := h H hH g n
  exact ⟨d,hd,level_le (Nat.le_add_left n m) e⟩

end RegularTree

end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.read_one
#print axioms PatternCharacters.RegularTree.read_mul
#print axioms PatternCharacters.RegularTree.read_inv
#print axioms PatternCharacters.RegularTree.box_ok
#print axioms PatternCharacters.RegularTree.finite_type_power
