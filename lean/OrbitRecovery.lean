import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Hom.Defs

/-! Recovery in increasing order of depth, with possibly overlapping factor images. -/
namespace OpenBranch
universe u v w z
variable {I : Type u} [DecidableEq I] {P : I → Type v} [∀ i, Group (P i)]
  {A : I → Type w} {L : Type z} [Group L]

/-- Conjugating an element of one factor only uses the corresponding coordinate. -/
theorem conj_single (a : ∀ i, P i) (i : I) (x : P i) :
    a * Pi.mulSingle i x * a⁻¹ = Pi.mulSingle i (a i * x * (a i)⁻¹) := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Pi.mulSingle_eq_of_ne h]

/-- Individual factor images may intersect. Equal products still induce identical
    conjugations on each factor, since every individual factor embeds. -/
theorem same_action (f : (∀ i, P i) →* L)
    (inj : ∀ i, Function.Injective (fun x : P i => f (Pi.mulSingle i x)))
    (a b : ∀ i, P i) (h : f a = f b) (i : I) (x : P i) :
    a i * x * (a i)⁻¹ = b i * x * (b i)⁻¹ := by
  apply inj i
  change f (Pi.mulSingle i _) = f (Pi.mulSingle i _)
  rw [← conj_single a i x, ← conj_single b i x, map_mul, map_mul, map_inv,
      map_mul f (b * _), map_mul f b, map_inv, h]

/-- A word is a product of one chosen lift for each orbit block. -/
def word (lift : ∀ i, A i → ∀ j, P j) (x : ∀ i, A i) :
    List I → (∀ j, P j)
  | [] => 1
  | i :: t => lift i (x i) * word lift x t

omit [DecidableEq I] in
theorem silent_tail (lift : ∀ i, A i → ∀ j, P j) (x : ∀ i, A i)
    (i : I) (t : List I) (h : ∀ j ∈ t, ∀ a, lift j a i = 1) :
    word lift x t i = 1 := by
  induction t with
  | nil => rfl
  | cons j t ih =>
    rw [word, Pi.mul_apply, h j (by simp), ih (fun k hk => h k (by simp [hk])), one_mul]

/-- Later lifts vanish in earlier coordinates. No commutation relation between
    the lifts is assumed, and the earlier lifts may have arbitrary later entries. -/
theorem read_word (f : (∀ i, P i) →* L)
    (inj : ∀ i, Function.Injective (fun x : P i => f (Pi.mulSingle i x)))
    (lift : ∀ i, A i → ∀ j, P j)
    (sep : ∀ i (a b : A i), (∀ z, lift i a i * z * (lift i a i)⁻¹ =
        lift i b i * z * (lift i b i)⁻¹) → a = b)
    (x y : ∀ i, A i) (s : List I)
    (tri : s.Pairwise (fun i j => ∀ a, lift j a i = 1))
    (eq : f (word lift x s) = f (word lift y s)) :
    ∀ i ∈ s, x i = y i := by
  induction s with
  | nil => simp
  | cons i t ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp tri
    have e : x i = y i := by
      apply sep i
      intro z
      have p := same_action f inj _ _ eq i z
      simpa only [word, Pi.mul_apply, silent_tail lift x i t head,
        silent_tail lift y i t head, mul_one] using p
    rw [word, word, map_mul, map_mul, e] at eq
    have tEq := ih tail (mul_left_cancel eq)
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · exact e
    · exact tEq j h

/-- A product lower bound inside a prescribed target (for example the image
    of the derived group). The target can be strictly smaller than L. -/
theorem triangular_count [Fintype I] [∀ i, Fintype (A i)]
    (f : (∀ i, P i) →* L)
    (inj : ∀ i, Function.Injective (fun x : P i => f (Pi.mulSingle i x)))
    (lift : ∀ i, A i → ∀ j, P j)
    (sep : ∀ i (a b : A i), (∀ z, lift i a i * z * (lift i a i)⁻¹ =
        lift i b i * z * (lift i b i)⁻¹) → a = b)
    (s : List I) (all : ∀ i, i ∈ s)
    (tri : s.Pairwise (fun i j => ∀ a, lift j a i = 1))
    (R : L → Prop) [Fintype {g // R g}]
    (inside : ∀ x, R (f (word lift x s))) :
    (∏ i, Fintype.card (A i)) ≤ Fintype.card {g // R g} := by
  let encode : (∀ i, A i) → {g // R g} := fun x => ⟨f (word lift x s), inside x⟩
  have e : Function.Injective encode := by
    intro x y h
    funext i
    exact read_word f inj lift sep x y s tri (congrArg Subtype.val h) i (all i)
  rw [← Fintype.card_pi]
  exact Fintype.card_le_of_injective encode e

end OpenBranch

#print axioms OpenBranch.conj_single
#print axioms OpenBranch.same_action
#print axioms OpenBranch.silent_tail
#print axioms OpenBranch.read_word
#print axioms OpenBranch.triangular_count
