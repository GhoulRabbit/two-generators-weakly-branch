import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Subgroup.Ker

/-! Normal subgroups obtained by reading one invariant block at a time.
    The maps act on the full groups, not on a single finite quotient. -/
namespace ExactSupport
open scoped commutatorElement
universe u v w
variable {G : Type u} [Group G] {I : Type v} {P : I → Type w} [∀ i, Group (P i)]
variable (π : ∀ i, G →* P i) (D : Subgroup G)

/-- D will be the closed derived group. Keep the kernel on all other blocks. -/
def block (i : I) : Subgroup G where
  carrier := {x | x ∈ D ∧ ∀ j, j ≠ i → π j x = 1}
  one_mem' := ⟨D.one_mem, fun j _ => map_one (π j)⟩
  mul_mem' := by
    intro x y hx hy
    refine ⟨D.mul_mem hx.1 hy.1, ?_⟩
    intro j hj
    rw [map_mul, hx.2 j hj, hy.2 j hj, one_mul]
  inv_mem' := by
    intro x hx
    refine ⟨D.inv_mem hx.1, ?_⟩
    intro j hj
    rw [map_inv, hx.2 j hj, inv_one]

instance normal [hD : D.Normal] (i : I) : (block π D i).Normal where
  conj_mem := by
    intro x hx g
    refine ⟨hD.conj_mem x hx.1 g, ?_⟩
    intro j hj
    rw [map_mul, map_mul, map_inv, hx.2 j hj, mul_one, mul_inv_cancel]

/-- Exact silence is needed for only the first commutator. -/
theorem first (i : I) (a b : G) (hd : ⁅a,b⁆ ∈ D)
    (away : ∀ j, j ≠ i → Commute (π j a) (π j b)) : ⁅a,b⁆ ∈ block π D i := by
  refine ⟨hd, ?_⟩
  intro j hj
  rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
  exact away j hj

def longer (a : G) (l : List G) := l.foldl (fun x y => ⁅x,y⁆) a

theorem keep [D.Normal] (i : I) {x : G} (hx : x ∈ block π D i) (l : List G) :
    longer x l ∈ block π D i := by
  induction l generalizing x with
  | nil => exact hx
  | cons y t ih =>
    exact ih ((Subgroup.commutator_le_left (block π D i) ⊤)
      (Subgroup.commutator_mem_commutator hx (Subgroup.mem_top y)))

theorem recovered [D.Normal] (i : I) (a b g : G) (hd : ⁅a,b⁆ ∈ D)
    (away : ∀ j, j ≠ i → Commute (π j a) (π j b)) (l : List G) :
    g * longer ⁅a,b⁆ l * g⁻¹ ∈ block π D i :=
  (normal π D i).conj_mem _ (keep π D i (first π D i a b hd away) l) _

/-- Evaluate a possibly infinite tuple of supported elements coordinatewise.
In the tree the result belongs to G by closedness and disjoint support. -/
def encode (x : ∀ i, block π D i) : ∀ j, P j := fun j => π j (x j)

theorem injective (faithful : ∀ x y, (∀ j, π j x = π j y) → x = y) :
    Function.Injective (encode π D) := by
  intro x y h
  funext i
  apply Subtype.ext
  apply faithful
  intro j
  by_cases e : j = i
  · subst j
    exact congrFun h i
  · rw [(x i).property.2 j e, (y i).property.2 j e]

theorem disjoint_commute (faithful : ∀ x y, (∀ j, π j x = π j y) → x = y)
    {i j : I} (ne : i ≠ j) (x : block π D i) (y : block π D j) :
    Commute (x:G) (y:G) := by
  apply faithful
  intro k
  rw [map_mul, map_mul]
  by_cases h : k = i
  · subst k
    rw [y.property.2 i ne, one_mul, mul_one]
  · rw [x.property.2 k h, one_mul, mul_one]

end ExactSupport

#print axioms ExactSupport.normal
#print axioms ExactSupport.first
#print axioms ExactSupport.keep
#print axioms ExactSupport.recovered
#print axioms ExactSupport.injective
#print axioms ExactSupport.disjoint_commute