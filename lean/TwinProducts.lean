import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! Matching finite blocks and passing to a single normal generator. -/
namespace TwinProducts
open scoped commutatorElement
variable {G : Type*} [Group G]

theorem interchange {x y z w : G} (h : Commute y z) :
    x * y * (z * w) = x * z * (y * w) := by
  rw [← mul_assoc, mul_assoc x, h.eq, ← mul_assoc x, mul_assoc]

theorem two_blocks {a b x y : G}
    (ax : Commute a x) (ay : Commute a y)
    (bx : Commute b x) (by' : Commute b y) :
    ⁅a*x,b*y⁆ = ⁅a,b⁆ * ⁅x,y⁆ := by
  simp only [commutatorElement_def]
  rw [ax.eq, mul_inv_rev, ← ax.eq, by'.eq, mul_inv_rev, ← by'.eq,
    interchange bx.symm,
    interchange (ax.mul_right ay).symm.inv_right,
    interchange ((bx.mul_right by').mul_right bx.inv_right).symm.inv_right]

variable {I : Type*}

/-- Positions not meeting their partners have a commuting entry on the
other side. Such pairs contribute the identity. The two lists can be
padded independently by identities to have a common indexing. -/
theorem matched (a b : I → G) (l : List I)
    (disjoint : l.Pairwise (fun i j => Commute (a i) (a j) ∧ Commute (a i) (b j) ∧
      Commute (b i) (a j) ∧ Commute (b i) (b j))) :
    ⁅(l.map a).prod,(l.map b).prod⁆ = (l.map fun i => ⁅a i,b i⁆).prod := by
  induction l with
  | nil => simp
  | cons i t ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp disjoint
    have aux (x : G) (f : I → G) (ok : ∀ j ∈ t, Commute x (f j)) :
        Commute x (t.map f).prod := by
      apply Commute.list_prod_right
      intro y hy
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
      exact ok j hj
    simp only [List.map_cons, List.prod_cons]
    rw [two_blocks (aux _ _ fun j hj => (head j hj).1)
      (aux _ _ fun j hj => (head j hj).2.1)
      (aux _ _ fun j hj => (head j hj).2.2.1)
      (aux _ _ fun j hj => (head j hj).2.2.2), ih tail]

theorem span_commutes {a b : G} (hab : Commute a b)
    {x y : G} (hx : x ∈ Subgroup.closure ({a,b} : Set G))
    (hy : y ∈ Subgroup.closure ({a,b} : Set G)) : Commute x y := by
  have left (z : G) (hz : z ∈ ({a,b} : Set G)) : Commute x z := by
    have hh : Subgroup.closure ({a,b} : Set G) ≤ Subgroup.centralizer {z} := by
      apply (Subgroup.closure_le _).mpr
      intro t ht
      apply Subgroup.mem_centralizer_iff.mpr
      rintro u (rfl : u = z)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ht
      rcases hz with h|h <;> rcases ht with k|k <;> subst_vars <;>
        first | rfl | exact hab.eq | exact hab.symm.eq
    exact (commute_iff_eq _ _).mpr (Subgroup.mem_centralizer_iff.mp (hh hx) z rfl).symm
  have right : Subgroup.closure ({a,b} : Set G) ≤ Subgroup.centralizer {x} := by
    apply (Subgroup.closure_le _).mpr
    intro z hz
    exact Subgroup.mem_centralizer_iff.mpr (by
      intro u hu
      rw [Set.mem_singleton_iff] at hu
      rw [hu]
      exact (left z hz).eq)
  exact (commute_iff_eq _ _).mpr (Subgroup.mem_centralizer_iff.mp (right hy) x rfl)

/-- In each finite quotient the ordinary derived group of the pair lies
in the ambient normal closure of its single commutator. -/
theorem normal_generator (a b : G) (N : Subgroup G) [N.Normal] (hn : ⁅a,b⁆ ∈ N) :
    ⁅Subgroup.closure ({a,b} : Set G),Subgroup.closure ({a,b} : Set G)⁆ ≤ N := by
  let f := QuotientGroup.mk' N
  have hf : Commute (f a) (f b) := by
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr hn
  have hle : Subgroup.closure ({a,b} : Set G) ≤
      (Subgroup.closure ({f a,f b} : Set (G ⧸ N))).comap f := by
    apply (Subgroup.closure_le _).mpr
    intro z hz
    apply Subgroup.subset_closure
    rcases hz with h|h
    · exact Or.inl (congrArg f h)
    · exact Or.inr (congrArg f (Set.mem_singleton_iff.mp h))
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  apply (QuotientGroup.eq_one_iff _).mp
  change f ⁅x,y⁆ = 1
  rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
  exact span_commutes hf (hle hx) (hle hy)

end TwinProducts
#print axioms TwinProducts.interchange
#print axioms TwinProducts.two_blocks
#print axioms TwinProducts.matched
#print axioms TwinProducts.span_commutes
#print axioms TwinProducts.normal_generator
