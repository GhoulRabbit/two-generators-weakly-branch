import Mathlib.GroupTheory.Index

/-! Finite-index estimates for lifting a filtration through an epimorphism. -/
namespace LiftFiltration

open Subgroup
variable {G Q : Type*} [Group G] [Group Q]

theorem relative (X A : Subgroup G) (pos : X.index ≠ 0) :
    X.relIndex A ≤ X.index := by
  rw [← relIndex_top_right] at pos ⊢
  exact relIndex_le_of_le_right le_top pos

theorem lift_step {f : G →* Q} (onto : Function.Surjective f)
    (F : Subgroup Q) (D : Subgroup G) (hF : F.index ≠ 0) (hD : D.index ≠ 0) :
    F.index ≤ (F.comap f ⊓ D).index ∧ (F.comap f ⊓ D).index ≤ F.index * D.index := by
  rw [← index_comap_of_surjective F onto] at hF ⊢
  constructor
  · have hz := relIndex_inf_ne_zero (L:=(⊤ : Subgroup G)) (H:=F.comap f) (K:=D)
      (by rwa [relIndex_top_right]) (by rwa [relIndex_top_right])
    rw [← relIndex_top_right, ← relIndex_top_right (F.comap f ⊓ D)]
    exact relIndex_le_of_le_left inf_le_left hz
  exact index_inf_le

/-- Any intervening index loses at most the relative index between the levels,
even when the observed subgroup has infinite index. -/
theorem refine {M L : Subgroup G} (A : Subgroup G) (le : M ≤ L)
    (pos : M.index ≠ 0) :
    L.relIndex A ≤ M.relIndex A ∧
    M.relIndex A ≤ M.relIndex L * L.relIndex A := by
  have hz : M.relIndex (⊤ : Subgroup G) ≠ 0 := by rwa [relIndex_top_right]
  constructor
  · exact relIndex_le_of_le_left le
      (fun h => hz (relIndex_eq_zero_of_le_right le_top h))
  rw [← inf_of_le_left le, ← relIndex_inf_mul_relIndex, inf_relIndex_right]
  exact Nat.mul_le_mul_right _ (relIndex_le_of_le_right inf_le_left
    (fun h => hz (relIndex_eq_zero_of_le_right le_top h)))

theorem common_scale {f : G →* Q} (onto : Function.Surjective f)
    (A L D : Subgroup G) (F : Subgroup Q)
    (same : L.index = F.index) (le : F.comap f ⊓ D ≤ L)
    (hF : F.index ≠ 0) (hD : D.index ≠ 0) :
    L.relIndex A ≤ F.relIndex (A.map f) * D.index ∧
    F.relIndex (A.map f) ≤ L.relIndex A * D.index := by
  obtain ⟨lo,hi⟩ := lift_step onto F D hF hD
  have hp := (Nat.pos_of_ne_zero hF).trans_le lo
  have hd : (F.comap f ⊓ D).relIndex L ≤ D.index := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < L.index by rw [same];exact Nat.pos_of_ne_zero hF)
    rw [relIndex_mul_index le, same, Nat.mul_comm D.index]
    exact hi
  rw [← relIndex_comap]
  constructor
  · exact (refine A le hp.ne').1.trans
      (relIndex_inf_le.trans (Nat.mul_le_mul_left _ (relative D A hD)))
  calc
    _ ≤ (F.comap f ⊓ D).relIndex A := (refine A inf_le_left hp.ne').1
    _ ≤ _ := (refine A le hp.ne').2
    _ ≤ D.index * L.relIndex A := Nat.mul_le_mul_right _ hd
    _ = _ := Nat.mul_comm _ _

end LiftFiltration
#print axioms LiftFiltration.relative
#print axioms LiftFiltration.lift_step
#print axioms LiftFiltration.refine
#print axioms LiftFiltration.common_scale
