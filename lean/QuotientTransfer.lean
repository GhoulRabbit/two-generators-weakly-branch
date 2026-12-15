import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.Choose

/-! Transfer of a missing-index bound from one level to a quotient. -/
namespace QuotientTransfer

variable {G Q : Type*} [Group G] [Group Q]

/-- The two classes of elements may overlap after projection. -/
theorem product_bound [Finite Q] (W X Y : Subgroup G) (f : G →* Q)
    (split : ∀ z ∈ W, ∃ a ∈ X, ∃ b ∈ Y, a*b=z) :
    Nat.card (W.map f) ≤ Nat.card (X.map f) * Nat.card (Y.map f) := by
  have lift (z : W.map f) :
      ∃ a : X.map f, ∃ b : Y.map f, (a:Q)*(b:Q) = (z:Q) := by
    obtain ⟨w,hw,eq⟩ := z.property
    obtain ⟨a,ha,b,hb,hab⟩ := split w hw
    exact ⟨⟨f a, a, ha, rfl⟩, ⟨f b, b, hb, rfl⟩,
      by change f a * f b = _; rw [← map_mul, hab, eq]⟩
  choose a b ab using lift
  let j (z : W.map f) := (a z,b z)
  have inj : Function.Injective j := by
    intro x y e
    have h : a x = a y ∧ b x = b y := Prod.mk.inj e
    exact Subtype.ext ((ab x).symm.trans (by rw [h.1,h.2,ab y]))
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective j inj

/-- The loss under a surjection is bounded by the original subgroup index. -/
theorem index_loss [Finite G] (W : Subgroup G) {f : G →* Q}
    (onto : Function.Surjective f) : (W.map f).index ≤ W.index :=
  Nat.le_of_dvd (by rw [Subgroup.index_eq_card]; exact Nat.card_pos)
    (W.index_map_dvd onto)

/-- A small upper bound for the complementary part gives a lower bound
for the selected part, without lifting individual elements to disjoint quotients. -/
theorem complementary [Finite G] [Finite Q] (W X Y : Subgroup G)
    {f : G →* Q} (onto : Function.Surjective f)
    (split : ∀ z ∈ W, ∃ a ∈ X, ∃ b ∈ Y, a*b=z) :
    Nat.card Q ≤ W.index * (Nat.card (X.map f) * Nat.card (Y.map f)) := by
  calc
    Nat.card Q = (W.map f).index * Nat.card (W.map f) := (W.map f).index_mul_card.symm
    _ ≤ _ := Nat.mul_le_mul (index_loss W onto) (product_bound W X Y f split)

end QuotientTransfer
#print axioms QuotientTransfer.product_bound
#print axioms QuotientTransfer.index_loss
#print axioms QuotientTransfer.complementary
