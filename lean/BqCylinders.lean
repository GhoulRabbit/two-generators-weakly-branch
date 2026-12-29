import BqCodes
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch

variable {X : Type}

variable {G K H : Sg X} {d a n m l : ℕ}

theorem prefix_pass {x y z : List X} (e : x <+: y ++ z) (u : x.length ≤ y.length) :
    x <+: y := by
  rw [List.prefix_iff_eq_take] at e ⊢
  rwa [List.take_append_of_le_length u] at e

def lastLeaf (k : Key X d) {a n : ℕ} (ha : a ≤ n)
    (x : Row X (n-a)) : Row X n :=
  ⟨List.replicate a k.zero ++ x.val,by
    rw [List.length_append,List.length_replicate,x.property,Nat.add_sub_of_le ha]⟩

theorem last_inj (k : Key X d) (ha : a ≤ n) : Function.Injective (lastLeaf k ha) :=
  fun _ _ e => Subtype.ext (List.append_cancel_left
    (as := List.replicate a k.zero) (congrArg Subtype.val e))

def highSet (k : Key X d) (b : Digits d) (ha : a ≤ n) :=
  Set.range (leaf k b ha) ∪ Set.range (lastLeaf k ha)

theorem covered (k : Key X d) (b : Digits d) (ha : a ≤ n) (v : Row X n)
    (w : List X) (i : Choices b) (e : route k b i <+: v.val ++ w) :
    v ∈ highSet k b ha := by
  by_cases t : i.1 < a
  · left
    have l := prefix_pass e (by rw [route_len,v.property];omega)
    obtain ⟨z,hz⟩ := l
    have q := v.property
    rw [← hz,List.length_append,route_len] at q
    refine ⟨⟨⟨i.1,t⟩,i.2,⟨z,?_⟩⟩,Subtype.ext hz⟩
    dsimp only
    omega
  · right
    have u : List.replicate a k.zero <+: route k b i := by
      unfold route
      have e' : List.replicate i.1 k.zero =
          List.replicate a k.zero ++ List.replicate (i.1-a) k.zero := by
        rw [List.replicate_append_replicate,Nat.add_sub_of_le (by omega)]
      rw [e',List.append_assoc]
      exact List.prefix_append _ _
    have p := prefix_pass (u.trans e) (by rwa [List.length_replicate,v.property])
    obtain ⟨z,hz⟩ := p
    have q := v.property
    rw [← hz,List.length_append,List.length_replicate] at q
    exact ⟨⟨z,by omega⟩,Subtype.ext hz⟩

theorem high_support (k : Key X d) (b : Digits d) (ha : a ≤ n)
    (e : Local (route k b) H) : Supports (highSet k b ha) H :=
  fun x hx v hv w => e x hx _ (fun i p => hv (covered k b ha v w i p))

def scale (d m l : ℕ) := 1 + m + l*d

theorem depth_control (b : Digits d) (h : scale d m l * (a+1) ≤ n)
    (i : Choices b) (e : i.1 < a) :
    i.1 + 1 + (m + l * (address b i + 1)) ≤ n := by
  have q := Nat.mul_le_mul_left l ((addr_bound b i).trans_le
    (Nat.mul_le_mul_left d (show i.1 + 1 ≤ a+1 from by omega)))
  rw [← mul_assoc] at q
  change l * (address b i + 1) ≤ _ at q
  have w : m ≤ m * (a+1) := by rw [Nat.mul_succ];omega
  rw [scale,add_mul,add_mul,one_mul] at h
  omega

theorem low_contains (k : Key X d) (b : Digits d) (ha : a ≤ n)
    (h : scale d m l * (a+1) ≤ n)
    (e : Fills (route k b) (address b) m l K H) :
    Includes (Set.range (leaf k b ha)) (hull ⁅K,K⁆) (hull ⁅H,H⁆) := by
  rintro _ ⟨P,rfl⟩ x hx
  refine e (branchId b P) P.2.2.val ?_ x hx
  have q := depth_control b h (branchId b P) P.1.isLt
  rw [P.2.2.property]
  dsimp only [branchId] at q ⊢
  omega

theorem high_card [Finite X] (k : Key X d) (b : Digits d) (ha : a ≤ n) :
    Nat.card (highSet k b ha) ≤ (b.size a + 1) * d^(n-a) := by
  have e (s : Set (Row X n)) : s.ncard = Nat.card s := by
    rw [Set.ncard_eq_toFinset_card s (Set.toFinite s),
      Nat.card_eq_card_finite_toFinset (Set.toFinite s)]
  have h := Set.ncard_union_le (Set.range (leaf k b ha)) (Set.range (lastLeaf k ha))
  simp only [e,leaf_card k b ha,Nat.card_range_of_injective (last_inj _ _),
    row_card,show Nat.card X = d by rw [Nat.card_congr k.val.symm,fin_count]] at h
  rw [add_mul,one_mul]
  exact h

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.prefix_pass
#print axioms PatternCharacters.RegularTree.Branch.last_inj
#print axioms PatternCharacters.RegularTree.Branch.covered
#print axioms PatternCharacters.RegularTree.Branch.high_support
#print axioms PatternCharacters.RegularTree.Branch.depth_control
#print axioms PatternCharacters.RegularTree.Branch.low_contains
#print axioms PatternCharacters.RegularTree.Branch.high_card
