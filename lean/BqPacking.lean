import BqRecord
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters
namespace RegularTree
namespace Branch

variable {X : Type}

variable {G H D K N : Sg X} {c n m t : ℕ}

/-- Condition on pieces of an arbitrary level. Vertices of s need
    not be a union of blocks or a union of orbits. -/
def Supports (s : Set (Row X n)) (H : Sg X) : Prop :=
  ∀ a ∈ H, ∀ v : Row X n, v ∉ s → ∀ w, act a (v.val ++ w) = v.val ++ w

def Includes (s : Set (Row X n)) (D H : Sg X) : Prop :=
  ∀ v ∈ s, ∀ x ∈ D, place v.val x ∈ H

theorem Supports.trivial : Supports (Set.univ : Set (Row X n)) H :=
  fun _ _ _ e => False.elim (e (Set.mem_univ _))

theorem Supports.sec {s : Set (Row X n)} (p : Supports s H) {a : Aut X}
    (ha : a ∈ H) (v : Row X n) (hv : v ∉ s) : readSection a v.val = 1 := by
  have e : act a v.val = v.val := by simpa using p _ ha v hv []
  apply ext_tree
  intro w
  have r := p _ ha v hv w
  rw [below_act,e] at r
  exact List.append_cancel_left r

variable [Finite X]

omit [Finite X] in
theorem depth_eq (T : System G K c) (h : H ≤ G) {a : Aut X}
    (ha : a ∈ level X (n+c) ⊓ H) (v : Row X n) : readSection a v.val ∈ K :=
  T.deep ⟨T.read (h ha.2) _,(level_add.mp ha.1).2 v⟩

theorem restricted_code (T : System G K c) (R : Kernel G N) (h : H ≤ G)
    {s : Set (Row X n)} (p : Supports s H) (w : Row X n) :
    N.relindex (level X (n+c) ⊓ H) ≤ N.relindex (arm K w.val) ^ Nat.card s := by
  letI := Fintype.ofFinite s
  let L := level X (n+c) ⊓ H
  let Q := fun v : s => privateKernel K N v.val.val
  haveI (v : s) : Finite (View (Q v) K) := by
    apply Nat.finite_of_card_ne_zero
    rw [view_card,show Q v = privateKernel K N _ from rfl,private_card]
    exact R.fin ((T.arm_in _).trans T.sub)
  let encode := fun (x : View N L) (v : s) =>
    view (Q v) (H := K) ⟨_,depth_eq T h (sample_in x) v.val⟩
  have e : N.relindex L ≤ Nat.card ((v : s) → View (Q v) K) := by
    apply code_bound encode
    intro x y e
    have x0 := (sample_in x).1
    have y0 := (sample_in y).1
    have x1 := (level_add.mp x0).1
    have y1 := (level_add.mp y0).1
    apply level_in ((level X n).mul_mem ((level X n).inv_mem x1) y1)
    intro v
    rw [read_mul,read_inv,y1 _ v.property.le, (level X n).inv_mem x1 _ v.property.le]
    by_cases hv : v ∈ s
    · exact (view_eq.mp (congrFun e ⟨v,hv⟩)).2
    · rw [p.sec (sample_in x).2 v hv,p.sec (sample_in y).2 v hv,inv_one,one_mul,place_one]
      exact N.one_mem
  refine e.trans (le_of_eq ?_)
  rw [Nat.card_pi]
  have eq (v : s) : Nat.card (View (Q v) K) = N.relindex (arm K w.val) :=
    (private_card _ _ _).trans (arm_equal T R v.val w)
  simp only [eq,Finset.prod_const,Finset.card_univ,Nat.card_eq_fintype_card (α := s)]

theorem upper_code (T : System G K c) (R : Kernel G N) (h : H ≤ G)
    {s : Set (Row X n)} (p : Supports s H) (w : Row X n) :
    N.relindex H ≤ (N.relindex (arm K w.val)) ^ Nat.card s * (level X (n+c)).index :=
  (index_cut (R.fin h) (cut_fin (n+c) H)).trans
    (Nat.mul_le_mul (restricted_code T R h p w) (index_bound _ _))

omit [Finite X] in
theorem subset_apart (s : Set (Row X n)) :
    Antichain (fun v : s => v.val.val) :=
  fun _ _ h => apart_row (fun e => h (Subtype.ext e))

theorem private_packing (R : Kernel G N)
    (h : H ≤ G) (d : D ≤ K) {s : Set (Row X n)} (p : Includes s D H)
    (cut : N ≤ level X n) :
    Nat.card ((v : s) → View (project K N v.val cut) D) ≤ N.relindex H := by
  let I := (v : s) → View (project K N v.val cut) D
  let a := fun (z : I) (v : s) => sample (z v)
  have e (z : I) : patch (subset_apart s) (a z) ∈ H :=
    patch_finite _ _ (fun v => p v.val v.property _ (sample_in _))
  let f := fun z : I => view N (H := H) ⟨_,e z⟩
  haveI := R.views h
  apply Nat.card_le_card_of_injective f
  intro x y xy
  have u : patch (subset_apart s) ((a x)⁻¹ * a y) ∈ N := by
    rw [map_mul,map_inv]
    exact view_eq.mp xy
  funext v
  apply sample_eq
  exact ⟨K.mul_mem (K.inv_mem (d (sample_in _))) (d (sample_in _)),_,u,
    patch_at (subset_apart s) _ v⟩

theorem private_inequality (T : System G K c) (R : Kernel G N) (d : D ≤ K)
    (fd : D.relindex K ≠ 0) (cut : N ≤ level X n)
    (v w : Row X n) {p : ℕ}
    (a : (privateKernel K N v.val).relindex (project K N v cut) ≤ p) :
    N.relindex (arm K w.val) ≤ (project K N v cut).relindex D * (D.relindex K * p) := by
  let P := project K N v cut
  have j := index_cut (M := D) (project_fin T R v cut) fd
  rw [inf_of_le_left d] at j
  rw [arm_equal T R w v,← private_card,← Subgroup.relindex_mul_relindex _ P K
    (private_le v cut) (project_le v cut),mul_comm,← mul_assoc]
  exact Nat.mul_le_mul j a

theorem lower_code (T : System G K c) (R : Kernel G N)
    (h : H ≤ G) (d : D ≤ K) (fd : D.relindex K ≠ 0)
    {s : Set (Row X n)} (p : Includes s D H)
    (cut : N ≤ level X n) (w : Row X n) {b : ℕ}
    (a : ∀ v : Row X n,
      (privateKernel K N v.val).relindex (project K N v cut) ≤ b) :
    N.relindex (arm K w.val) ^ Nat.card s ≤
      N.relindex H * (D.relindex K * b) ^ Nat.card s := by
  letI := Fintype.ofFinite s
  let P := fun v : s => project K N v.val cut
  have j := private_packing R h d p cut
  have q : (∏ v : s, (P v).relindex D) ≤ N.relindex H := by
    rw [Nat.card_pi] at j
    exact j
  have u := Finset.prod_le_prod (s := Finset.univ)
    (fun (_ : s) _ => Nat.zero_le _) (fun (v : s) _ =>
      private_inequality T R d fd cut v.val w (a v.val))
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_const,Finset.card_univ] at u
  rw [Nat.card_eq_fintype_card]
  exact u.trans (Nat.mul_le_mul_right _ q)

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.Supports.trivial
#print axioms PatternCharacters.RegularTree.Branch.Supports.sec
#print axioms PatternCharacters.RegularTree.Branch.depth_eq
#print axioms PatternCharacters.RegularTree.Branch.restricted_code
#print axioms PatternCharacters.RegularTree.Branch.upper_code
#print axioms PatternCharacters.RegularTree.Branch.subset_apart
#print axioms PatternCharacters.RegularTree.Branch.private_packing
#print axioms PatternCharacters.RegularTree.Branch.private_inequality
#print axioms PatternCharacters.RegularTree.Branch.lower_code
