import BqDigits
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters
namespace RegularTree
namespace Branch

variable {X : Type}

variable {d a n : ℕ}

structure Key (X : Type) (d : ℕ) where
  val : Fin d ≃ X
  pos : 0 < d

def Key.zero (k : Key X d) := k.val ⟨0,k.pos⟩

def Key.mark (k : Key X d) (b : Digits d) (i : Choices b) :=
  k.val ⟨i.2.val + 1,lt_of_le_of_lt i.2.isLt (b.low i.1)⟩

theorem Key.mark_ne (k : Key X d) (b : Digits d) (i : Choices b) :
    k.mark b i ≠ k.zero := by
  intro e
  have h : i.2.val+1 = 0 := congrArg Fin.val (k.val.injective e)
  omega

def route (k : Key X d) (b : Digits d) (i : Choices b) :=
  List.replicate i.1 k.zero ++ [k.mark b i]

@[simp] theorem route_len (k : Key X d) (b : Digits d) (i : Choices b) :
    (route k b i).length = i.1 + 1 := by simp [route]

theorem route_first (k : Key X d) (b : Digits d) (i j : Choices b)
    (u v : List X) (e : route k b i ++ u = route k b j ++ v) : j.1 ≤ i.1 := by
  by_contra! lt
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt lt)
  rw [route,route,show j.1 = i.1 + (t+1) by omega,List.replicate_add,
    List.replicate_succ,List.append_assoc,List.append_assoc,List.append_assoc] at e
  have z : k.mark b i :: u = k.zero :: (List.replicate t k.zero ++ ([k.mark b j] ++ v)) :=
    List.append_cancel_left e
  exact k.mark_ne b i (List.cons.inj z).1

theorem route_unique (k : Key X d) (b : Digits d) {i j : Choices b} {u v : List X}
    (e : route k b i ++ u = route k b j ++ v) : i = j := by
  have q := Nat.le_antisymm (route_first k b j i v u e.symm) (route_first k b i j u v e)
  apply addr_inj b
  rw [route,route,q,List.append_assoc,List.append_assoc] at e
  have h : k.mark b i :: u = k.mark b j :: v := List.append_cancel_left e
  have r : i.2.val + 1 = j.2.val + 1 := congrArg Fin.val (k.val.injective (List.cons.inj h).1)
  exact congrArg₂ Nat.add (congrArg (d * ·) q) (Nat.succ.inj r)

theorem routes (k : Key X d) (b : Digits d) : Antichain (route k b) := by
  have q (i j : Choices b) (e : route k b i <+: route k b j) : i = j := by
    obtain ⟨v,h⟩ := e
    exact route_unique k b (v := []) (h.trans (List.append_nil _).symm)
  exact fun i j h => ⟨fun e => h (q i j e),fun e => h (q j i e).symm⟩

abbrev Parts (X : Type) {d : ℕ} (b : Digits d) (a n : ℕ) :=
  (j : Fin a) × (Fin (b.digit j.val) × Row X (n-(j.val+1)))

def branchId (b : Digits d) (P : Parts X b a n) : Choices b :=
  ⟨P.1.val,P.2.1⟩

def leaf (k : Key X d) (b : Digits d) {a n : ℕ} (ha : a ≤ n)
    (P : Parts X b a n) : Row X n :=
  ⟨route k b (branchId b P) ++ P.2.2.val,by
    rw [List.length_append,route_len,P.2.2.property]
    dsimp only [branchId]
    omega⟩

theorem leaf_inj (k : Key X d) (b : Digits d) (ha : a ≤ n) :
    Function.Injective (leaf k b ha) := by
  rintro ⟨i,u,x⟩ ⟨j,v,y⟩ e
  have e' := congrArg Subtype.val e
  have q := route_unique k b (i := ⟨i.val,u⟩) (j := ⟨j.val,v⟩) (u := x.val) (v := y.val) e'
  have h : i = j := Fin.ext (congrArg Sigma.fst q)
  subst j
  have l : u = v := Fin.ext (congrArg (fun x : Choices b => x.2.val) q)
  subst v
  have eq : x = y := Subtype.ext (List.append_cancel_left (as := route k b ⟨i.val,u⟩) e')
  rw [eq]

theorem digit_sum (b : Digits d) (ha : a ≤ n) :
    (∑ j ∈ Finset.range a, b.digit j * d^(n-(j+1))) = b.size a * d^(n-a) := by
  induction a with
  | zero => simp [b.zero]
  | succ a ih =>
    rw [Finset.sum_range_succ,ih (by omega),b.step,add_mul,mul_assoc (b.size a) d,
      ← pow_succ',show n - (a+1)+1 = n-a by omega]

theorem fin_count (i : ℕ) : Nat.card (Fin i) = i := by simp [Nat.card_eq_fintype_card]

theorem leaf_card [Finite X] (k : Key X d) (b : Digits d) (ha : a ≤ n) :
    Nat.card (Set.range (leaf k b ha)) = b.size a * d^(n-a) := by
  have x : Nat.card X = d := by rw [Nat.card_congr k.val.symm,fin_count]
  rw [Nat.card_range_of_injective (leaf_inj _ _ _),Nat.card_sigma,← digit_sum b ha]
  simp only [Nat.card_prod,fin_count,row_card,x]
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  rw [dite_eq_left (Finset.mem_range.mp hj)]

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.Key.mark_ne
#print axioms PatternCharacters.RegularTree.Branch.route_len
#print axioms PatternCharacters.RegularTree.Branch.route_first
#print axioms PatternCharacters.RegularTree.Branch.route_unique
#print axioms PatternCharacters.RegularTree.Branch.routes
#print axioms PatternCharacters.RegularTree.Branch.leaf_inj
#print axioms PatternCharacters.RegularTree.Branch.digit_sum
#print axioms PatternCharacters.RegularTree.Branch.fin_count
#print axioms PatternCharacters.RegularTree.Branch.leaf_card
