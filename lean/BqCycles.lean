import BqPeriod
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters

private theorem perm_act_inv {Y : Type*} (a : Equiv.Perm Y) (x : Y) :
    a (a⁻¹ x) = x := a.apply_symm_apply x

namespace RegularTree
namespace Branch

variable {X : Type}

variable {G K : Sg X} {c n l : ℕ}

def Spans (a : Aut X) (s : Finset (Row X n)) : Prop :=
  ∀ w : Row X n, ∃ v ∈ s, ∃ j : ℕ, act (a^j) v.val = w.val

theorem trim {a : Aut X} {s : Finset (Row X n)} (h : Spans a s) :
    ∃ t : Finset (Row X n), Spans a t ∧ t.card ≤ s.card ∧
      ∀ v ∈ t, ∀ i, 0 < i → i < period a v.val → atRow (a^i) v ∉ t := by
  have z : ∃ m, ∃ t : Finset (Row X n), Spans a t ∧ t.card = m :=
    ⟨_,s,h,rfl⟩
  obtain ⟨t,ht,hc⟩ := Nat.find_spec z
  refine ⟨t,ht,hc.le.trans (Nat.find_min' z ⟨s,h,rfl⟩),?_⟩
  intro v hv i hi li hw
  let w := atRow (a^i) v
  have ne : v ≠ w := by
    intro e
    have d := (returns a v.val i).mp (congrArg Subtype.val e.symm)
    exact Nat.not_le.mpr li (Nat.le_of_dvd hi d)
  apply Nat.find_min z (m := (t.erase w).card)
  · rw [← hc]
    exact Finset.card_erase_lt_of_mem hw
  refine ⟨t.erase w,?_,rfl⟩
  intro u
  obtain ⟨y,hy,j,hj⟩ := ht u
  by_cases e : y = w
  · subst y
    refine ⟨v,Finset.mem_erase.mpr ⟨ne,hv⟩,j+i,?_⟩
    rw [pow_add,act_mul]
    exact hj
  · exact ⟨y,Finset.mem_erase.mpr ⟨e,hy⟩,j,hj⟩

theorem skip_child (a : Aut X) (v : Row X n) (u w : Row X l)
    (r : ℕ) (hr : act (a^r) v.val = v.val)
    (hm : act (a^r) (v.val ++ u.val) ≠ v.val ++ u.val) :
    ∃ z : Row X l, z ≠ u ∧ ∃ j : ℕ, act (a^j) (v.val ++ z.val) = v.val ++ w.val := by
  by_cases h : w = u
  · subst w
    let f := readSection (a^r) v.val
    let z := atRow f⁻¹ u
    have e : act (a^r) (v.val ++ z.val) = v.val ++ u.val := by
      rw [below_act,hr]
      change v.val ++ act f (act f⁻¹ u.val) = _
      rw [act_inv,perm_act_inv]
    exact ⟨z,fun q => hm (q ▸ e),r,e⟩
  · exact ⟨w,h,0,by simp⟩

variable [Finite X]

theorem shrink (T : System G K c) {u : Row X l} {b : Aut X} (hb : b ∈ K)
    (moved : act b u.val ≠ u.val) {a : Aut X} (ha : a ∈ K)
    {s : Finset (Row X n)} (hs : Spans a s) :
    ∃ g ∈ K, ∃ t : Finset (Row X (n+l)), Spans g t ∧
      t.card ≤ s.card * (Nat.card X ^ l - 1) := by
  let := Fintype.ofFinite (Row X l)
  obtain ⟨r,hr,rc,ri⟩ := trim hs
  choose z hz he using (fun v : Row X n => return_choice u moved a v.val)
  let f := fun v => if v ∈ r then z v else (1 : Aut X)
  have hf (v) : f v ∈ K := by
    by_cases e : v ∈ r
    · rw [show f v = z v from ite_eq_left e]
      rcases hz v with e|e <;> rw [e]
      · exact K.one_mem
      · exact hb
    · rw [show f v = 1 from ite_eq_right e]
      exact K.one_mem
  let g := a * layer f
  have hg : g ∈ K := K.mul_mem ha (T.patch_in Antichain.row hf)
  have ag : Agreement n a g := by
    show a⁻¹ * (a * layer f) ∈ level X n
    rw [inv_mul_cancel_left]
    exact layer_le _
  have move (v : Row X n) (hv : v ∈ r) :
      act (g^period a v.val) (v.val ++ u.val) ≠ v.val ++ u.val := by
    have e (i : ℕ) (hi : 0 < i) (li : i < period a v.val) :
        f (atRow (a^i) v) = 1 := ite_eq_right (ri _ hv _ hi li)
    dsimp only [g]
    rw [twist_loop a f e,show f v = z v from ite_eq_left hv]
    exact he v
  let p := r ×ˢ (Finset.univ.erase u)
  let t := p.image (fun q => join q.1 q.2)
  refine ⟨g,hg,t,?_,?_⟩
  · intro w
    obtain ⟨x,y,rfl⟩ := split w
    obtain ⟨v,hv,j,hj⟩ := hr x
    have eq : act (g^j) v.val = x.val := (eq_level (agree_pow ag j) _ v.property.le).symm.trans hj
    let q := readSection (g^j) v.val
    obtain ⟨z,ne,i,hi⟩ := skip_child g v u (atRow q⁻¹ y) _
      ((eq_level (agree_pow ag (period a v.val)) _ v.property.le).symm.trans
        (home a v.val)) (move _ hv)
    refine ⟨join v z,Finset.mem_image.mpr ⟨(v,z),Finset.mem_product.mpr
      ⟨hv,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩⟩,rfl⟩,j+i,?_⟩
    change act (g^(j+i)) (v.val ++ z.val) = x.val ++ y.val
    rw [pow_add,act_mul,hi,below_act,eq]
    change x.val ++ act q (act q⁻¹ y.val) = _
    rw [act_inv,perm_act_inv]
  · have e : p.card = r.card * (Nat.card X ^ l - 1) := by
      dsimp only [p]
      rw [Finset.card_product,Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ,← Nat.card_eq_fintype_card,row_card]
    exact Finset.card_image_le.trans (e.le.trans (Nat.mul_le_mul_right _ rc))

theorem cover_blocks (T : System G K c) {u : Row X l} {b : Aut X} (hb : b ∈ K)
    (moved : act b u.val ≠ u.val) (a j : ℕ) :
    ∃ g ∈ K, ∃ s : Finset (Row X (a+l*j)), Spans g s ∧
      s.card ≤ Nat.card X ^ a * (Nat.card X ^ l - 1)^j := by
  induction j with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,pow_zero,mul_one]
    let := Fintype.ofFinite (Row X a)
    refine ⟨1,K.one_mem,Finset.univ,fun v => ⟨v,Finset.mem_univ _,0,by simp⟩,?_⟩
    rw [Finset.card_univ,← Nat.card_eq_fintype_card,row_card]
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,pow_succ,← mul_assoc]
    obtain ⟨g,hg,s,hs,e⟩ := ih
    obtain ⟨v,hv,t,ht,hc⟩ := shrink T hb moved hg hs
    exact ⟨v,hv,t,ht,hc.trans (Nat.mul_le_mul_right _ e)⟩

def cycles (d l n : ℕ) := d ^ (n%l) * (d^l-1)^(n/l)

/-- Deterministic cycle bound, with one omitted suffix per old orbit. -/
theorem cover (T : System G K c) {u : Row X l} {b : Aut X} (hb : b ∈ K)
    (moved : act b u.val ≠ u.val) (m : ℕ) :
    ∃ g ∈ K, ∃ s : Finset (Row X m), Spans g s ∧
      s.card ≤ cycles (Nat.card X) l m := by
  have h := cover_blocks T hb moved (m%l) (m/l)
  rw [Nat.mod_add_div] at h
  exact h

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.trim
#print axioms PatternCharacters.RegularTree.Branch.skip_child
#print axioms PatternCharacters.RegularTree.Branch.shrink
#print axioms PatternCharacters.RegularTree.Branch.cover_blocks
#print axioms PatternCharacters.RegularTree.Branch.cover
