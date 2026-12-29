import BqLong
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters

private theorem perm_act_inv {Y : Type*} (a : Equiv.Perm Y) (x : Y) :
    a (a⁻¹ x) = x := a.apply_symm_apply x

private theorem perm_inv_act {Y : Type*} (a : Equiv.Perm Y) (x : Y) :
    a⁻¹ (a x) = x := a.symm_apply_apply x

namespace RegularTree
namespace Branch

variable {X : Type}

variable {H K G : Sg X} {n c : ℕ}

def tilt (a b : Aut X) := a*b*a⁻¹

theorem turn_mem {a b : Aut X} (ha : a ∈ K) (hb : b ∈ K) : tilt a b ∈ K :=
  stable_self K ha hb

@[simp] theorem tilt_one (a : Aut X) : tilt a 1 = 1 := by simp [tilt]

@[simp] theorem one_tilt (a : Aut X) : tilt 1 a = a := by simp [tilt]

theorem tilt_chain (a b x : Aut X) : tilt a (tilt b x) = tilt (a*b) x := by
  simp [tilt,mul_assoc]

theorem tilt_comm (a x y : Aut X) : ⁅tilt a x,tilt a y⁆ = tilt a ⁅x,y⁆ := by
  simp only [tilt,commutatorElement_def]
  group

theorem toggle {a b : Aut X} (ha : a ∈ H) :
    tilt a b ∈ ⁅H,H⁆ ↔ b ∈ ⁅H,H⁆ := by
  refine ⟨fun hb => ?_,fun hb => (stable_self H).derived ha hb⟩
  have h : tilt a⁻¹ (tilt a b) ∈ ⁅H,H⁆ :=
    (stable_self H).derived (H.inv_mem ha) hb
  simpa only [tilt_chain,inv_mul_cancel,one_tilt] using h

theorem turn_place (a b : Aut X) (v : List X) :
    tilt a (place v b) = place (act a v) (tilt (readSection a v) b) :=
  place_conj a v b

theorem place_turn (a b : Aut X) (v : List X) :
    place v (tilt a b) = tilt (place v a) (place v b) := by
  simp only [tilt,place_mul,place_inv]

theorem tilt_st {b : Aut X} (h : b ∈ level X n) (a : Aut X) : tilt a b ∈ level X n :=
  (level_normal n).conj_mem _ h a

theorem turn_section {b : Aut X} (h : b ∈ level X n) (a : Aut X)
    (v : Row X n) :
    readSection (tilt a b) (act a v.val) =
      tilt (readSection a v.val) (readSection b v.val) := by
  rw [tilt,read_mul,read_inv,act_inv,perm_inv_act,read_mul,h _ v.property.le]
  rfl

theorem turn_snapshot {b : Aut X} (h : b ∈ level X n) (a : Aut X) (v : Row X n)
    (e : readSection (tilt a b) v.val ≠ 1) :
    readSection b (act a⁻¹ v.val) ≠ 1 := by
  intro z
  apply e
  have p := turn_section h a (atRow a⁻¹ v)
  change readSection _ (act a (act a⁻¹ v.val)) = tilt _ (readSection b (act a⁻¹ v.val)) at p
  rw [z,tilt_one,act_inv,perm_act_inv] at p
  exact p

theorem section_inv {a : Aut X} (ha : a ∈ level X n) (v : Row X n) :
    readSection a⁻¹ v.val = (readSection a v.val)⁻¹ := by
  rw [read_inv,(level X n).inv_mem ha _ v.property.le]

theorem section_comm {a b : Aut X} (ha : a ∈ level X n) (hb : b ∈ level X n)
    (v : Row X n) :
    readSection ⁅a,b⁆ v.val = ⁅readSection a v.val,readSection b v.val⁆ := by
  rw [commutatorElement_def,read_mul,(level X n).inv_mem hb _ v.property.le,
    read_mul,(level X n).inv_mem ha _ v.property.le,read_mul,hb _ v.property.le,
    section_inv ha,section_inv hb,commutatorElement_def]

section
variable [Finite X]

theorem at_full {a b : Aut X} (ha : a ∈ level X n) (hb : b ∈ level X n)
    (e : ∀ v : Row X n, readSection a v.val = readSection b v.val) : a = b := by
  have f := congrArg (fun g : Row X n → Aut X => layer g) (funext e)
  rwa [layer_eq ha,layer_eq hb] at f

theorem at_single {a : Aut X} (ha : a ∈ level X n) (v : Row X n) (b : Aut X)
    (e : readSection a v.val = b)
    (f : ∀ u : Row X n, u ≠ v → readSection a u.val = 1) :
    a = place v.val b := by
  apply at_full ha (level_le v.property.ge (place_st _ _))
  intro u
  rw [row_place]
  by_cases z : u = v
  · rw [ite_eq_left z,z,e]
  · rw [ite_eq_right z,f _ z]

end

theorem comm_level {a b : Aut X} (ha : a ∈ level X n) (hb : b ∈ level X n) :
    ⁅a,b⁆ ∈ level X n :=
  der_le _ (Subgroup.commutator_mem_commutator ha hb)

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.turn_mem
#print axioms PatternCharacters.RegularTree.Branch.tilt_one
#print axioms PatternCharacters.RegularTree.Branch.one_tilt
#print axioms PatternCharacters.RegularTree.Branch.tilt_chain
#print axioms PatternCharacters.RegularTree.Branch.tilt_comm
#print axioms PatternCharacters.RegularTree.Branch.toggle
#print axioms PatternCharacters.RegularTree.Branch.turn_place
#print axioms PatternCharacters.RegularTree.Branch.place_turn
#print axioms PatternCharacters.RegularTree.Branch.tilt_st
#print axioms PatternCharacters.RegularTree.Branch.turn_section
#print axioms PatternCharacters.RegularTree.Branch.turn_snapshot
#print axioms PatternCharacters.RegularTree.Branch.section_inv
#print axioms PatternCharacters.RegularTree.Branch.section_comm
#print axioms PatternCharacters.RegularTree.Branch.at_full
#print axioms PatternCharacters.RegularTree.Branch.at_single
#print axioms PatternCharacters.RegularTree.Branch.comm_level
