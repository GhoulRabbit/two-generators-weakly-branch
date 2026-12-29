import BqView
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch

variable {X : Type}

variable {G H K N : Sg X} {c n m t : ℕ}

def privateKernel (K N : Sg X) (v : List X) := K ⊓ N.comap (putAt v)

def project (K N : Sg X) {n : ℕ} (v : Row X n) (h : N ≤ level X n) : Sg X where
  carrier := {x | x ∈ K ∧ ∃ a ∈ N, readSection a v.val = x}
  one_mem' := ⟨K.one_mem,1,N.one_mem,read_one _⟩
  mul_mem' := by
    rintro x y ⟨hx,a,ha,rfl⟩ ⟨hy,b,hb,rfl⟩
    exact ⟨K.mul_mem hx hy,a*b,N.mul_mem ha hb,by rw [read_mul,h hb _ v.property.le]⟩
  inv_mem' := by
    rintro x ⟨hx,a,ha,rfl⟩
    exact ⟨K.inv_mem hx,a⁻¹,N.inv_mem ha,by rw [read_inv,h (N.inv_mem ha) _ v.property.le]⟩

theorem private_card (K N : Sg X) (v : List X) :
    (privateKernel K N v).relIndex K = N.relIndex (arm K v) := by
  rw [privateKernel,Subgroup.inf_relIndex_left,Subgroup.relIndex_comap,arm]

theorem private_le (v : Row X n) (h : N ≤ level X n) :
    privateKernel K N v.val ≤ project K N v h := by
  rintro x ⟨hx,e⟩
  exact ⟨hx,place v.val x,e,place_sec _ _⟩

theorem project_le (v : Row X n) (h : N ≤ level X n) : project K N v h ≤ K :=
  fun _ e => e.1

theorem project_level (v : Row X n) (h : N ≤ level X n) (u : N ≤ level X (n+m)) :
    project K N v h ≤ level X m := by
  rintro x ⟨_,a,ha,rfl⟩
  exact (level_add.mp (u ha)).2 v

theorem place_level {v : List X} (hv : v.length = n)
    {x : Aut X} (p : x ∈ level X m) : place v x ∈ level X (n+m) := by
  intro w hw
  by_cases e : v <+: w
  · obtain ⟨z,rfl⟩ := e
    rw [List.length_append,hv] at hw
    rw [place_on,p z (by omega)]
  · exact place_off _ e

theorem private_low (T : System G K c) (v : Row X n)
    (p : G ⊓ level X (n+t) ≤ N) : K ⊓ level X t ≤ privateKernel K N v.val := by
  rintro x ⟨hx,e⟩
  exact ⟨hx,p ⟨T.sub (T.localize v.val hx),place_level v.property e⟩⟩

theorem project_comm (T : System G K c) (R : Kernel G N)
    (v : Row X n) (h : N ≤ level X n) {x g : Aut X}
    (hx : x ∈ project K N v h) (hg : g ∈ K) :
    ⁅x,g⁆ ∈ privateKernel K N v.val := by
  obtain ⟨e,a,ha,rfl⟩ := hx
  refine ⟨der_le K (Subgroup.commutator_mem_commutator e hg),?_⟩
  have f := R.comm ha (T.sub (T.localize v.val hg))
  rw [commutatorElement_def,place_conj,h ha _ v.property.le] at f
  change place v.val _ ∈ N
  rw [commutatorElement_def,place_mul,place_inv]
  exact f

theorem project_diff (T : System G K c) (R : Kernel G N)
    (v : Row X n) (h : N ≤ level X n) {x g : Aut X}
    (hx : x ∈ project K N v h) (hg : g ∈ K) :
    x⁻¹ * (g * x * g⁻¹) ∈ privateKernel K N v.val := by
  have e := project_comm T R v h ((project K N v h).inv_mem hx) hg
  simpa only [commutatorElement_def,inv_inv,mul_assoc] using e

variable [Finite X]

theorem project_fin (T : System G K c) (R : Kernel G N)
    (v : Row X n) (h : N ≤ level X n) : (project K N v h).relIndex K ≠ 0 := by
  intro e
  have q := Subgroup.relIndex_eq_zero_of_le_left (private_le v h) e
  rw [private_card] at q
  exact R.fin ((T.arm_in _).trans T.sub) q

theorem project_lo {D : Sg X} (T : System G K c) (R : Kernel G N)
    (v : Row X n) (h : N ≤ level X n) (hd : D ≤ K) :
    (privateKernel K N v.val).relIndex (project K N v h) ≠ 0 ∧
    (project K N v h).relIndex D ≠ 0 := by
  refine ⟨finite_sub (project_le v h) ?_,finite_sub hd (project_fin T R v h)⟩
  rw [private_card]
  exact R.fin ((T.arm_in _).trans T.sub)

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.private_card
#print axioms PatternCharacters.RegularTree.Branch.private_le
#print axioms PatternCharacters.RegularTree.Branch.project_le
#print axioms PatternCharacters.RegularTree.Branch.project_level
#print axioms PatternCharacters.RegularTree.Branch.place_level
#print axioms PatternCharacters.RegularTree.Branch.private_low
#print axioms PatternCharacters.RegularTree.Branch.project_comm
#print axioms PatternCharacters.RegularTree.Branch.project_diff
#print axioms PatternCharacters.RegularTree.Branch.project_fin
#print axioms PatternCharacters.RegularTree.Branch.project_lo
