import BqCopy
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters

private theorem perm_act_inv {Y : Type*} (a : Equiv.Perm Y) (x : Y) :
    a (a⁻¹ x) = x := a.apply_symm_apply x

namespace RegularTree
namespace Branch

variable {X : Type}

abbrev Sg (X : Type) := Subgroup (Aut X)

theorem der_le (H : Sg X) : ⁅H,H⁆ ≤ H := by
  rw [← Subgroup.map_subtype_commutator]
  exact Subgroup.map_subtype_le _

def Stable (G K : Sg X) : Prop :=
  ∀ ⦃g⦄, g ∈ G → ∀ ⦃a⦄, a ∈ K → g * a * g⁻¹ ∈ K

theorem stable_self (K : Sg X) : Stable K K :=
  fun _ hg _ ha => K.mul_mem (K.mul_mem hg ha) (K.inv_mem hg)

theorem Stable.derived {G K : Sg X} (b : Stable G K) :
    Stable G ⁅K,K⁆ := by
  intro g hg a ha
  let f := (MulAut.conj g).toMonoidHom
  have m : K.map f ≤ K := by
    rintro _ ⟨x,hx,rfl⟩
    exact b hg hx
  have d : (⁅K,K⁆ : Sg X).map f ≤ ⁅K,K⁆ := by
    rw [Subgroup.map_commutator]
    exact Subgroup.commutator_mono m m
  exact d ⟨a,ha,rfl⟩

def Agreement (n : ℕ) (a b : Aut X) : Prop := a⁻¹ * b ∈ level X n

theorem agreement_iff {n : ℕ} {a b : Aut X} :
    Agreement n a b ↔ ∀ v : List X, v.length ≤ n → act a v = act b v :=
  ⟨eq_level,ext_level⟩

theorem Agreement.mul {n : ℕ} {a b c d : Aut X}
    (u : Agreement n a b) (v : Agreement n c d) : Agreement n (a*c) (b*d) := by
  apply ext_level
  intro w hw
  rw [act_mul,act_mul,eq_level v _ hw,eq_level u _ ((length_preserved d w).le.trans hw)]

theorem Agreement.inv {n : ℕ} {a b : Aut X}
    (u : Agreement n a b) : Agreement n a⁻¹ b⁻¹ := by
  apply ext_level
  intro w hw
  rw [act_inv,Equiv.Perm.inv_eq_iff_eq,eq_level u _ ((length_preserved b⁻¹ w).le.trans hw),
    act_inv,perm_act_inv]

theorem Agreement.symm {n : ℕ} {a b : Aut X}
    (u : Agreement n a b) : Agreement n b a :=
  ext_level fun v hv => (eq_level u v hv).symm

theorem Agreement.trans {n : ℕ} {a b c : Aut X}
    (u : Agreement n a b) (v : Agreement n b c) : Agreement n a c :=
  ext_level fun w hw => (eq_level u w hw).trans (eq_level v w hw)

theorem same (n : ℕ) (a : Aut X) : Agreement n a a :=
  ext_level fun _ _ => rfl

def hull (H : Sg X) : Sg X where
  carrier := {a | ∀ n, ∃ b ∈ H, Agreement n b a}
  one_mem' := fun n => ⟨1,H.one_mem,same n _⟩
  mul_mem' := by
    intro a b ha hb n
    obtain ⟨x,hx,h⟩ := ha n
    obtain ⟨y,hy,k⟩ := hb n
    exact ⟨x*y,H.mul_mem hx hy,h.mul k⟩
  inv_mem' := by
    intro a ha n
    obtain ⟨x,hx,h⟩ := ha n
    exact ⟨x⁻¹,H.inv_mem hx,h.inv⟩

theorem into_hull (H : Sg X) : H ≤ hull H :=
  fun a ha n => ⟨a,ha,same n _⟩

theorem hull_mono {H J : Sg X} (e : H ≤ J) : hull H ≤ hull J := by
  intro a ha n
  obtain ⟨b,hb,h⟩ := ha n
  exact ⟨b,e hb,h⟩

theorem hull_hull (H : Sg X) : hull (hull H) ≤ hull H := by
  intro a ha n
  obtain ⟨b,hb,h⟩ := ha n
  obtain ⟨c,hc,k⟩ := hb n
  exact ⟨c,hc,k.trans h⟩

theorem Stable.close {G K : Sg X} (s : Stable G K) :
    Stable G (hull K) := by
  intro g hg a ha n
  obtain ⟨b,hb,h⟩ := ha n
  exact ⟨_,s hg hb,((same n g).mul h).mul (same n g⁻¹)⟩

/-- An open normal branching subgroup of a closed self-similar
    level-transitive group. The parameter c witnesses openness. -/
structure System (G K : Sg X) (c : ℕ) : Prop where
  sub : K ≤ G
  stable : Stable G K
  complete : hull G ≤ G
  deep : G ⊓ level X c ≤ K
  sections : ∀ ⦃g⦄, g ∈ G → ∀ x, sectionAt g x ∈ G
  transitive : ∀ {n}, ∀ v w : Row X n, ∃ g ∈ G, act g v.val = w.val
  branch : ∀ x, ∀ ⦃a⦄, a ∈ K → box x a ∈ K

variable {G K : Sg X} {c : ℕ}

theorem System.closed (T : System G K c) : hull K ≤ K := by
  intro a ha
  have h := T.complete (hull_mono T.sub ha)
  obtain ⟨b,hb,hba⟩ := ha c
  have e := K.mul_mem hb (T.deep ⟨G.mul_mem (G.inv_mem (T.sub hb)) h,hba⟩)
  simpa using e

theorem System.read (T : System G K c) {a : Aut X} (h : a ∈ G)
    (v : List X) : readSection a v ∈ G := by
  induction v generalizing a with
  | nil => exact h
  | cons x v ih => exact ih (T.sections h x)

theorem System.localize (T : System G K c) (v : List X)
    {a : Aut X} (ha : a ∈ K) : place v a ∈ K := by
  induction v with
  | nil => exact ha
  | cons x v ih => exact T.branch x ih

theorem System.place_derived (T : System G K c) (v : List X)
    {a : Aut X} (ha : a ∈ ⁅K,K⁆) : place v a ∈ ⁅K,K⁆ := by
  have b : K.map (putAt v) ≤ K := by
    rintro _ ⟨x,hx,rfl⟩
    exact T.localize _ hx
  have d := Subgroup.commutator_mono b b
  rw [← Subgroup.map_commutator] at d
  exact d ⟨a,ha,rfl⟩

def System.tower [Finite X] (T : System G K c) : Tower G X where
  root := headAction.comp G.subtype
  sec g x := ⟨sectionAt g.val x,T.sections g.property x⟩
  sec_one x := Subtype.ext (section_one x)
  sec_mul a b x := Subtype.ext (section_mul a.val b.val x)
  unique a b e h := Subtype.ext (unique _ _ e (funext fun x => congrArg Subtype.val (congrFun h x)))
  L n := (level X (c+n)).subgroupOf G
  normal _ := Subgroup.normal_subgroupOf
  finite _ := Subgroup.instFiniteIndex_subgroupOf _ _
  step n := fun _ ha => level_le (Nat.le_succ (c+n)) ha
  peel n a := level_step (c+n) a.val
  localize x k hk := by
    refine ⟨⟨box x k.val,T.sub (T.branch x (T.deep ⟨k.property,hk⟩))⟩,box_root _ _,?_,?_⟩
    · exact Subtype.ext ((box_sec x k.val x).trans (ite_eq_left rfl))
    · intro y e
      exact Subtype.ext ((box_sec x k.val y).trans (ite_eq_right e))

/-- Reuse the finite-character obstruction theorem from the companion
    stabilizer proof. This works before imposing finite generation. -/
theorem System.torsion [Finite X] (T : System G K c) :
    ∃ E : ℕ, 0 < E ∧ ∀ a ∈ K, a ^ E ∈ hull ⁅K,K⁆ := by
  obtain ⟨E,hE,h⟩ := T.tower.uniform_powers
  let L := K.subgroupOf G
  have le : T.tower.L 0 ≤ L := fun a ha => T.deep ⟨a.property,ha⟩
  have it : L.map G.subtype = K := Subgroup.map_subgroupOf_eq_of_le T.sub
  refine ⟨E,hE,?_⟩
  intro a ha n
  let x : L := ⟨⟨a,T.sub ha⟩,ha⟩
  obtain ⟨d,hd,e⟩ := h L le x n
  refine ⟨d.val.val,?_,level_le (Nat.le_add_left n c) e⟩
  have dr : (commutator L).map L.subtype = ⁅L,L⁆ := Subgroup.map_subtype_commutator L
  have gr : (⁅L,L⁆ : Subgroup G).map G.subtype = ⁅K,K⁆ := by
    rw [Subgroup.map_commutator,it]
  rw [← gr]
  exact ⟨_,by rw [← dr];exact ⟨d,hd,rfl⟩,rfl⟩

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.der_le
#print axioms PatternCharacters.RegularTree.Branch.stable_self
#print axioms PatternCharacters.RegularTree.Branch.Stable.derived
#print axioms PatternCharacters.RegularTree.Branch.agreement_iff
#print axioms PatternCharacters.RegularTree.Branch.Agreement.mul
#print axioms PatternCharacters.RegularTree.Branch.Agreement.inv
#print axioms PatternCharacters.RegularTree.Branch.Agreement.symm
#print axioms PatternCharacters.RegularTree.Branch.Agreement.trans
#print axioms PatternCharacters.RegularTree.Branch.same
#print axioms PatternCharacters.RegularTree.Branch.into_hull
#print axioms PatternCharacters.RegularTree.Branch.hull_mono
#print axioms PatternCharacters.RegularTree.Branch.hull_hull
#print axioms PatternCharacters.RegularTree.Branch.Stable.close
#print axioms PatternCharacters.RegularTree.Branch.System.closed
#print axioms PatternCharacters.RegularTree.Branch.System.read
#print axioms PatternCharacters.RegularTree.Branch.System.localize
#print axioms PatternCharacters.RegularTree.Branch.System.place_derived
#print axioms PatternCharacters.RegularTree.Branch.System.torsion
