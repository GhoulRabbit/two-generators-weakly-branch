import BqSystem
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters

private theorem perm_act_inv {Y : Type*} (a : Equiv.Perm Y) (x : Y) :
    a (a⁻¹ x) = x := a.apply_symm_apply x

namespace RegularTree
namespace Branch

variable {X : Type}

theorem realize [Finite X] {H : Sg X} (f : List X → List X)
    (h : ∀ n : ℕ, ∃ a ∈ H, ∀ v : List X, v.length ≤ n → act a v = f v) :
    ∃ a ∈ hull H, ∀ v, act a v = f v := by
  have len (v : List X) : (f v).length = v.length := by
    obtain ⟨a,_,ha⟩ := h v.length
    rw [← ha v le_rfl,length_preserved]
  have inj : Function.Injective f := by
    intro u v e
    obtain ⟨a,_,ha⟩ := h (max u.length v.length)
    apply (act a).injective
    rw [ha u (le_max_left ..),ha v (le_max_right ..),e]
  have onto : Function.Surjective f := by
    intro v
    let g : Row X v.length → Row X v.length :=
      fun u => ⟨f u.val,(len _).trans u.property⟩
    have ig : Function.Injective g :=
      fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
    obtain ⟨u,hu⟩ := Finite.surjective_of_injective ig ⟨v,rfl⟩
    exact ⟨u.val,congrArg Subtype.val hu⟩
  let p := Equiv.ofBijective f ⟨inj,onto⟩
  have hp : p ∈ actors X := by
    refine ⟨List.length_eq_zero_iff.mp (len []),?_⟩
    intro v
    obtain ⟨a,_,ha⟩ := h (v.length+1)
    refine ⟨label a v,fun x => ?_⟩
    change f (v ++ [x]) = f v ++ _
    rw [← ha _ (by simp),edge,ha _ (by omega)]
  exact ⟨⟨p,hp⟩,fun n => by
    obtain ⟨a,ha,ha'⟩ := h n
    exact ⟨a,ha,ext_level ha'⟩,fun _ => rfl⟩

variable {I : Type} {s : I → List X}

def Antichain (s : I → List X) : Prop := ∀ ⦃i j⦄, i ≠ j → apart (s i) (s j)

theorem Antichain.inj (h : Antichain s) : Function.Injective s := by
  intro i j e
  by_contra d
  exact (h d).1 (by rw [e])

theorem Antichain.row {n : ℕ} : Antichain (fun v : Row X n => v.val) :=
  fun _ _ => apart_row

theorem Antichain.local_fin [Finite X] (h : Antichain s) (n : ℕ) :
    ∃ t : Finset I, ∀ i, i ∈ t ↔ (s i).length ≤ n := by
  let V := {w : List X | w.length ≤ n}
  have hf : V.Finite := finite_level_words n
  have hi : (s ⁻¹' V).Finite := hf.preimage h.inj.injOn
  exact ⟨hi.toFinset,fun _ => hi.mem_toFinset⟩

def Fits (s : I → List X) (t : Set I) (b : I → Aut X) (a : Aut X) : Prop :=
  (∀ i ∈ t, ∀ v, act a (s i ++ v) = s i ++ act (b i) v) ∧
  ∀ v, (∀ i ∈ t, ¬ s i <+: v) → act a v = v

theorem assembly {H : Sg X} (h : Antichain s) (t : Finset I)
    (b : I → Aut X) (hb : ∀ i ∈ t, place (s i) (b i) ∈ H) :
    ∃ a ∈ H, Fits s t b a := by
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨1,H.one_mem,by simp [Fits]⟩
  | @insert i t hi ih =>
    obtain ⟨a,ha,fit,off⟩ := ih (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    refine ⟨place (s i) (b i) * a,H.mul_mem (hb i (Finset.mem_insert_self _ _)) ha,?_,?_⟩
    · intro j hj v
      rw [act_mul]
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [off _ (fun k hk => (h (show k ≠ j from fun e => hi (e ▸ hk))).below _),place_on]
      · rw [fit j hj,place_off _ ((h (show i ≠ j from fun e => hi (e.symm ▸ hj))).below _)]
    · intro v hv
      rw [act_mul,off _ (fun k hk => hv k (Finset.mem_insert_of_mem hk)),
        place_off _ (hv i (Finset.mem_insert_self _ _))]

def Sketch (s : I → List X) (b : I → Aut X) (v : List X) :=
  if e : ∃ i, s i <+: v then
    act (place (s e.choose) (b e.choose)) v else v

theorem sketch_on (h : Antichain s) (b : I → Aut X) (i : I) (v : List X) :
    Sketch s b (s i ++ v) = s i ++ act (b i) v := by
  have e : ∃ j, s j <+: s i ++ v := ⟨i,List.prefix_append _ _⟩
  have q : e.choose = i := by
    by_contra d
    exact (h d).below _ e.choose_spec
  rw [Sketch,dite_eq_left e,q,place_on]

theorem extended_assembly [Finite X] {H : Sg X} (h : Antichain s)
    (b : I → Aut X) (hb : ∀ i, place (s i) (b i) ∈ H) :
    ∃ a ∈ hull H, Fits s Set.univ b a := by
  have e (n : ℕ) : ∃ a ∈ H, ∀ v : List X, v.length ≤ n → act a v = Sketch s b v := by
    obtain ⟨t,ht⟩ := h.local_fin n
    obtain ⟨a,ha,fit,off⟩ := assembly h t b (fun i _ => hb i)
    refine ⟨a,ha,?_⟩
    intro v hv
    by_cases w : ∃ i, s i <+: v
    · obtain ⟨i,z,rfl⟩ := w
      rw [fit i ((ht i).mpr ((List.prefix_append _ z).length_le.trans hv)),sketch_on h]
    · rw [Sketch,dite_eq_right w,off _ (fun i _ he => w ⟨i,he⟩)]
  obtain ⟨a,ha,he⟩ := realize _ e
  refine ⟨a,ha,fun i _ v => (he _).trans (sketch_on h _ _ v),?_⟩
  intro v hv
  rw [he,Sketch,dite_eq_right (by rintro ⟨i,hi⟩;exact hv i (Set.mem_univ _) hi)]

theorem Fits.unique {b : I → Aut X} {a a' : Aut X} {t : Set I}
    (u : Fits s t b a) (v : Fits s t b a') : a = a' := by
  apply ext_tree
  intro w
  by_cases q : ∃ i ∈ t, s i <+: w
  · obtain ⟨i,hi,z,rfl⟩ := q
    rw [u.1 i hi,v.1 i hi]
  · push Not at q
    rw [u.2 _ q,v.2 _ q]

theorem Fits.mul {b b' : I → Aut X} {a a' : Aut X} {t : Set I}
    (u : Fits s t b a) (v : Fits s t b' a') : Fits s t (fun i => b i * b' i) (a*a') :=
  ⟨fun i hi w => by rw [act_mul,v.1 _ hi,u.1 _ hi,act_mul],
   fun w hw => by rw [act_mul,v.2 _ hw,u.2 _ hw]⟩

theorem Fits.inv {b : I → Aut X} {a : Aut X} {t : Set I}
    (u : Fits s t b a) : Fits s t (fun i => (b i)⁻¹) a⁻¹ := by
  constructor
  · intro i hi w
    rw [act_inv,Equiv.Perm.inv_eq_iff_eq,u.1 _ hi,act_inv,perm_act_inv]
  · intro w hw
    rw [act_inv,Equiv.Perm.inv_eq_iff_eq,u.2 _ hw]

theorem Fits.in_group [Finite I] {b : I → Aut X} {a : Aut X}
    {H : Sg X} (u : Fits s Set.univ b a) (h : Antichain s)
    (hb : ∀ i, place (s i) (b i) ∈ H) : a ∈ H := by
  let := Fintype.ofFinite I
  obtain ⟨x,hx,hx'⟩ := assembly h Finset.univ b (fun i _ => hb i)
  rw [Finset.coe_univ] at hx'
  rw [u.unique hx']
  exact hx

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.realize
#print axioms PatternCharacters.RegularTree.Branch.Antichain.inj
#print axioms PatternCharacters.RegularTree.Branch.Antichain.row
#print axioms PatternCharacters.RegularTree.Branch.Antichain.local_fin
#print axioms PatternCharacters.RegularTree.Branch.assembly
#print axioms PatternCharacters.RegularTree.Branch.sketch_on
#print axioms PatternCharacters.RegularTree.Branch.extended_assembly
#print axioms PatternCharacters.RegularTree.Branch.Fits.unique
#print axioms PatternCharacters.RegularTree.Branch.Fits.mul
#print axioms PatternCharacters.RegularTree.Branch.Fits.inv
#print axioms PatternCharacters.RegularTree.Branch.Fits.in_group
