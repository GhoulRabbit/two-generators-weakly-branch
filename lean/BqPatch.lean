import BqGlue
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters
namespace RegularTree
namespace Branch

variable {X : Type}

variable {I : Type} {s : I → List X}

theorem Fits.within {b : I → Aut X} {a : Aut X} {t : Set I}
    (u : Fits s t b a) {i : I} (hi : i ∈ t) :
    act a (s i) = s i ∧ readSection a (s i) = b i := by
  have e : act a (s i) = s i := by simpa using u.1 i hi []
  refine ⟨e,ext_tree (fun w => ?_)⟩
  have h := u.1 i hi w
  rw [below_act,e] at h
  exact List.append_cancel_left h

theorem Fits.fixes {b : I → Aut X} {a : Aut X} {t : Set I}
    (u : Fits s t b a) {n : ℕ} (len : ∀ i ∈ t, n ≤ (s i).length) :
    a ∈ level X n := by
  intro v hv
  by_cases q : ∃ i ∈ t, s i <+: v
  · obtain ⟨i,hi,e⟩ := q
    rw [← e.eq_of_length_le (hv.trans (len i hi)),(u.within hi).1]
  · push Not at q
    exact u.2 _ q

theorem full_fits {n : ℕ} {a : Aut X} (ha : a ∈ level X n) :
    Fits (fun v : Row X n => v.val) Set.univ (fun v => readSection a v.val) a := by
  constructor
  · intro v _ w
    rw [below_act,ha _ v.property.le]
  · intro w hw
    apply ha
    by_contra! lt
    exact hw ⟨w.take n,by rw [List.length_take];omega⟩ (Set.mem_univ _) (List.take_prefix _ _)

variable [Finite X]

def patchFun (h : Antichain s) (b : I → Aut X) : Aut X :=
  (extended_assembly (H := ⊤) h b (fun _ => Subgroup.mem_top _)).choose

theorem patch_fit (h : Antichain s) (b : I → Aut X) :
    Fits s Set.univ b (patchFun h b) :=
  (extended_assembly (H := ⊤) h b (fun _ => Subgroup.mem_top _)).choose_spec.2

def patch (h : Antichain s) : (I → Aut X) →* Aut X :=
  MonoidHom.mk' (patchFun h) (fun u v =>
    (patch_fit h (u*v)).unique ((patch_fit h u).mul (patch_fit h v)))

theorem patched (h : Antichain s) (b : I → Aut X) :
    Fits s Set.univ b (patch h b) := patch_fit h b

theorem patch_on (h : Antichain s) (b : I → Aut X) (i : I) (w : List X) :
    act (patch h b) (s i ++ w) = s i ++ act (b i) w :=
  (patched h b).1 i (Set.mem_univ _) w

theorem patch_at (h : Antichain s) (b : I → Aut X) (i : I) :
    readSection (patch h b) (s i) = b i :=
  ((patched h b).within (Set.mem_univ i)).2

theorem patch_finite [Finite I] (h : Antichain s) (b : I → Aut X) {H : Sg X}
    (e : ∀ i, place (s i) (b i) ∈ H) : patch h b ∈ H :=
  (patched h b).in_group h e

theorem patch_le (h : Antichain s) (b : I → Aut X) {H : Sg X}
    (e : ∀ i, place (s i) (b i) ∈ H) : patch h b ∈ hull H := by
  obtain ⟨a,ha,f⟩ := extended_assembly h b e
  rw [(patched h b).unique f]
  exact ha

theorem System.patch_in {G K : Sg X} {c : ℕ} (T : System G K c)
    (h : Antichain s) {b : I → Aut X} (e : ∀ i, b i ∈ K) : patch h b ∈ K :=
  T.closed (patch_le h b (fun i => T.localize _ (e i)))

theorem patch_single (h : Antichain s) (i : I) (a : Aut X) :
    patch h (fun k => if k = i then a else 1) = place (s i) a := by
  apply (patched h _).unique
  constructor
  · intro j _ v
    dsimp only
    by_cases e : j = i
    · rw [ite_eq_left e,e,place_on]
    · rw [ite_eq_right e,place_off a ((h e).symm.below _),act_one]
  · intro v hv
    exact place_off a (hv i (Set.mem_univ _))

abbrev layer {n : ℕ} := patch (X := X) (Antichain.row (n := n))

theorem layer_le {n : ℕ} (b : Row X n → Aut X) : layer b ∈ level X n :=
  (patched Antichain.row b).fixes (fun v _ => v.property.ge)

theorem layer_eq {n : ℕ} {a : Aut X} (ha : a ∈ level X n) :
    layer (fun v : Row X n => readSection a v.val) = a :=
  (patched _ _).unique (full_fits ha)

theorem layer_at {n : ℕ} (b : Row X n → Aut X) (i : Row X n) :
    readSection (layer b) i.val = b i := patch_at Antichain.row b i

theorem layer_on {n : ℕ} (b : Row X n → Aut X) (i : Row X n) (w : List X) :
    act (layer b) (i.val ++ w) = i.val ++ act (b i) w :=
  patch_on Antichain.row b i w

theorem row_place {n : ℕ} (u v : Row X n) (a : Aut X) :
    readSection (place u.val a) v.val = if v = u then a else 1 := by
  rw [← patch_single Antichain.row u a,layer_at]
  split <;> simp_all

theorem layer_in {n : ℕ} (b : Row X n → Aut X) {H : Sg X}
    (e : ∀ i, place i.val (b i) ∈ H) : layer b ∈ H :=
  patch_finite Antichain.row b e

theorem level_in {n : ℕ} {a : Aut X} (ha : a ∈ level X n) {H : Sg X}
    (e : ∀ i : Row X n, place i.val (readSection a i.val) ∈ H) : a ∈ H :=
  (full_fits ha).in_group Antichain.row e

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.Fits.within
#print axioms PatternCharacters.RegularTree.Branch.Fits.fixes
#print axioms PatternCharacters.RegularTree.Branch.full_fits
#print axioms PatternCharacters.RegularTree.Branch.patch_fit
#print axioms PatternCharacters.RegularTree.Branch.patched
#print axioms PatternCharacters.RegularTree.Branch.patch_on
#print axioms PatternCharacters.RegularTree.Branch.patch_at
#print axioms PatternCharacters.RegularTree.Branch.patch_finite
#print axioms PatternCharacters.RegularTree.Branch.patch_le
#print axioms PatternCharacters.RegularTree.Branch.System.patch_in
#print axioms PatternCharacters.RegularTree.Branch.patch_single
#print axioms PatternCharacters.RegularTree.Branch.layer_le
#print axioms PatternCharacters.RegularTree.Branch.layer_eq
#print axioms PatternCharacters.RegularTree.Branch.layer_at
#print axioms PatternCharacters.RegularTree.Branch.layer_on
#print axioms PatternCharacters.RegularTree.Branch.row_place
#print axioms PatternCharacters.RegularTree.Branch.layer_in
#print axioms PatternCharacters.RegularTree.Branch.level_in
