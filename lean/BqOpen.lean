import BqSystem
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters
namespace RegularTree
namespace Branch

variable {X : Type}

theorem exp_mod {A : Type} [Group A] {E : ℕ} {a : A} (ha : a^E = 1) (n : ℕ) :
    a^(n % E) = a^n := by
  have e := congrArg (fun m : ℕ => a^m) (Nat.mod_add_div n E)
  simpa only [pow_add,pow_mul,ha,one_pow,mul_one] using e

theorem small_list {H A : Type} [Group H] [CommGroup A] {r E : ℕ}
    (p : H →* A) (f : Fin r → H) (hE : 0 < E) (he : ∀ x, p x ^ E = 1) :
    ∃ b : (Fin r → Fin E) → A,
      ∀ x ∈ Subgroup.closure (Set.range f), ∃ u, p x = b u := by
  let b := fun u : Fin r → Fin E => ∏ i, p (f i) ^ (u i).val
  have wrap (u : Fin r → ℕ) :
      b (fun i => ⟨u i % E,Nat.mod_lt _ hE⟩) = ∏ i, p (f i) ^ u i :=
    Finset.prod_congr rfl (fun i _ => exp_mod (he (f i)) (u i))
  refine ⟨b,?_⟩
  intro x hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    refine ⟨_,Eq.trans ?_ (wrap (fun j => if j = i then 1 else 0)).symm⟩
    simp [apply_ite (fun n : ℕ => _ ^ n)]
  | one =>
    exact ⟨_,(show p 1 = ∏ i, p (f i) ^ (0:ℕ) by simp).trans (wrap (fun _ => 0)).symm⟩
  | mul x y _ _ ih jh =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := jh
    refine ⟨_,Eq.trans ?_ (wrap (fun i => (u i).val + (v i).val)).symm⟩
    simp only [map_mul,hu,hv,b,pow_add,Finset.prod_mul_distrib]
  | inv x _ ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨_,Eq.trans ?_ (wrap (fun i => E - (u i).val)).symm⟩
    rw [map_inv,hu]
    dsimp [b]
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro i _
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add,Nat.add_sub_of_le (u i).isLt.le,he]

/-- Finite topological generation, expressed by word approximation. -/
def Generates {r : ℕ} {K : Sg X} (f : Fin r → K) : Prop :=
  K ≤ hull ((Subgroup.closure (Set.range f)).map K.subtype)

variable {G K : Sg X} {c r : ℕ}

theorem open_kernel {A : Type} [Group A] {I : Type} [Finite I]
    {D : Sg X} (hD : hull D ≤ D) (p : K →* A)
    (hp : ∀ x : K, p x = 1 ↔ x.val ∈ D)
    (f : Fin r → K) (gen : Generates f)
    (b : I → A) (hb : ∀ x ∈ Subgroup.closure (Set.range f), ∃ i, p x = b i) :
    ∃ n, K ⊓ level X n ≤ D := by
  have e (i : I) : ∃ n, ∀ x : K, p x = b i → x.val ∈ level X n → x.val ∈ D := by
    by_contra! h
    obtain ⟨a,ha,_,na⟩ := h 0
    apply na
    apply hD
    intro n
    obtain ⟨x,hx,le,_⟩ := h n
    have d := (hp (a*x⁻¹)).mp (by rw [map_mul,map_inv,ha,hx,mul_inv_cancel])
    refine ⟨a.val*x.val⁻¹,d,?_⟩
    show (a.val*x.val⁻¹)⁻¹*a.val ∈ level X n
    simpa using le
  choose N hN using e
  obtain ⟨n,hn⟩ := (Set.finite_range N).bddAbove
  refine ⟨n,?_⟩
  rintro a ⟨ha,la⟩
  apply hD
  intro m
  obtain ⟨_,⟨x,hx,rfl⟩,l⟩ := gen ha (max n m)
  obtain ⟨i,hi⟩ := hb x hx
  have q : x.val ∈ level X n := by
    have z := (level X n).mul_mem la ((level X n).inv_mem (level_le (le_max_left n m) l))
    simpa using z
  exact ⟨x.val,hN i x hi (level_le (hn (Set.mem_range_self _)) q),
    level_le (le_max_right n m) l⟩

/-- The closed derived group of K contains a full level stabilizer. -/
theorem System.derived_open [Finite X] (T : System G K c) (f : Fin r → K)
    (gen : Generates f) : ∃ t, G ⊓ level X t ≤ hull ⁅K,K⁆ := by
  let D : Sg X := hull ⁅K,K⁆
  let M := D.subgroupOf K
  haveI : M.Normal := by
    constructor
    intro a ha g
    exact (stable_self K).derived.close g.property ha
  let p := QuotientGroup.mk' M
  have hp (x : K) : p x = 1 ↔ x.val ∈ D := QuotientGroup.eq_one_iff _
  have co (x y : K ⧸ M) : x*y = y*x := by
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective M x
    obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective M y
    have h : p (u*v*u⁻¹*v⁻¹) = 1 := by
      apply (hp _).mpr
      exact into_hull _ (Subgroup.commutator_mem_commutator u.property v.property)
    change p u * p v = p v * p u
    rw [map_mul,map_mul,map_mul,map_inv,map_inv] at h
    exact eq_mul_of_mul_inv_eq (eq_of_mul_inv_eq_one h)
  letI : CommGroup (K ⧸ M) := { (inferInstance : Group (K ⧸ M)) with mul_comm := co }
  obtain ⟨E,hE,he⟩ := T.torsion
  have h (x : K) : p x ^ E = 1 := by
    rw [← map_pow]
    exact (hp _).mpr (he x.val x.property)
  obtain ⟨b,hb⟩ := small_list p f hE h
  obtain ⟨n,hn⟩ := open_kernel (D := D) (hull_hull _) p hp f gen b hb
  exact ⟨max c n,fun _ ha => hn ⟨T.deep ⟨ha.1,level_le (le_max_left c n) ha.2⟩,
    level_le (le_max_right c n) ha.2⟩⟩

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.exp_mod
#print axioms PatternCharacters.RegularTree.Branch.small_list
#print axioms PatternCharacters.RegularTree.Branch.open_kernel
#print axioms PatternCharacters.RegularTree.Branch.System.derived_open
