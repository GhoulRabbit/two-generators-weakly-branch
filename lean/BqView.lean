import BqKernel
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters
namespace RegularTree
namespace Branch

variable {X : Type}

/-- Classes as a counting device. We need no ambient normality. -/
abbrev View (N H : Sg X) := H ⧸ N.subgroupOf H

variable {G H J N K : Sg X} {c : ℕ}

def view (N : Sg X) (x : H) : View N H := QuotientGroup.mk x

theorem view_eq {x y : H} : view N x = view N y ↔ x.val⁻¹ * y.val ∈ N :=
  QuotientGroup.eq

def sample (u : View N H) : Aut X := u.out.val
theorem sample_in (u : View N H) : sample u ∈ H := u.out.property

theorem sample_eq {u v : View N H} (e : (sample u)⁻¹ * sample v ∈ N) : u = v :=
  u.out_eq.symm.trans ((view_eq (N := N) (x := u.out) (y := v.out)).mpr e |>.trans v.out_eq)

theorem sample_view (x : H) (N : Sg X) : (sample (view N x))⁻¹ * x.val ∈ N :=
  (view_eq (N := N) (x := (view N x).out) (y := x)).mp (Quotient.out_eq _)

theorem view_card (N H : Sg X) : Nat.card (View N H) = N.relindex H := rfl

theorem code_bound {A : Type} [Finite A] (f : View N H → A)
    (h : ∀ x y, f x = f y → (sample x)⁻¹ * sample y ∈ N) :
    N.relindex H ≤ Nat.card A :=
  Nat.card_le_card_of_injective f fun _ _ e => sample_eq (h _ _ e)

theorem index_bound (s t : Sg X) [hs : s.FiniteIndex] :
    s.relindex t ≤ s.index := by
  rw [← Subgroup.relindex_top_right]
  exact Subgroup.relindex_le_of_le_right le_top (by rw [Subgroup.relindex_top_right];exact hs.index_ne_zero)

theorem finite_sub {N H G : Sg X} (h : H ≤ G) (e : N.relindex G ≠ 0) :
    N.relindex H ≠ 0 := fun t => e (Subgroup.relindex_eq_zero_of_le_right h t)

theorem cut_fin [Finite X] (n : ℕ) (H : Sg X) : (level X n).relindex H ≠ 0 := by
  apply finite_sub (show H ≤ ⊤ from le_top)
  rw [Subgroup.relindex_top_right]
  exact Subgroup.index_ne_zero_of_finite

theorem finite_of_over {n : ℕ} [Finite X] (h : H ⊓ level X n ≤ N) :
    N.relindex H ≠ 0 := by
  have f : (H ⊓ level X n).relindex H ≠ 0 := by
    rw [Subgroup.inf_relindex_left]
    exact cut_fin _ _
  exact fun e => f (Subgroup.relindex_eq_zero_of_le_left h e)

theorem Kernel.fin [Finite X] (R : Kernel G N) (h : H ≤ G) :
    N.relindex H ≠ 0 := by
  obtain ⟨n,hn⟩ := R.deep
  exact finite_sub h (finite_of_over hn)

theorem Kernel.views [Finite X] (R : Kernel G N) (h : H ≤ G) :
    Finite (View N H) := Nat.finite_of_card_ne_zero (R.fin h)

theorem index_below {n : ℕ} [Finite X] (h : H ⊓ level X n ≤ N) :
    N.relindex H ≤ (level X n).index := by
  have f : (H ⊓ level X n).relindex H ≠ 0 := by
    rw [Subgroup.inf_relindex_left]
    exact cut_fin _ _
  refine (Subgroup.relindex_le_of_le_left h f).trans ?_
  rw [Subgroup.inf_relindex_left]
  exact index_bound _ _

def arm (K : Sg X) (w : List X) : Sg X := K.map (putAt w)

theorem System.arm_in (T : System G K c) (w : List X) : arm K w ≤ K := by
  rintro _ ⟨a,ha,rfl⟩
  exact T.localize _ ha

theorem arm_mem {w : List X} {a : Aut X} (h : a ∈ K) : place w a ∈ arm K w :=
  ⟨a,h,rfl⟩

theorem arm_stable (T : System G K c) {a : Aut X} (h : a ∈ G)
    (v : List X) {x : Aut X} (p : x ∈ arm K v) : a*x*a⁻¹ ∈ arm K (act a v) := by
  obtain ⟨b,hb,rfl⟩ := p
  rw [putAt_apply,place_conj]
  exact arm_mem (T.stable (T.read h _) hb)

theorem arm_le [Finite X] (T : System G K c) (R : Kernel G N)
    {n : ℕ} (v w : Row X n) :
    N.relindex (arm K v.val) ≤ N.relindex (arm K w.val) := by
  obtain ⟨g,hg,h⟩ := T.transitive v w
  haveI := R.views ((T.arm_in w.val).trans T.sub)
  have ok (x : View N (arm K v.val)) : g*sample x*g⁻¹ ∈ arm K w.val :=
    h ▸ arm_stable T hg v.val (sample_in x)
  apply code_bound (fun x => view N (H := arm K w.val) ⟨_,ok x⟩)
  intro x y e
  have d := R.stable (G.inv_mem hg) (view_eq.mp e)
  change g⁻¹ * ((g * sample x * g⁻¹)⁻¹ * (g * sample y * g⁻¹)) * g⁻¹⁻¹ ∈ N at d
  simpa [mul_assoc] using d

theorem arm_equal [Finite X] (T : System G K c) (R : Kernel G N)
    {n : ℕ} (v w : Row X n) : N.relindex (arm K v.val) = N.relindex (arm K w.val) :=
  Nat.le_antisymm (arm_le T R v w) (arm_le T R w v)

theorem index_cut {H N M : Sg X} (e : N.relindex H ≠ 0) (q : M.relindex H ≠ 0) :
    N.relindex H ≤ N.relindex (M ⊓ H) * M.relindex H := by
  rw [Subgroup.relindex_inf_mul_relindex]
  exact Subgroup.relindex_le_of_le_left inf_le_left (Subgroup.relindex_inf_ne_zero e q)

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.view_eq
#print axioms PatternCharacters.RegularTree.Branch.sample_in
#print axioms PatternCharacters.RegularTree.Branch.sample_eq
#print axioms PatternCharacters.RegularTree.Branch.sample_view
#print axioms PatternCharacters.RegularTree.Branch.view_card
#print axioms PatternCharacters.RegularTree.Branch.code_bound
#print axioms PatternCharacters.RegularTree.Branch.index_bound
#print axioms PatternCharacters.RegularTree.Branch.finite_sub
#print axioms PatternCharacters.RegularTree.Branch.cut_fin
#print axioms PatternCharacters.RegularTree.Branch.finite_of_over
#print axioms PatternCharacters.RegularTree.Branch.Kernel.fin
#print axioms PatternCharacters.RegularTree.Branch.Kernel.views
#print axioms PatternCharacters.RegularTree.Branch.index_below
#print axioms PatternCharacters.RegularTree.Branch.System.arm_in
#print axioms PatternCharacters.RegularTree.Branch.arm_mem
#print axioms PatternCharacters.RegularTree.Branch.arm_stable
#print axioms PatternCharacters.RegularTree.Branch.arm_le
#print axioms PatternCharacters.RegularTree.Branch.arm_equal
#print axioms PatternCharacters.RegularTree.Branch.index_cut
