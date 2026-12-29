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

theorem view_card (N H : Sg X) : Nat.card (View N H) = N.relIndex H := rfl

theorem code_bound {A : Type} [Finite A] (f : View N H → A)
    (h : ∀ x y, f x = f y → (sample x)⁻¹ * sample y ∈ N) :
    N.relIndex H ≤ Nat.card A :=
  Nat.card_le_card_of_injective f fun _ _ e => sample_eq (h _ _ e)

theorem index_bound (s t : Sg X) [hs : s.FiniteIndex] :
    s.relIndex t ≤ s.index := by
  rw [← Subgroup.relIndex_top_right]
  exact Subgroup.relIndex_le_of_le_right le_top (by rw [Subgroup.relIndex_top_right];exact hs.index_ne_zero)

theorem finite_sub {N H G : Sg X} (h : H ≤ G) (e : N.relIndex G ≠ 0) :
    N.relIndex H ≠ 0 := fun t => e (Subgroup.relIndex_eq_zero_of_le_right h t)

theorem cut_fin [Finite X] (n : ℕ) (H : Sg X) : (level X n).relIndex H ≠ 0 := by
  apply finite_sub (show H ≤ ⊤ from le_top)
  rw [Subgroup.relIndex_top_right]
  exact Subgroup.index_ne_zero_of_finite

theorem finite_of_over {n : ℕ} [Finite X] (h : H ⊓ level X n ≤ N) :
    N.relIndex H ≠ 0 := by
  have f : (H ⊓ level X n).relIndex H ≠ 0 := by
    rw [Subgroup.inf_relIndex_left]
    exact cut_fin _ _
  exact fun e => f (Subgroup.relIndex_eq_zero_of_le_left h e)

theorem Kernel.fin [Finite X] (R : Kernel G N) (h : H ≤ G) :
    N.relIndex H ≠ 0 := by
  obtain ⟨n,hn⟩ := R.deep
  exact finite_sub h (finite_of_over hn)

theorem Kernel.views [Finite X] (R : Kernel G N) (h : H ≤ G) :
    Finite (View N H) := Nat.finite_of_card_ne_zero (R.fin h)

theorem index_below {n : ℕ} [Finite X] (h : H ⊓ level X n ≤ N) :
    N.relIndex H ≤ (level X n).index := by
  have f : (H ⊓ level X n).relIndex H ≠ 0 := by
    rw [Subgroup.inf_relIndex_left]
    exact cut_fin _ _
  refine (Subgroup.relIndex_le_of_le_left h f).trans ?_
  rw [Subgroup.inf_relIndex_left]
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
    N.relIndex (arm K v.val) ≤ N.relIndex (arm K w.val) := by
  obtain ⟨g,hg,h⟩ := T.transitive v w
  have := R.views ((T.arm_in w.val).trans T.sub)
  have ok (x : View N (arm K v.val)) : g*sample x*g⁻¹ ∈ arm K w.val :=
    h ▸ arm_stable T hg v.val (sample_in x)
  apply code_bound (fun x => view N (H := arm K w.val) ⟨_,ok x⟩)
  intro x y e
  have d := R.stable (G.inv_mem hg) (view_eq.mp e)
  change g⁻¹ * ((g * sample x * g⁻¹)⁻¹ * (g * sample y * g⁻¹)) * g⁻¹⁻¹ ∈ N at d
  simpa [mul_assoc] using d

theorem arm_equal [Finite X] (T : System G K c) (R : Kernel G N)
    {n : ℕ} (v w : Row X n) : N.relIndex (arm K v.val) = N.relIndex (arm K w.val) :=
  Nat.le_antisymm (arm_le T R v w) (arm_le T R w v)

theorem index_cut {H N M : Sg X} (e : N.relIndex H ≠ 0) (q : M.relIndex H ≠ 0) :
    N.relIndex H ≤ N.relIndex (M ⊓ H) * M.relIndex H := by
  rw [Subgroup.relIndex_inf_mul_relIndex]
  exact Subgroup.relIndex_le_of_le_left inf_le_left (Subgroup.relIndex_inf_ne_zero e q)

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
