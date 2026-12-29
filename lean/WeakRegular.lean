import WeakDimension
import WeakOptimal

/- Cosets -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} {G K : Sg X}

def sectionRep (K : Sg X) (p : View K G) : G :=
  if p = Branch.view K (1:G) then 1 else p.out

theorem resolves (K : Sg X) (p : View K G) :
    Branch.view K (sectionRep K p) = p := by
  unfold sectionRep
  split
  · exact (by assumption : p = Branch.view K (1:G)).symm
  · exact p.out_eq

def action (K : Sg X) (x : G) (p : View K G) := Branch.view K (x*sectionRep K p)

theorem left_cosets (K : Sg X) (x y : G) :
    action K x (Branch.view K y) = Branch.view K (x*y) := by
  apply view_eq.mpr
  have q := view_eq.mp (resolves K (Branch.view K y))
  change (x.val * _)⁻¹ * (x.val*y.val) ∈ K
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  exact q

theorem action_mul (K : Sg X) (x y : G) (p : View K G) :
    action K (x*y) p = action K x (action K y p) := by
  unfold action at *
  rw [mul_assoc]
  exact (left_cosets K x (y*sectionRep K p)).symm

theorem action_one (K : Sg X) (p : View K G) : action K (1:G) p = p := by
  rw [action,one_mul,resolves]

def rewriteLetter (K : Sg X) (x : G) (p : View K G) : K :=
  ⟨(sectionRep K (action K x p)).val⁻¹ * (x.val*(sectionRep K p).val),
    view_eq.mp (resolves K (Branch.view K (x*sectionRep K p)))⟩

theorem word_mul (K : Sg X) (x y : G) (p : View K G) :
    rewriteLetter K (x*y) p = rewriteLetter K x (action K y p) * rewriteLetter K y p := by
  apply Subtype.ext
  simp only [rewriteLetter,action_mul,Subgroup.coe_mul,mul_assoc, mul_inv_cancel_left]

theorem word_one (K : Sg X) (p : View K G) : rewriteLetter K (1:G) p = 1 := by
  apply Subtype.ext
  simp [rewriteLetter,action_one]

theorem word_inv (K : Sg X) (x : G) (p : View K G) :
    rewriteLetter K x⁻¹ p = (rewriteLetter K x (action K x⁻¹ p))⁻¹ := by
  have h := word_mul K x x⁻¹ p
  rw [mul_inv_cancel,word_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem word_loop (x : G) (h : x.val ∈ K) :
    (rewriteLetter K x (Branch.view K (1:G))).val = x.val := by
  have e : Branch.view K x = Branch.view K (1:G) := by
    symm
    rw [view_eq,Subgroup.coe_one,inv_one,one_mul]
    exact h
  simp [rewriteLetter,left_cosets,e,sectionRep]

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Schreier -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} {G K : Sg X} {r c : ℕ}

def rewriteAlphabet (K : Sg X) (f : Fin r → G) :=
  fun p : Fin r × View K G => rewriteLetter K (f p.1) p.2

theorem rewriteWord (K : Sg X) (f : Fin r → G) {x : G}
    (h : x ∈ Subgroup.closure (Set.range f)) (p : View K G) :
    rewriteLetter K x p ∈ Subgroup.closure (Set.range (rewriteAlphabet K f)) := by
  induction h using Subgroup.closure_induction generalizing p with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact Subgroup.subset_closure ⟨(i,p),rfl⟩
  | one => rw [word_one];exact Subgroup.one_mem _
  | mul x y _ _ hx hy =>
    rw [word_mul]
    exact Subgroup.mul_mem _ (hx _) (hy _)
  | inv x _ hx =>
    rw [word_inv]
    exact Subgroup.inv_mem _ (hx _)

theorem finite_index_tuple [Finite X] (k : K ≤ G) (h : G ⊓ level X c ≤ K)
    (f : Fin r → G) (gf : Generates f) :
    ∃ s, ∃ g : Fin s → K, Generates g := by
  have : Finite (View K G) := Nat.finite_of_card_ne_zero (finite_of_over h)
  let e := (Finite.equivFin (Fin r × View K G)).symm
  let t : Fin (Nat.card (Fin r × View K G)) → K := fun i => rewriteAlphabet K f (e i)
  have sub : Subgroup.closure (Set.range (rewriteAlphabet K f)) ≤
      Subgroup.closure (Set.range t) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    apply Subgroup.subset_closure
    exact ⟨e.symm i,by unfold t;rw [Equiv.apply_symm_apply]⟩
  refine ⟨_,t,?_⟩
  intro x hx n
  obtain ⟨_,⟨a,ha,rfl⟩,p⟩ := gf (k hx) (max n c)
  have y : a.val⁻¹*x ∈ level X c := fun w hw => p w (hw.trans (le_max_right _ _))
  have u := K.mul_mem hx (K.inv_mem (h ⟨G.mul_mem (G.inv_mem a.property) (k hx),y⟩))
  have ka : a.val ∈ K := by simpa using u
  have w := sub (rewriteWord K f ha (Branch.view K (1:G)))
  exact ⟨a.val,⟨_,w,word_loop a ka⟩,fun v hv => p v (hv.trans (le_max_left _ _))⟩

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Main -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} [Finite X] {K G : Sg X} {r c : ℕ}

/-- A pair for every normal filtration at once, assuming finite generation
only for the ambient regular branch group. -/
theorem all_filtrations (T : System G K c) (hd : 2 ≤ Nat.card X)
    (v : Fin r → G) (gen : Generates v) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η < 1 ∧
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∃ f : Fin 2 → Aut X, span f ≤ G ∧
      (∀ N : Sg X, Kernel G N → Bracket N G (span f) α (C*mass N G^(1-η))) ∧
      ∀ N : ℕ → Sg X, Filtration G N →
        Strong N G (span f) α ∧ Strong N G (hull ⁅span f,span f⁆) α := by
  obtain ⟨s,g,h⟩ := finite_index_tuple T.sub T.deep v gen
  exact regular T hd g h

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Core -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} {G K : Sg X} {r : ℕ}

theorem open_closure (fin : K.relIndex G ≠ 0) :
    ∃ m, G ⊓ level X m ≤ hull K := by
  have : Finite (View K G) := Nat.finite_of_card_ne_zero fin
  have h (p : View K G) : ∃ m : ℕ, ∀ x : G, Branch.view K x = p →
      x.val ∈ level X m → sample p ∈ hull K := by
    by_contra! e
    apply (e 0).choose_spec.2.2
    intro n
    obtain ⟨x,b,a,_⟩ := e n
    have u : (sample p)⁻¹ * x.val ∈ K := by rw [← b]; exact sample_view x K
    refine ⟨_,K.inv_mem u,?_⟩
    change (((sample p)⁻¹*x.val)⁻¹)⁻¹ * sample p ∈ level X n
    rw [inv_inv,mul_assoc]
    have w := Subgroup.Normal.conj_mem (H := level X n)
      x.val a ((sample p)⁻¹)
    rwa [inv_inv,mul_assoc] at w
  choose m hm using h
  obtain ⟨n,b⟩ := (Set.finite_range m).bddAbove
  refine ⟨n,?_⟩
  rintro x ⟨g,t⟩
  let y : G := ⟨x,g⟩
  have p := hm (Branch.view K y) y rfl (level_le (b (Set.mem_range_self _)) t)
  have q := (hull K).mul_mem p (into_hull K (sample_view y K))
  simpa using q

def normal_part (G K : Sg X) : Sg X where
  carrier := {x | ∀ g ∈ G, g*x*g⁻¹ ∈ K}
  one_mem' := fun g _ => by simp
  mul_mem' := by
    intro x y a b g h
    simpa only [mul_assoc,inv_mul_cancel_left] using K.mul_mem (a g h) (b g h)
  inv_mem' := by
    intro x a g h
    simpa only [mul_inv_rev,inv_inv,mul_assoc] using K.inv_mem (a g h)

theorem normalize (cl : hull G ≤ G) (s : ∀ ⦃a⦄, a ∈ G → ∀ x, sectionAt a x ∈ G)
    (t : Transitive G) (e : K ≤ G) (f : K.relIndex G ≠ 0)
    (copy : ∀ x, ∀ ⦃a⦄, a ∈ K → box x a ∈ K) :
    ∃ c, System G (normal_part G (hull K)) c := by
  obtain ⟨c,dep⟩ := open_closure f
  have all (v : List X) : ∀ a ∈ K, place v a ∈ K := by
    intro a ha
    induction v with
    | nil => exact ha
    | cons x v ih => exact copy x ih
  refine ⟨c,?_,?_,cl,?_,s,t,?_⟩
  · intro x h
    have u : x ∈ hull K := by simpa using h 1 G.one_mem
    exact cl (hull_mono e u)
  · intro g hg x h y hy
    simpa only [mul_inv_rev,mul_assoc] using h (y*g) (G.mul_mem hy hg)
  · rintro x ⟨hx,h⟩ g hg
    exact dep ⟨stable_self G hg hx,Subgroup.Normal.conj_mem (H := level X c) x h g⟩
  · intro x a ha g hg
    change g * place [x] a * g⁻¹ ∈ hull K
    rw [place_conj]
    exact hull_place (all _) (ha _ (s hg x))

/-- No assumptions on the normality, closedness or number of generators
of the given finite-index branching subgroup. -/
theorem regular_branch [Finite X] (cl : hull G ≤ G)
    (s : ∀ ⦃a⦄, a ∈ G → ∀ x, sectionAt a x ∈ G) (t : Transitive G)
    (e : K ≤ G) (f : K.relIndex G ≠ 0)
    (copy : ∀ x, ∀ ⦃a⦄, a ∈ K → box x a ∈ K)
    (hd : 2 ≤ Nat.card X)
    (v : Fin r → G) (gen : Generates v) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η < 1 ∧
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∃ f : Fin 2 → Aut X, span f ≤ G ∧
      (∀ N : Sg X, Kernel G N → Bracket N G (span f) α (C*mass N G^(1-η))) ∧
      ∀ N : ℕ → Sg X, Filtration G N →
        Strong N G (span f) α ∧ Strong N G (hull ⁅span f,span f⁆) α := by
  obtain ⟨c,T⟩ := normalize cl s t e f copy
  exact all_filtrations T hd v gen

end Weak
end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.Weak.resolves
#print axioms PatternCharacters.RegularTree.Branch.Weak.left_cosets
#print axioms PatternCharacters.RegularTree.Branch.Weak.action_mul
#print axioms PatternCharacters.RegularTree.Branch.Weak.action_one
#print axioms PatternCharacters.RegularTree.Branch.Weak.word_mul
#print axioms PatternCharacters.RegularTree.Branch.Weak.word_one
#print axioms PatternCharacters.RegularTree.Branch.Weak.word_inv
#print axioms PatternCharacters.RegularTree.Branch.Weak.word_loop
#print axioms PatternCharacters.RegularTree.Branch.Weak.rewriteWord
#print axioms PatternCharacters.RegularTree.Branch.Weak.finite_index_tuple
#print axioms PatternCharacters.RegularTree.Branch.Weak.all_filtrations
#print axioms PatternCharacters.RegularTree.Branch.Weak.open_closure
#print axioms PatternCharacters.RegularTree.Branch.Weak.normalize
#print axioms PatternCharacters.RegularTree.Branch.Weak.regular_branch
