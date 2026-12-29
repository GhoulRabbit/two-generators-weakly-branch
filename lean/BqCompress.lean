import BqSpread
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch

variable {X : Type}

variable {I : Type} {s : I → List X} {G K H : Sg X} {c n m r : ℕ}

/-- Outside the chosen cylinders the group fixes every vertex. -/
def Local (s : I → List X) (H : Sg X) : Prop :=
  ∀ a ∈ H, ∀ w, (∀ i, ¬ s i <+: w) → act a w = w

theorem fixed_by_span (f : Fin r → Aut X) (w : List X) (e : ∀ i, act (f i) w = w)
    {a : Aut X} (ha : a ∈ span f) : act a w = w := by
  obtain ⟨b,hb,u⟩ := ha w.length
  rw [← eq_level u w le_rfl]
  clear u
  induction hb using Subgroup.closure_induction with
  | mem b h => obtain ⟨i,rfl⟩ := h;exact e _
  | one => rfl
  | mul a b _ _ ha hb => rw [act_mul,hb,ha]
  | inv a _ ha => rw [act_inv,Equiv.Perm.inv_eq_iff_eq,ha]

variable [Finite X]

theorem installed_local (h : Antichain s) (f : Fin r → K) (b : I → Aut X) :
    Local s (span (install h f (patch h b))) := by
  intro a ha w hw
  apply fixed_by_span _ _ _ ha
  intro i
  refine Fin.cases ?_ ?_ i
  · exact (patched h b).2 w (fun i _ => hw i)
  · intro j
    rw [install,Fin.cases_succ]
    exact (patched h (fun _ => (f j).val)).2 w (fun i _ => hw i)

def Fills (s : I → List X) (id : I → ℕ) (m n : ℕ) (K H : Sg X) : Prop :=
  ∀ i, ∀ u : List X, m+n*(id i+1) ≤ u.length →
    ∀ b ∈ hull ⁅K,K⁆, place (s i ++ u) b ∈ hull ⁅H,H⁆

theorem single_signal (T : System G K c) (h : Antichain s)
    {id : I → ℕ} (inj : Function.Injective id) (f : Fin r → K) (gen : Generates f)
    (free : FreeBelow K m) {g : Aut X} (hg : g ∈ K) {z : Row X n} (L : Long r g z) :
    ∃ y : Fin (r+1) → Aut X, span y ≤ K ∧ Local s (span y) ∧
      Fills s id m n K (span y) := by
  let a := signal (z := z) h m id (marker f g z)
  let y := install h f a
  have d := install_conducts h f gen a
  refine ⟨y,install_in T h f (signal_in T h m id (marker_mem T f hg L)),
    installed_local h f _,?_⟩
  intro i u du b hb
  refine spread T d free i (path z.val (id i+1)) ?_ u ?_ hb
  · intro w t ht
    exact decode_span T h f gen hg L inj d (install_zero h f a) i w ht
  · rwa [path_len,z.property]

/-- The bound and the depths are chosen before the antichain. -/
theorem compress [Nonempty X] (T : System G K c) (d : 2 ≤ Nat.card X)
    (f : Fin r → K) (gen : Generates f) :
    ∃ m n : ℕ, ∀ {J : Type} {v : J → List X} {id : J → ℕ},
       Antichain v → Function.Injective id →
       ∃ y : Fin (r+1) → Aut X, span y ≤ K ∧ Local v (span y) ∧
         Fills v id m n K (span y) := by
  obtain ⟨m,free⟩ := stable_depth T
  obtain ⟨l,u,b,hb,move⟩ := T.mover d
  obtain ⟨g,hg,z,e⟩ := arbitrary_period T hb move (r+1)
  exact ⟨m,l*(r+1),fun {_} {_} {_} h hi => single_signal T h hi f gen free hg (z := z) e⟩

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.fixed_by_span
#print axioms PatternCharacters.RegularTree.Branch.installed_local
#print axioms PatternCharacters.RegularTree.Branch.single_signal
#print axioms PatternCharacters.RegularTree.Branch.compress
