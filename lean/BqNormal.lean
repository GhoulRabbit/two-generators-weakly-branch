import BqDecoder
import BqOpen
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch

variable {X : Type}

variable {H K J : Sg X} {r : ℕ}

theorem commuting_gen {M A : Type} [Group M] [Group A] (p : M →* A)
    (f : Fin r → M) (hg : ∀ i j, Commute (p (f i)) (p (f j)))
    {x y : M} (hx : x ∈ Subgroup.closure (Set.range f))
    (hy : y ∈ Subgroup.closure (Set.range f)) : Commute (p x) (p y) := by
  have h (i : Fin r) : Commute (p (f i)) (p y) := by
    induction hy using Subgroup.closure_induction with
    | mem y h => obtain ⟨j,rfl⟩ := h;exact hg i j
    | one => rw [map_one];exact Commute.one_right _
    | mul a b _ _ ha hb => rw [map_mul];exact ha.mul_right hb
    | inv a _ ha => rw [map_inv];exact ha.inv_right
  induction hx using Subgroup.closure_induction with
  | mem x g => obtain ⟨i,rfl⟩ := g;exact h i
  | one => rw [map_one];exact Commute.one_left _
  | mul a b _ _ ha hb => rw [map_mul];exact ha.mul_left hb
  | inv a _ ha => rw [map_inv];exact ha.inv_left

theorem comm_span {v : List X} (f : Fin r → K)
    (stable : ∀ a ∈ K, ∀ b : Aut X, place v b ∈ J → place v (tilt a b) ∈ J)
    (cg : ∀ i j, place v ⁅(f i).val,(f j).val⁆ ∈ J)
    {x y : K} (hx : x ∈ Subgroup.closure (Set.range f))
    (hy : y ∈ Subgroup.closure (Set.range f)) : place v ⁅x.val,y.val⁆ ∈ J := by
  let M := (J.comap (putAt v)).subgroupOf K
  have : M.Normal := by
    constructor
    intro a ha b
    exact stable _ b.property a.val ha
  let p := QuotientGroup.mk' M
  have test (a b : K) : Commute (p a) (p b) ↔ place v ⁅a.val,b.val⁆ ∈ J := by
    rw [← commutatorElement_eq_one_iff_commute,← map_commutatorElement]
    exact QuotientGroup.eq_one_iff _
  exact (test x y).mp (commuting_gen p f (fun i j => (test _ _).mpr (cg i j)) hx hy)

theorem Agreement.bracket {a b x y : Aut X} {n : ℕ}
    (h : Agreement n a x) (k : Agreement n b y) :
    Agreement n ⁅a,b⁆ ⁅x,y⁆ := ((h.mul k).mul h.inv).mul k.inv

theorem derived_span {v : List X} (f : Fin r → K) (gen : Generates f)
    (stable : ∀ a ∈ K, ∀ b : Aut X, place v b ∈ J → place v (tilt a b) ∈ J)
    (cg : ∀ i j, place v ⁅(f i).val,(f j).val⁆ ∈ J)
    {x : Aut X} (hx : x ∈ hull ⁅K,K⁆) : place v x ∈ hull J := by
  have e : ⁅K,K⁆ ≤ (hull J).comap (putAt v) := by
    apply Subgroup.commutator_le.mpr
    intro a ha b hb n
    obtain ⟨_,⟨u,hu,rfl⟩,p⟩ := gen ha n
    obtain ⟨_,⟨w,hw,rfl⟩,q⟩ := gen hb n
    exact ⟨_,comm_span f stable cg hu hw,(p.bracket q).place_at v⟩
  exact hull_hull J (hull_place (H := ⁅K,K⁆) (J := hull J) (v := v) (fun _ h => e h) hx)

variable {I : Type} {s : I → List X} {G : Sg X} {c n m : ℕ}
    {z : Row X n} {g : Aut X} [Finite X]

theorem conductor_invariant (T : System G K c) {h : Antichain s}
    (d : Conductor h K H) (x : I) (w : List X) :
    ∀ a ∈ K, ∀ b : Aut X, place (s x ++ w) b ∈ ⁅H,H⁆ →
      place (s x ++ w) (tilt a b) ∈ ⁅H,H⁆ := by
  intro a ha b hb
  rw [place_append,place_turn,conductor_turn d x (T.localize w ha)]
  rwa [place_append] at hb

theorem decode_span (T : System G K c) (h : Antichain s) (f : Fin r → K)
    (gen : Generates f) (hg : g ∈ K) (L : Long r g z)
    {id : I → ℕ} (inj : Function.Injective id)
    (d : Conductor h K H)
    (recv : signal (z := z) h m id (marker f g z) ∈ H) (x : I) (w : Row X m)
    {a : Aut X} (ha : a ∈ hull ⁅K,K⁆) :
    place (s x ++ (w.val ++ path z.val (id x+1))) a ∈ hull ⁅H,H⁆ := by
  apply derived_span f gen (conductor_invariant T d x _) _ ha
  intro i j
  rw [place_append]
  exact retrieve_all T h f hg L inj d recv x w i j

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.commuting_gen
#print axioms PatternCharacters.RegularTree.Branch.comm_span
#print axioms PatternCharacters.RegularTree.Branch.Agreement.bracket
#print axioms PatternCharacters.RegularTree.Branch.derived_span
#print axioms PatternCharacters.RegularTree.Branch.conductor_invariant
#print axioms PatternCharacters.RegularTree.Branch.decode_span
