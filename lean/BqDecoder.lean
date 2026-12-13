import BqDepth
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters
namespace RegularTree
namespace Branch

variable {X : Type}

variable {I : Type} {s : I → List X} {r n c m : ℕ} {K G H : Sg X}
    {z : Row X n} {g : Aut X} [Finite X]

def diagonal (h : Antichain s) : Aut X →* Aut X :=
  MonoidHom.mk' (fun a => patch h (fun _ => a)) (fun a b =>
    map_mul (patch h) (fun _ => a) (fun _ => b))

theorem diag_action (h : Antichain s) (x : I) (a b : Aut X) :
    tilt (diagonal h a) (place (s x) b) = place (s x) (tilt a b) := by
  have p := (patched h (fun _ => a)).within (Set.mem_univ x)
  rw [turn_place]
  change place (act (patch h (fun _ => a)) (s x)) _ = _
  simp only [diagonal,MonoidHom.mk'_apply,p.1,p.2]

def signal {z : Row X n} (h : Antichain s) (m : ℕ) (id : I → ℕ) (a : Aut X) :=
  patch h (fun i => layer (fun _ : Row X m => place (path z.val (id i)) a))

theorem signal_in (T : System G K c) (h : Antichain s) (m : ℕ) (id : I → ℕ)
    {a : Aut X} (e : a ∈ K) : signal (z := z) h m id a ∈ K :=
  T.patch_in h fun _ => T.patch_in Antichain.row (fun _ => T.localize _ e)

/-- The first r generators give a diagonal copy of K. A single
    additional signal suffices simultaneously for every index. -/
theorem decode (h : Antichain s) (f : Fin r → K) (L : Long r g z)
    {id : I → ℕ} (inj : Function.Injective id) (x : I) (w : Row X m)
    {i j : Fin r} (lt : j < i) :
    query (signal (z := z) h m id (marker f g z))
      (diagonal h (place w.val (place (path z.val (id x)) (g^(tick i - tick j))))) =
    place (s x) (place w.val (tilt (place (path z.val (id x)) (g^tick i))
      (place (path z.val (id x+1)) ⁅(f i).val,(f j).val⁆))) := by
  rw [signal,diagonal,MonoidHom.mk'_apply,patch_query,← patch_single h x]
  congr 1
  funext y
  dsimp only
  rw [row_query]
  by_cases e : y = x
  · rw [if_pos e,e,hit_query f L lt]
  · rw [if_neg e,depth_query f L lt _ _ (inj.ne e),place_one]

def Conductor (h : Antichain s) (K H : Sg X) : Prop :=
  ∀ a ∈ K, diagonal h a ∈ H

theorem conductor_turn {h : Antichain s} (d : Conductor h K H)
    (x : I) {a : Aut X} (e : a ∈ K) (b : Aut X) :
    place (s x) (tilt a b) ∈ ⁅H,H⁆ ↔ place (s x) b ∈ ⁅H,H⁆ := by
  rw [← diag_action h,toggle (d _ e)]

theorem retrieve (T : System G K c) (h : Antichain s) (f : Fin r → K)
    (hg : g ∈ K) (L : Long r g z)
    {id : I → ℕ} (inj : Function.Injective id)
    (d : Conductor h K H)
    (recv : signal (z := z) h m id (marker f g z) ∈ H) (x : I) (w : Row X m)
    {i j : Fin r} (lt : j < i) :
    place (s x) (place (w.val ++ path z.val (id x+1)) ⁅(f i).val,(f j).val⁆) ∈ ⁅H,H⁆ := by
  have a := d _ (T.localize w.val (T.localize (path z.val (id x)) (K.pow_mem hg (tick i - tick j))))
  have b := Subgroup.commutator_mem_commutator recv (turn_mem a recv)
  have zq := decode h f L inj x w lt
  unfold query at zq
  rw [zq,place_turn,conductor_turn d x (T.localize _ (T.localize _ (K.pow_mem hg _)))] at b
  rw [place_append]
  exact b

theorem retrieve_all (T : System G K c) (h : Antichain s) (f : Fin r → K)
    (hg : g ∈ K) (L : Long r g z)
    {id : I → ℕ} (inj : Function.Injective id)
    (d : Conductor h K H)
    (recv : signal (z := z) h m id (marker f g z) ∈ H) (x : I) (w : Row X m)
    (i j : Fin r) :
    place (s x) (place (w.val ++ path z.val (id x+1)) ⁅(f i).val,(f j).val⁆) ∈ ⁅H,H⁆ := by
  rcases lt_trichotomy i j with e|e|e
  · have u := (⁅H,H⁆ : Sg X).inv_mem (retrieve T h f hg L inj d recv x w e)
    simpa only [← place_inv,commutatorElement_def,mul_inv_rev,inv_inv,mul_assoc] using u
  · rw [e]
    simp [commutatorElement_def]
    exact Subgroup.one_mem _
  · exact retrieve T h f hg L inj d recv x w e

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.diag_action
#print axioms PatternCharacters.RegularTree.Branch.signal_in
#print axioms PatternCharacters.RegularTree.Branch.decode
#print axioms PatternCharacters.RegularTree.Branch.conductor_turn
#print axioms PatternCharacters.RegularTree.Branch.retrieve
#print axioms PatternCharacters.RegularTree.Branch.retrieve_all
