import BqNormal
import BqCapacity
import BqOrbits
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch

variable {X : Type}

variable {I : Type} {s : I → List X} {G K H : Sg X} {c r n m : ℕ}

theorem parts (v : List X) (n : ℕ) (h : n ≤ v.length) :
    ∃ w : Row X n, ∃ u : List X, v = w.val ++ u :=
  ⟨⟨v.take n,by rw [List.length_take];omega⟩,v.drop n,(List.take_append_drop _ _).symm⟩

theorem derived_closed_le (h : hull K ≤ K) : hull ⁅K,K⁆ ≤ K :=
  (hull_mono (der_le K)).trans h

variable [Finite X]

theorem carry (T : System G K c) {h : Antichain s} (d : Conductor h K H)
    (x : I) {v w : List X} {g : Aut X} (hg : g ∈ K) (e : act g v = w)
    (earlier : ∀ a ∈ hull ⁅K,K⁆, place (s x ++ v) a ∈ hull ⁅H,H⁆)
    {a : Aut X} (ha : a ∈ hull ⁅K,K⁆) :
    place (s x ++ w) a ∈ hull ⁅H,H⁆ := by
  let q := readSection g v
  have hq : q ∈ G := T.read (T.sub hg) _
  have z := earlier _ (T.stable.derived.close (G.inv_mem hq) ha)
  have u : tilt (diagonal h g) (place (s x ++ v) (q⁻¹ * a * q⁻¹⁻¹)) ∈ hull ⁅H,H⁆ :=
    (stable_self H).derived.close (d g hg) z
  rw [place_append,diag_action,turn_place,e] at u
  change place _ (place w (q * (q⁻¹ * a * q⁻¹⁻¹) * q⁻¹)) ∈ hull ⁅H,H⁆ at u
  rw [place_append]
  simpa [mul_assoc] using u

theorem spread (T : System G K c) {h : Antichain s} (d : Conductor h K H)
    (free : FreeBelow K m) (x : I) (z : List X)
    (source : ∀ w : Row X m, ∀ a ∈ hull ⁅K,K⁆,
      place (s x ++ (w.val ++ z)) a ∈ hull ⁅H,H⁆)
    (v : List X) (dv : m+z.length ≤ v.length) {a : Aut X} (ha : a ∈ hull ⁅K,K⁆) :
    place (s x ++ v) a ∈ hull ⁅H,H⁆ := by
  obtain ⟨w,u,rfl⟩ := parts v m (by omega)
  rw [List.length_append,w.property] at dv
  obtain ⟨y,b,rfl⟩ := parts u z.length (by omega)
  obtain ⟨g,hg,e⟩ := free w z y.val y.property.symm
  have p := carry T d x hg e (source w) (revives T b ha)
  rw [← List.append_assoc w.val,← List.append_assoc,place_append (s x ++ _)]
  exact p

def span {r : ℕ} (f : Fin r → Aut X) := hull (Subgroup.closure (Set.range f))

def install (h : Antichain s) (f : Fin r → K) (a : Aut X) : Fin (r+1) → Aut X :=
  Fin.cases a (fun i => diagonal h (f i).val)

theorem install_zero (h : Antichain s) (f : Fin r → K) (a : Aut X) :
    a ∈ span (install h f a) :=
  into_hull _ (Subgroup.subset_closure ⟨0,rfl⟩)

theorem install_in (T : System G K c) (h : Antichain s) (f : Fin r → K)
    {a : Aut X} (ha : a ∈ K) : span (install h f a) ≤ K := by
  apply le_trans _ T.closed
  apply hull_mono
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,rfl⟩
  refine Fin.cases ?_ ?_ i
  · exact ha
  · intro j
    exact T.patch_in h (fun _ => (f j).property)

theorem diag_agree (h : Antichain s) {a b : Aut X} (e : Agreement n a b) :
    Agreement n (diagonal h a) (diagonal h b) := by
  apply ext_level
  intro w hw
  by_cases q : ∃ i, s i <+: w
  · obtain ⟨i,u,rfl⟩ := q
    rw [List.length_append] at hw
    change act (patch h (fun _ => a)) _ = act (patch h (fun _ => b)) _
    rw [patch_on,patch_on]
    exact congrArg (s i ++ ·) (eq_level e _ (by omega))
  · push Not at q
    exact ((patched h (fun _ => a)).2 w (fun i _ => q i)).trans
      ((patched h (fun _ => b)).2 w (fun i _ => q i)).symm

theorem install_conducts (h : Antichain s) (f : Fin r → K) (gen : Generates f) (a : Aut X) :
    Conductor h K (span (install h f a)) := by
  let Q := Subgroup.closure (Set.range (install h f a))
  have sub : Subgroup.closure (Set.range f) ≤ Q.comap ((diagonal h).comp K.subtype) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact Subgroup.subset_closure ⟨i.succ,by simp [install,MonoidHom.comp_apply]⟩
  intro b hb n
  obtain ⟨_,⟨u,hu,rfl⟩,e⟩ := gen hb n
  exact ⟨diagonal h u.val,sub hu,diag_agree h e⟩

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.parts
#print axioms PatternCharacters.RegularTree.Branch.derived_closed_le
#print axioms PatternCharacters.RegularTree.Branch.carry
#print axioms PatternCharacters.RegularTree.Branch.spread
#print axioms PatternCharacters.RegularTree.Branch.install_zero
#print axioms PatternCharacters.RegularTree.Branch.install_in
#print axioms PatternCharacters.RegularTree.Branch.diag_agree
#print axioms PatternCharacters.RegularTree.Branch.install_conducts
