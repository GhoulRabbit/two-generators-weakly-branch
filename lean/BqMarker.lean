import BqTilt
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters

private theorem perm_act_inv {Y : Type*} (a : Equiv.Perm Y) (x : Y) :
    a (a⁻¹ x) = x := a.apply_symm_apply x

namespace RegularTree
namespace Branch

variable {X : Type}

variable {r n c : ℕ} {G K : Sg X} {g : Aut X} {z : Row X n}

def slot (g : Aut X) (z : Row X n) (i : Fin r) : Row X n :=
  atRow (g^tick i) z

theorem slots (h : Long r g z) : Function.Injective (slot (r := r) g z) := by
  intro i j q
  exact tick_inject (long_distinct h (tick_bound i) (tick_bound j) (congrArg Subtype.val q))

def entry (f : Fin r → K) (g : Aut X) (z : Row X n) (i : Fin r) : Aut X :=
  tilt (readSection (g^tick i) z.val) (f i).val

def writes (f : Fin r → K) (g : Aut X) (z : Row X n) :=
  Function.extend (slot g z) (entry f g z) (fun _ => 1)

variable [Finite X]

def marker (f : Fin r → K) (g : Aut X) (z : Row X n) := layer (writes f g z)

theorem marker_mem (T : System G K c) (f : Fin r → K) (hg : g ∈ K) (h : Long r g z) :
    marker f g z ∈ K := by
  apply T.patch_in
  intro v
  by_cases e : ∃ i : Fin r, slot g z i = v
  · obtain ⟨i,rfl⟩ := e
    rw [writes,(slots h).extend_apply]
    exact T.stable (T.read (T.sub (K.pow_mem hg _)) _) (f i).property
  · rw [writes,Function.extend_apply' _ _ _ e]
    exact K.one_mem

theorem marker_hit (f : Fin r → K) (h : Long r g z) (i : Fin r) :
    readSection (marker f g z) (slot g z i).val = entry f g z i := by
  rw [marker,layer_at,writes,(slots h).extend_apply]

theorem marker_off (f : Fin r → K) {v : Row X n}
    (e : ¬∃ i : Fin r, slot g z i = v) : readSection (marker f g z) v.val = 1 := by
  rw [marker,layer_at,writes,Function.extend_apply' _ _ _ e]

theorem marker_zero (f : Fin r → K) (h : Long r g z) :
    readSection (marker f g z) z.val = 1 := by
  apply marker_off
  rintro ⟨i,e⟩
  exact move_small h (tick_pos i) (tick_bound i) (congrArg Subtype.val e)

omit [Finite X] in
theorem one_pair (h : Long r g z) {i j p q : Fin r} (e : j < i)
    (u : act (g^(tick i - tick j)) (slot g z q).val = (slot g z p).val) :
    p = i ∧ q = j := by
  have a : tick i - tick j + tick q < 2^(r+1) := by
    rw [pow_succ']
    have := tick_size i
    have := tick_size q
    omega
  apply tick_eq e
  apply long_distinct h (tick_bound p) a
  rw [pow_add,act_mul]
  exact u.symm

theorem shifted_hit (f : Fin r → K) (h : Long r g z) {i j : Fin r} (e : j < i) :
    readSection (tilt (g^(tick i - tick j)) (marker f g z)) (slot g z i).val =
      tilt (readSection (g^tick i) z.val) (f j).val := by
  let a := g^(tick i - tick j)
  have ea : a * g^tick j = g^tick i := by
    dsimp [a]
    rw [← pow_add,Nat.sub_add_cancel (tick_mono e).le]
  have ee : act a (slot g z j).val = (slot g z i).val := by
    change act a (act (g^tick j) z.val) = act (g^tick i) z.val
    rw [← act_mul,ea]
  have p := turn_section (show marker f g z ∈ level X n from layer_le _) a (slot g z j)
  rw [ee,marker_hit f h,entry,tilt_chain] at p
  have u := read_mul a (g^tick j) z.val
  rw [ea] at u
  rw [u]
  exact p

theorem shifted_zero (f : Fin r → K) (h : Long r g z) {i j : Fin r} (e : j < i)
    (v : Row X n) (ne : v ≠ slot g z i) :
    ⁅readSection (marker f g z) v.val,
      readSection (tilt (g^(tick i - tick j)) (marker f g z)) v.val⁆ = 1 := by
  let a := g^(tick i - tick j)
  by_cases u : ∃ p : Fin r, slot g z p = v
  · obtain ⟨p,rfl⟩ := u
    have d : readSection (tilt a (marker f g z)) (slot g z p).val = 1 := by
      by_contra q
      have n := turn_snapshot (show marker f g z ∈ level X _ from layer_le _) a (slot g z p) q
      apply n
      apply marker_off (v := atRow a⁻¹ (slot g z p))
      rintro ⟨j',ej⟩
      have x : act a (slot g z j').val = (slot g z p).val := by
        rw [ej]
        exact perm_act_inv (act a) _
      exact ne (congrArg (slot g z) (one_pair h e x).1)
    change ⁅_,readSection (tilt a _) _⁆ = 1
    rw [d]
    simp [commutatorElement_def]
  · rw [marker_off f u]
    simp [commutatorElement_def]

theorem marker_read (f : Fin r → K) (h : Long r g z) {i j : Fin r} (e : j < i) :
    ⁅marker f g z,tilt (g^(tick i - tick j)) (marker f g z)⁆ =
      tilt (g^tick i) (place z.val ⁅(f i).val,(f j).val⁆) := by
  have ha : marker f g z ∈ level X n := layer_le _
  have hb := tilt_st ha (g^(tick i - tick j))
  rw [turn_place]
  apply at_single (comm_level ha hb) (slot g z i)
  · rw [section_comm ha hb,marker_hit f h,shifted_hit f h e,entry,tilt_comm]
  · intro v hv
    rw [section_comm ha hb]
    exact shifted_zero f h e v hv

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.slots
#print axioms PatternCharacters.RegularTree.Branch.marker_mem
#print axioms PatternCharacters.RegularTree.Branch.marker_hit
#print axioms PatternCharacters.RegularTree.Branch.marker_off
#print axioms PatternCharacters.RegularTree.Branch.marker_zero
#print axioms PatternCharacters.RegularTree.Branch.one_pair
#print axioms PatternCharacters.RegularTree.Branch.shifted_hit
#print axioms PatternCharacters.RegularTree.Branch.shifted_zero
#print axioms PatternCharacters.RegularTree.Branch.marker_read
