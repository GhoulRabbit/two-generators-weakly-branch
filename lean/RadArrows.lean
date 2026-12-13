import RadTower
noncomputable section
open scoped BigOperators
namespace PatternCharacters

namespace Tower

variable {G X : Type} [Group G] (T : Tower G X)

/-- Orbits of the first level. -/
def rel (H : T.Rooms) : Setoid X where
  r x y := ∃ a ∈ H.val, T.root a x = y
  iseqv := {
    refl := fun x => ⟨1,H.val.one_mem,by simp⟩
    symm := by
      rintro x _ ⟨a,ha,rfl⟩
      exact ⟨a⁻¹,H.val.inv_mem ha,by simp⟩
    trans := by
      rintro x _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
      exact ⟨b*a,H.val.mul_mem hb ha,by simp⟩ }

def base (H : T.Rooms) (x : X) := (Quotient.mk (T.rel H) x).out

theorem base_const (H : T.Rooms) {g : G} (hg : g ∈ H.val) (x : X) :
    T.base H (T.root g x) = T.base H x := by
  have h : Quotient.mk (T.rel H) x = Quotient.mk (T.rel H) (T.root g x) :=
    Quotient.sound ⟨g,hg,rfl⟩
  exact congrArg Quotient.out h.symm

theorem bridge (H : T.Rooms) (x : X) :
    ∃ u ∈ H.val, T.root u (T.base H x) = x :=
  @Quotient.exact X (T.rel H) _ _ (Quotient.out_eq (Quotient.mk (T.rel H) x))

def rep (H : T.Rooms) (x : X) := (T.bridge H x).choose

theorem rep_mem (H : T.Rooms) (x : X) : T.rep H x ∈ H.val :=
  (T.bridge H x).choose_spec.1

theorem rep_map (H : T.Rooms) (x : X) : T.root (T.rep H x) (T.base H x) = x :=
  (T.bridge H x).choose_spec.2

def loopAt (H : T.Rooms) (g : G) (x : X) :=
  (T.rep H (T.root g x))⁻¹ * g * T.rep H x

theorem loop_fixed (H : T.Rooms) {g : G} (hg : g ∈ H.val) (x : X) :
    T.root (T.loopAt H g x) (T.base H x) = T.base H x := by
  simp only [loopAt,map_mul,map_inv,Equiv.Perm.mul_apply,T.rep_map]
  rw [Equiv.Perm.inv_eq_iff_eq]
  exact ((congrArg (T.root (T.rep H (T.root g x))) (T.base_const H hg x).symm).trans
    (T.rep_map H _)).symm

def arrow (H : T.Rooms) (g : G) (x : X) := T.sec (T.loopAt H g x) (T.base H x)

theorem arrow_mem (H : T.Rooms) {g : G} (hg : g ∈ H.val) (x : X) :
    T.arrow H g x ∈ (T.child H (T.base H x)).val :=
  ⟨T.loopAt H g x,H.val.mul_mem (H.val.mul_mem (H.val.inv_mem (T.rep_mem H _)) hg)
    (T.rep_mem H x),T.loop_fixed H hg x,rfl⟩

theorem loop_comp (H : T.Rooms) (g h : G) (x : X) :
    T.loopAt H (g*h) x = T.loopAt H g (T.root h x) * T.loopAt H h x := by
  simp only [loopAt,map_mul,Equiv.Perm.mul_apply]
  group

theorem arrow_mul (H : T.Rooms) (g : G) {h : G} (hh : h ∈ H.val) (x : X) :
    T.arrow H (g*h) x = T.arrow H g (T.root h x) * T.arrow H h x := by
  simp only [arrow,T.loop_comp,T.sec_mul,T.loop_fixed H hh,T.base_const H hh]

theorem arrow_depth (H : T.Rooms) {g : G} {n : ℕ} (hg : g ∈ T.L (n+1)) (x : X) :
    T.arrow H g x ∈ T.L n := by
  have h : T.loopAt H g x ∈ T.L (n+1) := by
    rw [loopAt,((T.peel n g).mp hg).1,Equiv.Perm.one_apply]
    exact (T.normal _).conj_mem' g hg _
  exact ((T.peel _ _).mp h).2 _

theorem sec_inv (a : G) (x : X) :
    T.sec a⁻¹ (T.root a x) = (T.sec a x)⁻¹ := by
  have e := T.sec_mul a⁻¹ a x
  rw [inv_mul_cancel,T.sec_one] at e
  exact eq_inv_of_mul_eq_one_left e.symm

theorem arrow_base (H : T.Rooms) {x : X} {k : G} (hk : k ∈ T.L 0) :
    T.put (T.base H x) (T.arrow H (T.put x k) x) =
      (T.rep H x)⁻¹ * T.put x k * T.rep H x := by
  let u := T.rep H x
  have p := T.put_spec x hk
  have t := T.put_conj u⁻¹ x hk
  have he : T.root u⁻¹ x = T.base H x := by
    rw [map_inv,Equiv.Perm.inv_eq_iff_eq]
    exact (T.rep_map H x).symm
  rw [he,inv_inv] at t
  have hv := (T.normal 0).conj_mem k hk (T.sec u⁻¹ x)
  have e : T.loopAt H (T.put x k) x = u⁻¹ * T.put x k * u := by
    simp only [loopAt,p.1,Equiv.Perm.one_apply,u]
  rw [arrow,e,t,(T.put_spec (T.base H x) hv).2.1]

theorem arrow_other (H : T.Rooms) {x y : X} (hy : y ≠ x) {k : G} (hk : k ∈ T.L 0) :
    T.arrow H (T.put x k) y = 1 := by
  have p := T.put_spec x hk
  simp only [arrow,loopAt,p.1,Equiv.Perm.one_apply,T.sec_mul,T.rep_map,p.2.2 y hy]
  have h := T.sec_inv (T.rep H y) (T.base H y)
  rw [T.rep_map] at h
  rw [h, mul_one,inv_mul_cancel]

end Tower

end PatternCharacters
end

#print axioms PatternCharacters.Tower.base_const
#print axioms PatternCharacters.Tower.bridge
#print axioms PatternCharacters.Tower.rep_mem
#print axioms PatternCharacters.Tower.rep_map
#print axioms PatternCharacters.Tower.loop_fixed
#print axioms PatternCharacters.Tower.arrow_mem
#print axioms PatternCharacters.Tower.loop_comp
#print axioms PatternCharacters.Tower.arrow_mul
#print axioms PatternCharacters.Tower.arrow_depth
#print axioms PatternCharacters.Tower.sec_inv
#print axioms PatternCharacters.Tower.arrow_base
#print axioms PatternCharacters.Tower.arrow_other
