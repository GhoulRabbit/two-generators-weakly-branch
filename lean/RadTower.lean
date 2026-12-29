import RadSubgroup
/-!
The first-level wreath recursion of a group. L n will be the stabilizer
at depth m+n.  A copy need only exist for elements of L 0.
-/
noncomputable section
open scoped BigOperators
namespace PatternCharacters

structure Tower (G X : Type) [Group G] where
  root : G →* Equiv.Perm X
  sec : G → X → G
  sec_one : ∀ x, sec 1 x = 1
  sec_mul : ∀ g h x, sec (g*h) x = sec g (root h x) * sec h x
  unique : ∀ g h, root g = root h → sec g = sec h → g = h
  L : ℕ → Subgroup G
  normal : ∀ n, (L n).Normal
  finite : ∀ n, (L n).FiniteIndex
  step : ∀ n, L (n+1) ≤ L n
  peel : ∀ n g, g ∈ L (n+1) ↔ root g = 1 ∧ ∀ x, sec g x ∈ L n
  localize : ∀ x (k : G), k ∈ L 0 →
    ∃ g : G, root g = 1 ∧ sec g x = k ∧ ∀ y, y ≠ x → sec g y = 1

namespace Tower

variable {G X : Type} [Group G] (T : Tower G X)

abbrev Rooms := {H : Subgroup G // T.L 0 ≤ H}

theorem below {m n : ℕ} (h : m ≤ n) : T.L n ≤ T.L m :=
  (antitone_nat_of_succ_le T.step) h

instance roomFinite : Finite T.Rooms := by
  have := T.normal 0
  have := T.finite 0
  let p := QuotientGroup.mk' (T.L 0)
  let m := fun i : T.Rooms => i.val.map p
  have hi (i : T.Rooms) : (m i).comap p = i.val := by
    apply Subgroup.comap_map_eq_self
    rw [show p.ker = T.L 0 from QuotientGroup.ker_mk' _]
    exact i.property
  refine Finite.of_injective (fun i : T.Rooms => (↑(m i) : Set (G ⧸ T.L 0))) ?_
  intro i j h
  exact Subtype.ext ((hi i).symm.trans ((congrArg (Subgroup.comap p)
    (SetLike.coe_injective h)).trans (hi j)))

open scoped Classical in
def put (x : X) (k : G) : G :=
  if hk : k ∈ T.L 0 then (T.localize x k hk).choose else 1

theorem put_spec (x : X) {k : G} (hk : k ∈ T.L 0) :
    T.root (T.put x k) = 1 ∧ T.sec (T.put x k) x = k ∧
      ∀ y, y ≠ x → T.sec (T.put x k) y = 1 := by
  rw [put,dite_eq_left hk]
  exact (T.localize x k hk).choose_spec

theorem put_mem (x : X) {n : ℕ} {k : G} (hk : k ∈ T.L n) :
    T.put x k ∈ T.L (n+1) := by
  have r := T.put_spec x (T.below (Nat.zero_le n) hk)
  apply (T.peel _ _).mpr
  refine ⟨r.1,?_⟩
  intro y
  by_cases e : y = x
  · rw [e,r.2.1]
    exact hk
  · rw [r.2.2 y e]
    exact (T.L n).one_mem

theorem put_in (H : T.Rooms) (x : X) {k : G} (hk : k ∈ T.L 0) :
    T.put x k ∈ H.val :=
  H.property (T.step 0 (T.put_mem x hk))

theorem put_mul (x : X) {k l : G} (hk : k ∈ T.L 0) (hl : l ∈ T.L 0) :
    T.put x (k*l) = T.put x k * T.put x l := by
  have a := T.put_spec x hk
  have b := T.put_spec x hl
  have c := T.put_spec x ((T.L 0).mul_mem hk hl)
  apply T.unique
  · rw [map_mul,a.1,b.1,c.1,one_mul]
  funext y
  rw [T.sec_mul,b.1,Equiv.Perm.one_apply]
  by_cases h : y = x
  · rw [h,c.2.1,a.2.1,b.2.1]
  · rw [c.2.2 y h,a.2.2 y h,b.2.2 y h,one_mul]

theorem put_conj (a : G) (x : X) {k : G} (hk : k ∈ T.L 0) :
    a * T.put x k * a⁻¹ =
      T.put (T.root a x) (T.sec a x * k * (T.sec a x)⁻¹) := by
  have p := T.put_spec x hk
  have q := T.put_spec (T.root a x) ((T.normal 0).conj_mem k hk (T.sec a x))
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply T.unique
  · rw [map_mul,map_mul,p.1,q.1,one_mul,mul_one]
  funext y
  rw [T.sec_mul,T.sec_mul,p.1,Equiv.Perm.one_apply]
  by_cases h : y = x
  · rw [h,p.2.1,q.2.1]
    group
  · rw [p.2.2 y h,q.2.2 _ ((T.root a).injective.ne h),one_mul,mul_one]

def child (H : T.Rooms) (x : X) : T.Rooms := by
  let J : Subgroup G := {
    carrier := {k | ∃ g ∈ H.val, T.root g x = x ∧ T.sec g x = k}
    one_mem' := ⟨1,H.val.one_mem,by simp,T.sec_one x⟩
    mul_mem' := by
      rintro _ _ ⟨g,hg,rg,rfl⟩ ⟨h,hh,rh,rfl⟩
      exact ⟨g*h,H.val.mul_mem hg hh,by rw [map_mul,Equiv.Perm.mul_apply,rh,rg],
        by rw [T.sec_mul,rh]⟩
    inv_mem' := by
      rintro _ ⟨g,hg,rg,rfl⟩
      refine ⟨g⁻¹,H.val.inv_mem hg,?_,?_⟩
      · rw [map_inv,Equiv.Perm.inv_eq_iff_eq,rg]
      · have e := T.sec_mul g⁻¹ g x
        rw [inv_mul_cancel,T.sec_one,rg] at e
        exact eq_inv_of_mul_eq_one_left e.symm }
  refine ⟨J,?_⟩
  intro k hk
  have p := T.put_spec x hk
  exact ⟨T.put x k,T.put_in H x hk, by rw [p.1,Equiv.Perm.one_apply],p.2.1⟩

theorem child_invar (H : T.Rooms) (x : X) {χ : G → Torus} (h : AddOn H.val χ) :
    InvarOn (T.L 0) (T.child H x).val (fun k => χ (T.put x k)) := by
  constructor
  · intro k hk l hl
    dsimp only
    rw [T.put_mul x hk hl,h _ (T.put_in H _ hk) _ (T.put_in H _ hl)]
  · rintro _ ⟨a,ha,e,rfl⟩ k hk
    have t := T.put_conj a x hk
    rw [e] at t
    dsimp only
    rw [← t,h.invar ha (T.put_in H x hk)]

end Tower

end PatternCharacters
end

#print axioms PatternCharacters.Tower.below
#print axioms PatternCharacters.Tower.put_spec
#print axioms PatternCharacters.Tower.put_mem
#print axioms PatternCharacters.Tower.put_in
#print axioms PatternCharacters.Tower.put_mul
#print axioms PatternCharacters.Tower.put_conj
#print axioms PatternCharacters.Tower.child_invar
