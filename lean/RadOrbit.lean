import RadArrows
noncomputable section
open scoped BigOperators
namespace PatternCharacters

namespace Tower

variable {G X : Type} [Group G] (T : Tower G X)


variable [Fintype X]

theorem assembled (H : T.Rooms) {f : G → Torus} (hf : AddOn H.val f)
    (hz : ∀ x k, k ∈ T.L 0 → f (T.put x k) = 0) :
    Kills (T.L 1) f := by
  classical
  suffices step : ∀ s : Finset X, ∀ a ∈ T.L 1, (∀ j ∉ s, T.sec a j = 1) → f a = 0 by
    exact fun g hg => step Finset.univ g hg (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro g hg h
    have r := ((T.peel 0 g).mp hg).1
    have e : g = 1 := T.unique g 1 (r.trans (map_one T.root).symm)
      (funext fun x => (h x (by simp)).trans (T.sec_one x).symm)
    rw [e,hf.one]
  | @insert x s hx ih =>
    intro g hg h
    have p := (T.peel 0 g).mp hg
    let a := T.put x (T.sec g x)
    have ha : a ∈ T.L 1 := T.put_mem x (p.2 x)
    have pa := T.put_spec x (p.2 x)
    have ht (y : X) : T.sec (a⁻¹*g) y = (T.sec a y)⁻¹ * T.sec g y := by
      have e := T.sec_inv a y
      rw [show T.root a = 1 from pa.1,Equiv.Perm.one_apply] at e
      rw [T.sec_mul,p.1,Equiv.Perm.one_apply,e]
    have e := ih (a⁻¹*g) ((T.L 1).mul_mem ((T.L 1).inv_mem ha) hg) (by
      intro y hy
      rw [ht]
      by_cases t : y = x
      · rw [t,show T.sec a x = _ from pa.2.1,inv_mul_cancel]
      · rw [show T.sec a y = _ from pa.2.2 y t,h y (by simp [hy,t]),inv_one,one_mul])
    have ha' := H.property (T.step 0 ha)
    have hg' := H.property (T.step 0 hg)
    rw [hf _ (H.val.inv_mem ha') _ hg',hf.inv _ ha',
      show f a = 0 from hz x _ (p.2 x),neg_zero,zero_add] at e
    exact e

def transfer (H : T.Rooms) (ξ : X → G → Torus) (g : G) : Torus :=
  ∑ y, ξ (T.base H y) (T.arrow H g y)

theorem transfer_add (H : T.Rooms) {ξ : X → G → Torus}
    (hξ : ∀ x, AddOn (T.child H x).val (ξ x)) :
    AddOn H.val (T.transfer H ξ) := by
  intro g hg h hh
  unfold transfer
  conv_rhs => lhs; rw [← Equiv.sum_comp (T.root h) (fun x => ξ (T.base H x) (T.arrow H g x))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro x _
  have hs := T.arrow_mem H hg (T.root h x)
  rw [T.base_const H hh x] at hs
  rw [T.arrow_mul H g hh x, T.base_const H hh x, hξ _ _ hs _ (T.arrow_mem H hh x)]

theorem transfer_depth (H : T.Rooms) {ξ : X → G → Torus} {n : ℕ}
    (hξ : ∀ x, Kills (T.L n) (ξ x)) :
    Kills (T.L (n+1)) (T.transfer H ξ) := by
  intro g hg
  exact Finset.sum_eq_zero (fun x _ => hξ _ _ (T.arrow_depth H hg x))

theorem transfer_put (H : T.Rooms) {ξ : X → G → Torus}
    (hξ : ∀ x, AddOn (T.child H x).val (ξ x))
    {χ : G → Torus} (hχ : AddOn H.val χ)
    (agree : ∀ x k, k ∈ T.L 0 → ξ x k = χ (T.put x k))
    (x : X) (k : G) (hk : k ∈ T.L 0) :
    T.transfer H ξ (T.put x k) = χ (T.put x k) := by
  classical
  unfold transfer
  rw [Finset.sum_eq_single x]
  · rw [agree _ _ (T.arrow_depth H (T.put_mem x hk) _),T.arrow_base H hk]
    have h := hχ.invar (H.val.inv_mem (T.rep_mem H x)) (T.put_in H x hk)
    rw [inv_inv] at h
    exact h
  · intro y _ hy
    rw [T.arrow_other H hy hk,(hξ _).one]
  · simp

end Tower

end PatternCharacters
end

#print axioms PatternCharacters.Tower.assembled
#print axioms PatternCharacters.Tower.transfer_add
#print axioms PatternCharacters.Tower.transfer_depth
#print axioms PatternCharacters.Tower.transfer_put
