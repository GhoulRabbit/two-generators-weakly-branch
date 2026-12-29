import BqProjection
import BqCycles
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters

private theorem perm_act_inv {Y : Type*} (a : Equiv.Perm Y) (x : Y) :
    a (a⁻¹ x) = x := a.apply_symm_apply x

namespace RegularTree
namespace Branch

variable {X : Type}

variable {m n t : ℕ}

/-- If a commutator with g is trivial through depth m+t, triviality
    on the first t levels of one subtree travels around its orbit. -/
theorem push_fixed (g z : Aut X) (q : Agreement (m+t) (g*z) (z*g))
    (v : Row X m) (h : ∀ w : List X, w.length ≤ t → act z (v.val ++ w) = v.val ++ w) :
    ∀ w : List X, w.length ≤ t →
      act z (act g v.val ++ w) = act g v.val ++ w := by
  intro w hw
  let u := act (readSection g v.val)⁻¹ w
  have hu : u.length ≤ t := (length_preserved _ _).le.trans hw
  have e := eq_level q (v.val ++ u) (by rw [List.length_append,v.property];omega)
  have f : act g (v.val ++ u) = act g v.val ++ w := by
    rw [below_act]
    dsimp only [u]
    rw [act_inv,perm_act_inv]
  rw [act_mul,act_mul,h _ hu,f] at e
  exact e.symm

theorem fixed_from_samples {s : Finset (Row X m)} {g z : Aut X}
    (hs : Spans g s) (hz : z ∈ level X m)
    (q : Agreement (m+t) (g*z) (z*g))
    (e : ∀ v ∈ s, readSection z v.val ∈ level X t) :
    z ∈ level X (m+t) := by
  refine level_add.mpr ⟨hz,?_⟩
  intro w
  obtain ⟨v,hv,i,p⟩ := hs w
  have bystep (j : ℕ) : ∀ u : List X, u.length ≤ t →
      act z (act (g^j) v.val ++ u) = act (g^j) v.val ++ u := by
    induction j with
    | zero =>
      intro u hu
      rw [pow_zero,act_one,below_act,hz _ v.property.le,e _ hv _ hu]
    | succ j ih =>
      rw [pow_succ',act_mul]
      exact push_fixed g z q (atRow (g^j) v) ih
  intro u hu
  have d := bystep i u hu
  rw [p,below_act,hz _ w.property.le] at d
  exact List.append_cancel_left d

def drift (g x : Aut X) := x⁻¹ * (g*x*g⁻¹)

theorem drift_eq {g x y : Aut X} {d : ℕ} (e : Agreement d (drift g x) (drift g y)) :
    Agreement d (g * (y*x⁻¹)) (y*x⁻¹ * g) := by
  have h := ((same d y).mul e.symm).mul (same d (g*x⁻¹))
  have a : y * drift g y * (g*x⁻¹) = g * (y*x⁻¹) := by unfold drift; group
  have b : y * drift g x * (g*x⁻¹) = y*x⁻¹ * g := by unfold drift; group
  rwa [a,b] at h

theorem record_injective {s : Finset (Row X m)} {g x y : Aut X}
    (hs : Spans g s) (hx : x ∈ level X m) (hy : y ∈ level X m)
    (e : Agreement (m+t) (drift g x) (drift g y))
    (f : ∀ v ∈ s, Agreement t (readSection x v.val) (readSection y v.val)) :
    Agreement (m+t) x y := by
  have h : y*x⁻¹ ∈ level X (m+t) := by
    apply fixed_from_samples hs ((level X m).mul_mem hy ((level X m).inv_mem hx)) (drift_eq e)
    intro v hv
    rw [read_mul,read_inv,(level X m).inv_mem hx _ v.property.le]
    have l := ((same t (readSection x v.val)⁻¹))
    have u := (f v hv).mul l
    unfold Agreement at u
    simpa using u
  have v := ((same (m+t) x⁻¹).mul
    (show Agreement (m+t) 1 (y*x⁻¹) by simpa [Agreement] using h)).mul (same (m+t) x)
  simpa [Agreement,mul_assoc] using v

variable [Finite X]

theorem loss {P Q : Sg X} (hP : P ≤ level X m) (lo : P ⊓ level X (m+t) ≤ Q)
    (qp : Q ≤ P) {s : Finset (Row X m)} {g : Aut X} (hs : Spans g s)
    (h : ∀ x ∈ P, drift g x ∈ Q) :
    Q.relIndex P ≤ (level X t).index ^ s.card := by
  let L := level X (m+t)
  have : Finite (View L Q) := Nat.finite_of_card_ne_zero (cut_fin _ _)
  let f := fun x : View L P => (view L (H := Q) ⟨_,h _ (sample_in x)⟩,
    fun v : ↥s => (QuotientGroup.mk (readSection (sample x) v.val.val) : Aut X ⧸ level X t))
  have b : L.relIndex P ≤ Nat.card (View L Q × (↥s → Aut X ⧸ level X t)) := by
    apply code_bound f
    intro x y e
    exact record_injective hs (hP (sample_in x)) (hP (sample_in y))
      (view_eq.mp (congrArg Prod.fst e))
      (fun v hv => QuotientGroup.eq.mp (congrFun (congrArg Prod.snd e) ⟨v,hv⟩))
  rw [Nat.card_prod,Nat.card_fun,Nat.card_eq_fintype_card (α := ↥s),
    Fintype.card_coe,view_card] at b
  have u : L ⊓ Q = L ⊓ P :=
    le_antisymm (inf_le_inf_left _ qp) (le_inf inf_le_left (by rw [inf_comm];exact lo))
  have e := Subgroup.relIndex_inf_mul_relIndex L Q P
  rw [inf_of_le_left qp,u,Subgroup.inf_relIndex_right] at e
  rw [← e] at b
  exact Nat.le_of_mul_le_mul_left b (Nat.pos_of_ne_zero (cut_fin _ _))

theorem arm_loss {G K N : Sg X} {c : ℕ} (T : System G K c)
    (R : Kernel G N) (v : Row X n) (h : N ≤ level X n)
    (hi : N ≤ level X (n+m)) (lo : G ⊓ level X (n+(m+t)) ≤ N)
    {s : Finset (Row X m)} {g : Aut X} (hg : g ∈ K) (hs : Spans g s) :
    (privateKernel K N v.val).relIndex (project K N v h) ≤ (level X t).index ^ s.card := by
  apply loss (project_level v h hi) _ (private_le v h) hs
  · exact fun x hx => project_diff T R v h hx hg
  · exact le_trans (inf_le_inf_right _ (project_le v h)) (private_low T v lo)

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.push_fixed
#print axioms PatternCharacters.RegularTree.Branch.fixed_from_samples
#print axioms PatternCharacters.RegularTree.Branch.drift_eq
#print axioms PatternCharacters.RegularTree.Branch.record_injective
#print axioms PatternCharacters.RegularTree.Branch.loss
#print axioms PatternCharacters.RegularTree.Branch.arm_loss
