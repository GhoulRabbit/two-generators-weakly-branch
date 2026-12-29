import BqPacking
import BqOpen
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch

variable {X : Type}

variable [Finite X]

def letters (X : Type) := Nat.card (Equiv.Perm X)

theorem letters_pos (X : Type) [Finite X] : 0 < letters X := Nat.card_pos

theorem cut_step (n : ℕ) :
    (level X (n+1)).index ≤ letters X * (level X n).index ^ Nat.card X := by
  let f := fun u : Aut X ⧸ level X (n+1) => (headAction u.out,
    fun x : X => (QuotientGroup.mk (sectionAt u.out x) : Aut X ⧸ level X n))
  have inj : Function.Injective f := by
    intro u v e
    have p : headAction u.out = headAction v.out := congrArg Prod.fst e
    have q : ∀ x, (sectionAt u.out x)⁻¹ * sectionAt v.out x ∈ level X n :=
      fun x => QuotientGroup.eq.mp (congrFun (congrArg Prod.snd e) x)
    refine u.out_eq.symm.trans (Eq.trans ?_ v.out_eq)
    apply QuotientGroup.eq.mpr
    apply ext_level
    intro w hw
    cases w with
    | nil => simp
    | cons x w =>
      rw [cons,cons v.out,p,eq_level (q x) _ (Nat.le_of_succ_le_succ hw)]
  have b := Nat.card_le_card_of_injective f inj
  rw [Nat.card_prod,Nat.card_fun] at b
  exact b

theorem cut_bound (d : 2 ≤ Nat.card X) (n : ℕ) :
    (level X n).index ≤ letters X ^ (Nat.card X ^ n) := by
  suffices (level X n).index ≤ letters X ^ (Nat.card X ^ n - 1) from
    this.trans (Nat.pow_le_pow_right (letters_pos X) (Nat.sub_le _ _))
  induction n with
  | zero =>
    have f : level X 0 = ⊤ := by
      apply top_unique
      intro a _ v hv
      rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hv),act_nil]
    simp [f]
  | succ n ih =>
    have u : 0 < Nat.card X ^ n := pow_pos (by omega) _
    refine (cut_step n).trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ih _)).trans ?_)
    rw [← pow_mul,← pow_succ',pow_succ (Nat.card X)]
    apply Nat.pow_le_pow_right (letters_pos _)
    rw [Nat.sub_mul,one_mul]
    have e := Nat.mul_le_mul_right (Nat.card X) u
    omega

variable {G K N : Sg X} {c n l : ℕ}

theorem size_lower (T : System G K c) (R : Kernel G N)
    {u : Row X l} {b : Aut X} (hb : b ∈ K) (moved : act b u.val ≠ u.val)
    (cut : N ≤ level X (n+l)) : 2^(Nat.card X ^ n) ≤ N.relIndex G := by
  let f := fun (x : Row X n → Bool) (v : Row X n) => if x v then b else (1 : Aut X)
  have ok (x : Row X n → Bool) : layer (f x) ∈ G := by
    apply T.sub
    apply T.patch_in
    intro i
    dsimp only [f]
    split
    · exact hb
    · exact K.one_mem
  let z := fun x : Row X n → Bool => view N (H := G) ⟨_,ok x⟩
  have inj : Function.Injective z := by
    intro x y e
    have h : (layer (f x))⁻¹ * layer (f y) ∈ level X (n+l) := cut (view_eq.mp e)
    funext v
    have g := eq_level h (v.val ++ u.val) (by rw [List.length_append,v.property,u.property])
    rw [layer_on,layer_on] at g
    have r := List.append_cancel_left g
    dsimp only [f] at r
    cases e₁ : x v <;> cases e₂ : y v <;> simp [e₁,e₂,moved,Ne.symm moved] at r ⊢
  have := R.views (show G ≤ G from le_rfl)
  have ch := Nat.card_le_card_of_injective z inj
  rw [Nat.card_fun,row_card] at ch
  simpa only [Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool,view_card] using ch

theorem size_upper (T : System G K c) (R : Kernel G N) (d : 2 ≤ Nat.card X)
    {k t : ℕ} (h : Detected N k) (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) :
    N.relIndex G ≤ letters X ^ (Nat.card X ^ (k+1+t)) :=
  (index_below (sandwich T R h dt)).trans (cut_bound d _)

omit [Finite X] in
theorem derived_inside (T : System G K c) : hull ⁅K,K⁆ ≤ K :=
  (hull_mono (der_le K)).trans T.closed

omit [Finite X] in
theorem revives (T : System G K c) (v : List X)
    {x : Aut X} (e : x ∈ hull ⁅K,K⁆) : place v x ∈ hull ⁅K,K⁆ :=
  hull_place (fun _ h => T.place_derived v h) e

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.letters_pos
#print axioms PatternCharacters.RegularTree.Branch.cut_step
#print axioms PatternCharacters.RegularTree.Branch.cut_bound
#print axioms PatternCharacters.RegularTree.Branch.size_lower
#print axioms PatternCharacters.RegularTree.Branch.size_upper
#print axioms PatternCharacters.RegularTree.Branch.derived_inside
#print axioms PatternCharacters.RegularTree.Branch.revives
