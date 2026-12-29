import BqPatch
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch

variable {X : Type}

variable {G K N : Sg X} {c k : ℕ}

/-- The open normal kernels for all finite continuous quotients. -/
structure Kernel (G N : Sg X) : Prop where
  sub : N ≤ G
  stable : Stable G N
  deep : ∃ m, G ⊓ level X m ≤ N

theorem Kernel.closed (T : Kernel G N) (cl : hull G ≤ G) : hull N ≤ N := by
  intro a ha
  obtain ⟨m,hm⟩ := T.deep
  obtain ⟨b,hb,e⟩ := ha m
  have f := N.mul_mem hb (hm ⟨G.mul_mem (G.inv_mem (T.sub hb)) (cl (hull_mono T.sub ha)),e⟩)
  simpa using f

theorem Agreement.place_at {a b : Aut X} {n : ℕ} (e : Agreement n a b)
    (v : List X) : Agreement n (place v a) (place v b) := by
  apply ext_level
  intro w hw
  by_cases h : v <+: w
  · obtain ⟨z,rfl⟩ := h
    rw [List.length_append] at hw
    rw [place_on,place_on,eq_level e _ (by omega)]
  · rw [place_off _ h,place_off _ h]

theorem hull_place {H J : Sg X} {v : List X} (h : ∀ a ∈ H, place v a ∈ J)
    {g : Aut X} (hg : g ∈ hull H) : place v g ∈ hull J := by
  intro n
  obtain ⟨a,ha,e⟩ := hg n
  exact ⟨_,h a ha,e.place_at v⟩

theorem Kernel.comm (R : Kernel G N) {a b : Aut X} (ha : a ∈ N)
    (hb : b ∈ G) : ⁅a,b⁆ ∈ N := by
  rw [commutatorElement_def,mul_assoc,mul_assoc,← mul_assoc b]
  exact N.mul_mem ha (R.stable hb (N.inv_mem ha))

theorem transport {H J : Sg X} (T : System G K c) (u : Stable G H) (w : Stable G J)
    {n : ℕ} {v : Row X n} (p : ∀ a ∈ H, place v.val a ∈ J)
    (z : Row X n) (a : Aut X) (ha : a ∈ H) : place z.val a ∈ J := by
  obtain ⟨g,hg,e⟩ := T.transitive v z
  let f := readSection g v.val
  have hf : f ∈ G := T.read hg _
  have c := w hg (p _ (u (G.inv_mem hf) ha))
  rw [place_conj,e] at c
  change place z.val (f * (f⁻¹ * a * (f⁻¹)⁻¹) * f⁻¹) ∈ J at c
  simpa [mul_assoc] using c

theorem moved_commutator (T : System G K c) (R : Kernel G N)
    {n : ℕ} {v : Row X n} {a : Aut X} (ha : a ∈ N) (hm : act a v.val ≠ v.val)
    {b d : Aut X} (hb : b ∈ K) (hd : d ∈ K) : place v.val ⁅b,d⁆ ∈ N := by
  let y := place v.val d
  let x := place v.val b
  let t := a * x⁻¹ * a⁻¹
  have h : ⁅⁅a,x⁻¹⁆,y⁆ ∈ N :=
    R.comm (R.comm ha (G.inv_mem (T.sub (T.localize _ hb)))) (T.sub (T.localize _ hd))
  have e : apart (act a v.val) v.val := apart_row (v := atRow a v) (w := v)
    (fun q => hm (congrArg Subtype.val q))
  have s : ∀ w, Commute t (place v.val w) := by
    intro w
    dsimp only [t,x]
    rw [← place_inv,place_conj]
    exact disjoint_commute e _ _
  have h' : ⁅t*x,y⁆ = ⁅x,y⁆ := by
    have q : Commute t x := s b
    have r : Commute t y := s d
    rw [q.eq,commutatorElement_def,commutatorElement_def,mul_inv_rev,
      mul_assoc x t y,r.eq,← mul_assoc x y t, mul_assoc (x*y),← mul_assoc t,
      mul_inv_cancel,one_mul]
  rw [place_commutator]
  change ⁅x,y⁆ ∈ N
  rw [← h']
  rw [commutatorElement_def a,inv_inv] at h
  exact h

theorem moved_all (T : System G K c) (R : Kernel G N)
    {n : ℕ} {v : Row X n} {a : Aut X} (ha : a ∈ N) (hm : act a v.val ≠ v.val)
    (z : Row X n) {b : Aut X} (hb : b ∈ hull ⁅K,K⁆) : place z.val b ∈ N := by
  have r : ⁅K,K⁆ ≤ N.comap (putAt v.val) :=
    Subgroup.commutator_le.mpr fun _ hf _ hg => moved_commutator T R ha hm hf hg
  have p (d : Aut X) (hd : d ∈ hull ⁅K,K⁆) : place v.val d ∈ N :=
    R.closed T.complete (hull_place (H := ⁅K,K⁆) (J := N) (v := v.val) (fun _ h => r h) hd)
  exact transport T T.stable.derived.close R.stable p z b hb

variable [Finite X] [Nonempty X]

def seed (X : Type) [Nonempty X] (n : ℕ) : Row X n :=
  ⟨List.replicate n (Classical.arbitrary X),List.length_replicate⟩

theorem System.mover (T : System G K c) (d : 2 ≤ Nat.card X) :
    ∃ l, ∃ u : Row X l, ∃ g ∈ K, act g u.val ≠ u.val := by
  let n := Nat.card (Aut X ⧸ level X c)
  let w := seed X n
  choose f hf e using T.transitive w
  let p := fun v : Row X n => (QuotientGroup.mk (f v) : Aut X ⧸ level X c)
  have no : ¬ Function.Injective p := by
    intro hi
    have t : Nat.card (Row X n) ≤ n := Nat.card_le_card_of_injective _ hi
    rw [row_card] at t
    exact Nat.not_lt.mpr t (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left d n))
  unfold Function.Injective at no
  push Not at no
  obtain ⟨a,b,h,ne⟩ := no
  refine ⟨n,w,(f a)⁻¹*f b,T.deep ⟨G.mul_mem (G.inv_mem (hf a)) (hf b),
    QuotientGroup.eq.mp h⟩,?_⟩
  rw [act_mul,act_inv,Ne,Equiv.Perm.inv_eq_iff_eq,e,e]
  exact fun v => ne (Subtype.ext v.symm)

structure Detected (N : Sg X) (k : ℕ) : Prop where
  fixes : N ≤ level X k
  moves : ∃ v : Row X (k+1), ∃ a ∈ N, act a v.val ≠ v.val

theorem Kernel.detected (R : Kernel G N) (T : System G K c) (d : 2 ≤ Nat.card X) :
    ∃ k, Detected N k := by
  obtain ⟨l,u,b,hb,e⟩ := T.mover d
  obtain ⟨m,hm⟩ := R.deep
  let v := seed X m
  have p : ∃ n, ∃ w : Row X (n+1), ∃ a ∈ N, act a w.val ≠ w.val := by
    have pos : 0 < l := by
      by_contra! q
      have h := List.length_eq_zero_iff.mp (u.property.trans (Nat.eq_zero_of_le_zero q))
      exact e (by rw [h,act_nil])
    have z : v.val.length = m := v.property
    refine ⟨m+l-1,⟨v.val ++ u.val,by rw [List.length_append,z,u.property];omega⟩,
      place v.val b,hm ⟨T.sub (T.localize _ hb),level_le z.ge (place_st v.val b)⟩,?_⟩
    dsimp only
    rw [place_on]
    exact fun r => e (List.append_cancel_left r)
  refine ⟨Nat.find p,?_,Nat.find_spec p⟩
  intro g hg w hw
  by_cases e : w.length = 0
  · rw [List.length_eq_zero_iff.mp e,act_nil]
  apply of_not_not
  intro hne
  exact (Nat.find_min p (m := w.length-1) (by omega)) ⟨⟨w,by omega⟩,g,hg,hne⟩

omit [Nonempty X] in
theorem sandwich (T : System G K c) (R : Kernel G N) (h : Detected N k) {t : ℕ}
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) : G ⊓ level X ((k+1)+t) ≤ N := by
  obtain ⟨v,a,ha,hm⟩ := h.moves
  rintro b ⟨hb,db⟩
  obtain ⟨x,y⟩ := level_add.mp db
  exact level_in x (fun z => moved_all T R ha hm z (dt ⟨T.read hb _,y z⟩))

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.Kernel.closed
#print axioms PatternCharacters.RegularTree.Branch.Agreement.place_at
#print axioms PatternCharacters.RegularTree.Branch.hull_place
#print axioms PatternCharacters.RegularTree.Branch.Kernel.comm
#print axioms PatternCharacters.RegularTree.Branch.transport
#print axioms PatternCharacters.RegularTree.Branch.moved_commutator
#print axioms PatternCharacters.RegularTree.Branch.moved_all
#print axioms PatternCharacters.RegularTree.Branch.System.mover
#print axioms PatternCharacters.RegularTree.Branch.Kernel.detected
#print axioms PatternCharacters.RegularTree.Branch.sandwich
