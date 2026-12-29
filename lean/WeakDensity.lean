import WeakConstruction
import WeakSections

/- Mover -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters

private theorem perm_act_inv {Y : Type*} (a : Equiv.Perm Y) (x : Y) :
    a (a⁻¹ x) = x := a.apply_symm_apply x

namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} {K G : Sg X} {l n : ℕ}

def Copies (K : Sg X) := ∀ v, ∀ ⦃x⦄, x ∈ K → place v x ∈ K

structure Branching (G K : Sg X) : Prop where
  closed : hull G ≤ G
  trans : Transitive G
  leq : K ≤ G
  nontrivial : K ≠ ⊥
  copy : Copies K

theorem Branching.moves (R : Branching G K) :
    ∃ l : ℕ, ∃ u : Row X l, ∃ b ∈ K, act b u.val ≠ u.val := by
  by_contra! f
  apply R.nontrivial
  apply bot_unique
  intro a ha
  apply Subgroup.mem_bot.mpr
  apply ext_tree
  intro v
  rw [f v.length ⟨v,rfl⟩ a ha,act_one]

variable [Finite X]

theorem refine_cycles (T : Copies K) {u : Row X l} {b : Aut X} (hb : b ∈ K)
    (moved : act b u.val ≠ u.val) {a : Aut X} (ha : a ∈ K)
    {s : Finset (Row X n)} (hs : Spans a s) :
    ∃ g ∈ K, ∃ t : Finset (Row X (n+l)), Agreement n a g ∧ Spans g t ∧
      t.card ≤ s.card * (Nat.card X ^ l - 1) := by
  let := Fintype.ofFinite (Row X l)
  obtain ⟨r,hr,rc,ri⟩ := trim hs
  choose z hz he using (fun v : Row X n => return_choice u moved a v.val)
  let f := fun v => if v ∈ r then z v else (1 : Aut X)
  have hf (v) : f v ∈ K := by
    by_cases e : v ∈ r
    · rw [show f v = z v from ite_eq_left e]
      rcases hz v with e|e <;> rw [e]
      · exact K.one_mem
      · exact hb
    · rw [show f v = 1 from ite_eq_right e]
      exact K.one_mem
  let g := a * layer f
  have hg : g ∈ K := K.mul_mem ha (layer_in f (fun v => T v.val (hf v)))
  have ag : Agreement n a g := by
    show a⁻¹ * (a * layer f) ∈ level X n
    rw [inv_mul_cancel_left]
    exact layer_le _
  have move (v : Row X n) (hv : v ∈ r) :
      act (g^period a v.val) (v.val ++ u.val) ≠ v.val ++ u.val := by
    have e (i : ℕ) (hi : 0 < i) (li : i < period a v.val) :
        f (atRow (a^i) v) = 1 := ite_eq_right (ri _ hv _ hi li)
    dsimp only [g]
    rw [twist_loop a f e,show f v = z v from ite_eq_left hv]
    exact he v
  let p := r ×ˢ (Finset.univ.erase u)
  let t := p.image (fun q => join q.1 q.2)
  refine ⟨g,hg,t,ag,?_,?_⟩
  · intro w
    obtain ⟨x,y,rfl⟩ := split w
    obtain ⟨v,hv,j,hj⟩ := hr x
    have eq : act (g^j) v.val = x.val := (eq_level (agree_pow ag j) _ v.property.le).symm.trans hj
    let q := readSection (g^j) v.val
    obtain ⟨z,ne,i,hi⟩ := skip_child g v u (atRow q⁻¹ y) _
      ((eq_level (agree_pow ag (period a v.val)) _ v.property.le).symm.trans
        (home a v.val)) (move _ hv)
    refine ⟨join v z,Finset.mem_image.mpr ⟨(v,z),Finset.mem_product.mpr
      ⟨hv,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩⟩,rfl⟩,j+i,?_⟩
    change act (g^(j+i)) (v.val ++ z.val) = x.val ++ y.val
    rw [pow_add,act_mul,hi,below_act,eq]
    change x.val ++ act q (act q⁻¹ y.val) = _
    rw [act_inv,perm_act_inv]
  · have e : p.card = r.card * (Nat.card X ^ l - 1) := by
      dsimp only [p]
      rw [Finset.card_product,Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ,← Nat.card_eq_fintype_card,row_card]
    exact Finset.card_image_le.trans (e.le.trans (Nat.mul_le_mul_right _ rc))


structure Walk (K : Sg X) (l j : ℕ) where
  a : Aut X
  mem : a ∈ K
  s : Finset (Row X (l*j))
  cover : Spans a s
  size : s.card ≤ (Nat.card X ^ l - 1)^j

def initialWalk (K : Sg X) (l : ℕ) : Walk K l 0 := by
  letI := Fintype.ofFinite (Row X (l*0))
  refine ⟨1,K.one_mem,Finset.univ,fun v => ⟨v,Finset.mem_univ _,0,by simp⟩,?_⟩
  rw [Finset.card_univ,← Nat.card_eq_fintype_card,row_card,Nat.mul_zero,pow_zero,pow_zero]

theorem continuation (T : Copies K) {u : Row X l} {b : Aut X} (hb : b ∈ K)
    (moved : act b u.val ≠ u.val) {j : ℕ} (w : Walk K l j) :
    ∃ z : Walk K l (j+1), Agreement (l*j) w.a z.a := by
  obtain ⟨g,hg,t,ag,x,k⟩ := refine_cycles T hb moved w.mem w.cover
  have q : ∃ v : Finset (Row X (l*(j+1))), Spans g v ∧
      v.card ≤ (Nat.card X ^ l - 1)^(j+1) := by
    rw [Nat.mul_succ,pow_succ]
    exact ⟨t,x,k.trans (Nat.mul_le_mul_right _ w.size)⟩
  obtain ⟨v,hv,y⟩ := q
  exact ⟨⟨g,hg,v,hv,y⟩,ag⟩

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Converge -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} [Finite X] {K G : Sg X} {l n : ℕ}

def walks (T : Copies K) {u : Row X l} {b : Aut X} (hb : b ∈ K)
    (moved : act b u.val ≠ u.val) : ∀ j, Walk K l j
  | 0 => initialWalk _ _
  | j+1 => (continuation T hb moved (walks T hb moved j)).choose

theorem step_walk (T : Copies K) {u : Row X l} {b : Aut X} (hb : b ∈ K)
    (moved : act b u.val ≠ u.val) (j : ℕ) :
    Agreement (l*j) (walks T hb moved j).a (walks T hb moved (j+1)).a := by
  exact (continuation T hb moved (walks T hb moved j)).choose_spec

omit [Finite X] in
theorem prefix_agree {i j : ℕ} {x y : Aut X} (e : i ≤ j) (f : Agreement j x y) :
    Agreement i x y := level_le e f

omit [Finite X] in
theorem monotone_agree (a : ℕ → Aut X)
    (step : ∀ j, Agreement (l*j) (a j) (a (j+1))) {i j : ℕ} (p : i ≤ j) :
    Agreement (l*i) (a i) (a j) := by
  induction j, p using Nat.le_induction with
  | base => exact same _ _
  | succ j hj ih => exact ih.trans (prefix_agree (Nat.mul_le_mul_left l hj) (step j))

theorem settle (hl : 0 < l) (a : ℕ → Aut X) (mem : ∀ i, a i ∈ K)
    (step : ∀ j, Agreement (l*j) (a j) (a (j+1))) :
    ∃ f ∈ hull K, ∀ j, Agreement (l*j) (a j) f := by
  let b := fun v : List X => act (a v.length) v
  have eq (j : ℕ) (v : List X) (p : v.length ≤ l*j) : act (a j) v = b v := by
    rcases le_total j v.length with u|u
    · exact eq_level (monotone_agree a step u) _ p
    · exact (eq_level (monotone_agree a step u) v (Nat.le_mul_of_pos_left _ hl)).symm
  obtain ⟨f,hf,r⟩ := realize (H:=K) b
    (fun m => ⟨a m,mem m,fun v hv => eq m v (hv.trans (Nat.le_mul_of_pos_left _ hl))⟩)
  exact ⟨f,hf,fun i => ext_level (fun w p => (eq i w p).trans (r w).symm)⟩

omit [Finite X] in
theorem carry_span {a b : Aut X} {s : Finset (Row X n)} (e : Agreement n a b)
    (z : Spans a s) : Spans b s := by
  intro v
  obtain ⟨w,hw,i,f⟩ := z v
  exact ⟨w,hw,i,(eq_level (agree_pow e i) _ w.property.le).symm.trans f⟩

theorem prolong {a : Aut X} {s : Finset (Row X n)} (z : Spans a s)
    (t : ℕ) :
    ∃ p : Finset (Row X (n+t)), Spans a p ∧ p.card ≤ s.card * Nat.card X ^ t := by
  let := Fintype.ofFinite (Row X t)
  let p := (s ×ˢ (Finset.univ : Finset (Row X t))).image (fun q => join q.1 q.2)
  refine ⟨p,?_,Finset.card_image_le.trans ?_⟩
  · intro v
    obtain ⟨x,y,rfl⟩ := split v
    obtain ⟨w,hw,i,e⟩ := z x
    let b := readSection (a^i) w.val
    let u := atRow b⁻¹ y
    refine ⟨join w u,Finset.mem_image.mpr ⟨(w,u),
      Finset.mem_product.mpr ⟨hw,Finset.mem_univ _⟩,rfl⟩,i,?_⟩
    change act (a^i) (w.val ++ u.val) = x.val ++ y.val
    rw [below_act,e]
    change x.val ++ act b (act b⁻¹ y.val) = _
    rw [act_inv,perm_act_inv]
  · rw [Finset.card_product,Finset.card_univ,← Nat.card_eq_fintype_card,row_card]

def Fast (a : Aut X) (l : ℕ) : Prop :=
  ∀ n, ∃ s : Finset (Row X n), Spans a s ∧ s.card ≤ cycles (Nat.card X) l n

theorem mover (T : Copies K) {u : Row X l} {b : Aut X}
    (hb : b ∈ K) (moved : act b u.val ≠ u.val) :
    ∃ a ∈ hull K, Fast a l := by
  let W := walks T hb moved
  obtain ⟨a,ha,z⟩ := settle (moved_length moved) (fun j => (W j).a)
    (fun j => (W j).mem) (step_walk T hb moved)
  refine ⟨a,ha,fun i => ?_⟩
  have y := carry_span (z (i/l)) (W (i/l)).cover
  obtain ⟨p,f,d⟩ := prolong y (i%l)
  have k := d.trans (Nat.mul_le_mul_right _ (W (i/l)).size)
  have u' : l * (i/l) + i%l = i := by rw [add_comm,Nat.mod_add_div]
  have t : ∃ s : Finset (Row X (l*(i/l)+i%l)), Spans a s ∧ s.card ≤ cycles (Nat.card X) l i :=
    ⟨p,f,k.trans_eq (by rw [mul_comm];rfl)⟩
  rwa [u'] at t

omit [Finite X] in
theorem Branching.localizes (B : Branching G K) {b : Aut X} (hb : b ∈ hull K) :
    Local G b :=
  fun v => B.closed (hull_mono B.leq (hull_place (B.copy v) hb))

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Suffix -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} [Finite X] {l d n q T : ℕ} {a : Aut X}

def Short (a : Aut X) (n T : ℕ) := {v : Row X n | period a v.val < T}

theorem short_bound (z : Fast a l) (n T : ℕ) :
    Nat.card (Short a n T) ≤ cycles (Nat.card X) l n * T := by
  obtain ⟨s,hs,k⟩ := z n
  let f : (↥s × Fin T) → Row X n := fun y => atRow (a^y.2.val) y.1.val
  have p : Short a n T ⊆ Set.range f := by
    intro v hv
    obtain ⟨w,hw,i,e⟩ := hs v
    have d : i % period a w.val < T := by
      have t : period a w.val = period a v.val := by rw [← e,along]
      exact (Nat.mod_lt _ (period_pos a w.val)).trans (t.trans_lt hv)
    exact ⟨(⟨w,hw⟩,⟨_,d⟩),Subtype.ext ((act_mod a w.val i).trans e)⟩
  calc
    _ ≤ Nat.card (Set.range f) :=
      Nat.card_le_card_of_injective (Set.inclusion p) (Set.inclusion_injective p)
    _ ≤ Nat.card (↥s × Fin T) := Nat.card_le_card_of_surjective (Set.rangeFactorization f) (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩)
    _ ≤ _ := by
      rw [Nat.card_prod,fin_count,Nat.card_eq_fintype_card (α:=↥s),Fintype.card_coe]
      exact Nat.mul_le_mul_right _ k

def spread (k : Key X d) (b : Digits d) (a : Aut X) := patch (routes k b) (fun _ => a)

theorem spread_in (k : Key X d) (b : Digits d) {G : Sg X} (e : hull G ≤ G) (p : Local G a) :
    spread k b a ∈ G :=
  e (patch_le _ (fun _ => a) (fun _ => p _))

theorem spread_power (k : Key X d) (b : Digits d) (a : Aut X) (i : Choices b)
    (w : List X) (j : ℕ) :
    act (spread k b a ^ j) (route k b i ++ w) = route k b i ++ act (a^j) w := by
  unfold spread
  rw [← map_pow,patch_on,Pi.pow_apply]

theorem spread_period (k : Key X d) (b : Digits d) (a : Aut X) (i : Choices b) (w : List X) :
    period (spread k b a) (route k b i ++ w) = period a w := by
  apply Nat.dvd_antisymm
  · rw [← returns,spread_power,home]
  · apply (returns _ _ _).mp
    have e := home (spread k b a) (route k b i ++ w)
    rw [spread_power] at e
    exact List.append_cancel_left e

def LongLeaves (k : Key X d) (b : Digits d) (a : Aut X) (u : q ≤ n) (T : ℕ) :=
  Set.range (leaf k b u) \ Short (spread k b a) n T

def Lost (k : Key X d) (b : Digits d) (a : Aut X) (u : q ≤ n) (T : ℕ) :=
  Set.range (leaf k b u) ∩ Short (spread k b a) n T

abbrev ShortParts (a : Aut X) (b : Digits d) (q n T : ℕ) :=
  (j : Fin q) × (Fin (b.digit j.val) × ↥(Short a (n-(j.val+1)) T))

theorem loss_leaf (k : Key X d) (b : Digits d) (a : Aut X) (u : q ≤ n) (T : ℕ) :
    Nat.card (Lost k b a u T) ≤
    ∑ j : Fin q, b.digit j.val * Nat.card (Short a (n-(j.val+1)) T) := by
  let f (x : ShortParts a b q n T) := leaf k b u ⟨x.1,x.2.1,x.2.2.val⟩
  have p : Lost k b a u T ⊆ Set.range f := by
    rintro _ ⟨⟨x,rfl⟩,e⟩
    have h : x.2.2 ∈ Short a (n-(x.1.val+1)) T := by
      change period (spread k b a) (route k b (branchId b x) ++ x.2.2.val) < T at e
      rw [spread_period] at e
      exact e
    exact ⟨⟨x.1,x.2.1,⟨x.2.2,h⟩⟩,rfl⟩
  apply (Nat.card_le_card_of_injective (Set.inclusion p) (Set.inclusion_injective p)).trans
  apply (Nat.card_le_card_of_surjective (Set.rangeFactorization f) (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩)).trans
  unfold ShortParts
  rw [Nat.card_sigma]
  simp only [Nat.card_prod,fin_count,le_refl]

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Decay -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {d l c r n q j m : ℕ}

def Step (d l c : ℕ) : Prop := factor d l ^ c * (d:ℝ) ≤ 1

theorem choose_step (hd : 2 ≤ d) (hl : 0 < l) : ∃ c, Step d l c := by
  have p : 0 < (d:ℝ) := by linarith [real_base hd]
  obtain ⟨c,hc⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr p) (factor_range hd hl).2
  exact ⟨c,(le_div_iff₀ p).mp hc.le⟩

theorem small_cycles (hd : 2 ≤ d) (hl : 0 < l) (e : Step d l c)
    (h : l*c*j ≤ m) : cycles d l m * d^j ≤ d^m := by
  have w : c*j ≤ m/l := (Nat.le_div_iff_mul_le hl).mpr (by rwa [mul_comm,← mul_assoc])
  have z := pow_le_pow_of_le_one (factor_pos hd hl).le (factor_range hd hl).2.le w
  have u : factor d l ^ (m/l) * (d:ℝ)^j ≤ 1 := calc
    _ ≤ factor d l ^ (c*j) * (d:ℝ)^j := mul_le_mul_of_nonneg_right z (by positivity)
    _ ≤ 1 := by
      rw [pow_mul,← mul_pow]
      exact pow_le_one₀ (mul_nonneg (pow_pos (factor_pos hd hl) _).le (by positivity)) e
  have v := mul_le_mul_of_nonneg_right u (show 0 ≤ (d:ℝ)^m by positivity)
  rw [one_mul,mul_right_comm,← cycle_eq hd] at v
  exact_mod_cast v

variable {X : Type} [Finite X] {a : Aut X}

theorem suffix_count (hd : 2 ≤ Nat.card X) (hl : 0 < l) (e : Step (Nat.card X) l c)
    (z : Fast a l) (w : l*c*7+1 ≤ r) (h : j < q) :
    Nat.card (Short a (r*q-(j+1)) (Nat.card X^(6*q))) * Nat.card X^q ≤
      Nat.card X^(r*q-(j+1)) := by
  have u := Nat.mul_le_mul_right q w
  rw [add_mul,one_mul,mul_assoc (l*c)] at u
  refine (Nat.mul_le_mul_right _ (short_bound z _ _)).trans ?_
  rw [mul_assoc,← pow_add]
  apply small_cycles hd hl e
  rw [show 6*q+q = 7*q by omega]
  omega

theorem few_lost (hd : 2 ≤ Nat.card X) (hl : 0 < l) (e : Step (Nat.card X) l c)
    (z : Fast a l) (w : l*c*7+1 ≤ r) (k : Key X (Nat.card X))
    (b : Digits (Nat.card X)) (u : q ≤ r*q) :
    Nat.card (Lost k b a u (Nat.card X^(6*q))) * Nat.card X^q ≤ Nat.card X^(r*q) := by
  refine (Nat.mul_le_mul_right _ (loss_leaf k b a u _)).trans ?_
  rw [Finset.sum_mul]
  apply le_trans (b:=∑ j : Fin q, b.digit j.val * Nat.card X^(r*q-(j.val+1)))
  · apply Finset.sum_le_sum
    intro j _
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (suffix_count hd hl e z w j.isLt)
  · have p := size_restricted (Set.range (leaf k b u))
    rw [leaf_card] at p
    rw [Finset.sum_fin_eq_sum_range]
    apply le_trans (b:=b.size q * Nat.card X^(r*q-q))
    · rw [← digit_sum b u]
      apply Finset.sum_le_sum
      intro j hj
      rw [dite_eq_left (Finset.mem_range.mp hj)]
    · exact_mod_cast p

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Cover -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} [Finite X] {a : Aut X} {d n l c q r : ℕ}

theorem split_leaves (k : Key X d) (b : Digits d) (u : q ≤ n) (T : ℕ) :
    Nat.card (Set.range (leaf k b u)) ≤ Nat.card (LongLeaves k b a u T) +
      Nat.card (Lost k b a u T) := by
  have e (s : Set (Row X n)) : s.ncard = Nat.card s := by
    rw [Set.ncard_eq_toFinset_card s (Set.toFinite s),
      Nat.card_eq_card_finite_toFinset (Set.toFinite s)]
  have h := Set.ncard_union_le (LongLeaves k b a u T) (Lost k b a u T)
  have p : LongLeaves k b a u T ∪ Lost k b a u T = Set.range (leaf k b u) := by
    ext x
    simp only [LongLeaves,Lost,Set.mem_union,Set.mem_sdiff,Set.mem_inter_iff]
    tauto
  rw [p,e,e,e] at h
  exact h

def slack (d q : ℕ) := 2/(d:ℝ)^q

theorem slack_ok (hd : 2 ≤ d) (hq : 0 < q) : 0 ≤ slack d q ∧ slack d q ≤ 1 := by
  have z := block_big hd hq
  unfold slack
  exact ⟨by positivity,(div_le_iff₀ (by linarith)).mpr (by linarith)⟩

theorem coverage (hd : 2 ≤ Nat.card X) (hl : 0 < l) (e : Step (Nat.card X) l c)
    (z : Fast a l) (w : l*c*7+1 ≤ r) (k : Key X (Nat.card X))
    {b : Digits (Nat.card X)} {α : ℝ} (o : Tracks b α) (u : q ≤ r*q) :
    (α-slack (Nat.card X) q)*(Nat.card X : ℝ)^(r*q) ≤
      Nat.card (LongLeaves k b a u (Nat.card X^(6*q))) ∧
    (Nat.card (highSet k b u) : ℝ) ≤ (α+slack (Nat.card X) q)*(Nat.card X : ℝ)^(r*q) := by
  let d := Nat.card X
  have dp : 0 < (d:ℝ)^q := pow_pos (by linarith [real_base hd]) _
  let t := d^(6*q)
  have f : (Nat.card (Lost k b a u t) : ℝ) * (d:ℝ)^q ≤ (d:ℝ)^(r*q) := by
    exact_mod_cast few_lost hd hl e z w k b u
  have s := Nat.cast_le (α:=ℝ) |>.mpr (split_leaves (a:=a) k b u t)
  rw [Nat.cast_add] at s
  have g := (le_div_iff₀ dp).mpr f
  constructor
  · have h := (density o u (leaf_card k b u) (high_card k b u)
      (δ:=1/(d:ℝ)^q) (div_mul_cancel₀ _ dp.ne').ge).1
    unfold slack
    dsimp only [t,d] at *
    simp only [div_eq_mul_inv] at h g ⊢
    linarith only [h,g,s]
  · exact (density o u (leaf_card k b u) (high_card k b u)
      (δ:=slack d q) (by unfold slack;rw [div_mul_cancel₀ _ dp.ne'];norm_num)).2

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Pair -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} [Finite X] {h r q M T n l c : ℕ} {a : Aut X} {G : Sg X}

def picked (k : Key X (Nat.card X)) (b : Digits (Nat.card X)) (a : Aut X)
    (u : q ≤ n) (T : ℕ) := Subtype.val '' LongLeaves k b a u T

theorem sweep_in (k : Key X (Nat.card X)) (b : Digits (Nat.card X)) (u : q ≤ n)
    {v : List X} (e : v ∈ sweep (spread k b a) (picked k b a u T)) :
    ∃ i, route k b i <+: v := by
  obtain ⟨_,⟨_,⟨⟨x,rfl⟩,_⟩,rfl⟩,j,rfl⟩ := e
  change ∃ i, route k b i <+:
    act (spread k b a ^ j) (route k b (branchId b x) ++ x.2.2.val)
  rw [spread_power]
  exact ⟨_,List.prefix_append _ _⟩

structure Band (G H : Sg X) (α : ℝ) (r q M : ℕ) : Prop where
  bounds : ∃ S A : Set (Row X (r*q)),
    Supports A H ∧ (∀ m ≤ M, Obtains S G (hull ⁅H,H⁆) r m) ∧
    (α-slack (Nat.card X) q)*(Nat.card X : ℝ)^(r*q) ≤ Nat.card S ∧
    (Nat.card A : ℝ) ≤ (α+slack (Nat.card X) q)*(Nat.card X : ℝ)^(r*q)

theorem pair (hd : 2 ≤ Nat.card X) (hl : 0 < l) (e : Step (Nat.card X) l c)
    (z : Fast a l) (w : l*c*7+1 ≤ r) (cl : hull G ≤ G) (p : Local G a)
    (B : Schedule (Nat.card X) h r) (q : ℕ → ℕ)
    (lev : ∀ i, B.n i = r*q i) (threshold : ∀ i, B.T i = Nat.card X^(6*q i))
    (tables : ∀ i, B.M i = numGen X (B.n i) (B.last i) ^ (r+1))
    (keys : ∀ i, Nat.card X ^ B.n i ≤ B.D i ^ r)
    {α : ℝ} (ha : 0 ≤ α) (hb : α ≤ 1) :
    ∃ f : Fin 2 → Aut X, span f ≤ G ∧ ∀ i, Band G (span f) α r (q i) (B.last i) := by
  let := Fintype.ofFinite X
  let k : Key X (Nat.card X) :=
    ⟨Fintype.equivOfCardEq (by rw [Fintype.card_fin,Nat.card_eq_fintype_card]),by omega⟩
  obtain ⟨b,hb'⟩ := make_digits hd ha hb
  let g := spread k b a
  have hg : g ∈ G := spread_in k b cl p
  have u (i) : q i ≤ r*q i := by simpa using Nat.mul_le_mul_right (q i) (show 1 ≤ r by omega)
  let U i := picked k b a (u i) (Nat.card X^(6*q i))
  have len : ∀ i, ∀ v ∈ U i, v.length = B.n i := by
    rintro i _ ⟨x,_,rfl⟩
    exact x.property.trans (lev i).symm
  have long : ∀ i, ∀ v ∈ U i, B.T i ≤ period g v := by
    rintro i _ ⟨x,⟨_,h'⟩,rfl⟩
    rw [threshold]
    exact le_of_not_gt h'
  obtain ⟨y,hy,hy',d⟩ := B.recovery hd (by omega) cl hg tables keys U len long
  let f : Fin 2 → Aut X := Fin.cases g (fun _ => y)
  have incl : span f ≤ G := by
    apply le_trans _ cl
    apply hull_mono
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    refine Fin.cases hg ?_ i
    intro j
    exact hy
  have loc : Branch.Local (route k b) (span f) := by
    intro x hx v hv
    apply fixed_by_span _ _ _ hx
    intro i
    refine Fin.cases ?_ ?_ i
    · exact (patched (routes k b) (fun _ => a)).2 v (fun j _ => hv j)
    · intro j
      apply hy' v
      intro t w hw s
      obtain ⟨m,hm⟩ := sweep_in k b (u t) hw
      exact hv m (hm.trans s)
  have gmem : g ∈ span f := into_hull _ (Subgroup.subset_closure ⟨0,rfl⟩)
  have ymem : y ∈ span f := into_hull _ (Subgroup.subset_closure ⟨1,rfl⟩)
  refine ⟨f,incl,fun i => ⟨⟨_,_,high_support k b (u i) loc,?_,
    coverage hd hl e z w k hb' (u i)⟩⟩⟩
  intro m hm v hv
  apply le_trans _ (Subgroup.map_mono (into_hull _))
  apply d (span f) gmem ymem i v.val _ m hm
  exact ⟨v.val,⟨v,hv,rfl⟩,0,by rw [pow_zero,act_one]⟩

end Weak
end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.Weak.Branching.moves
#print axioms PatternCharacters.RegularTree.Branch.Weak.refine_cycles
#print axioms PatternCharacters.RegularTree.Branch.Weak.continuation
#print axioms PatternCharacters.RegularTree.Branch.Weak.step_walk
#print axioms PatternCharacters.RegularTree.Branch.Weak.prefix_agree
#print axioms PatternCharacters.RegularTree.Branch.Weak.monotone_agree
#print axioms PatternCharacters.RegularTree.Branch.Weak.settle
#print axioms PatternCharacters.RegularTree.Branch.Weak.carry_span
#print axioms PatternCharacters.RegularTree.Branch.Weak.prolong
#print axioms PatternCharacters.RegularTree.Branch.Weak.mover
#print axioms PatternCharacters.RegularTree.Branch.Weak.Branching.localizes
#print axioms PatternCharacters.RegularTree.Branch.Weak.short_bound
#print axioms PatternCharacters.RegularTree.Branch.Weak.spread_in
#print axioms PatternCharacters.RegularTree.Branch.Weak.spread_power
#print axioms PatternCharacters.RegularTree.Branch.Weak.spread_period
#print axioms PatternCharacters.RegularTree.Branch.Weak.loss_leaf
#print axioms PatternCharacters.RegularTree.Branch.Weak.choose_step
#print axioms PatternCharacters.RegularTree.Branch.Weak.small_cycles
#print axioms PatternCharacters.RegularTree.Branch.Weak.suffix_count
#print axioms PatternCharacters.RegularTree.Branch.Weak.few_lost
#print axioms PatternCharacters.RegularTree.Branch.Weak.split_leaves
#print axioms PatternCharacters.RegularTree.Branch.Weak.slack_ok
#print axioms PatternCharacters.RegularTree.Branch.Weak.coverage
#print axioms PatternCharacters.RegularTree.Branch.Weak.sweep_in
#print axioms PatternCharacters.RegularTree.Branch.Weak.pair
