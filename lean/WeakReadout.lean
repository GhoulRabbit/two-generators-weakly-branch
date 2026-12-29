import BqTilt
import WeakPhases

/- Local -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters

private theorem perm_act_inv {Y : Type*} (a : Equiv.Perm Y) (x : Y) :
    a (a⁻¹ x) = x := a.apply_symm_apply x

private theorem perm_inv_act {Y : Type*} (a : Equiv.Perm Y) (x : Y) :
    a⁻¹ (a x) = x := a.symm_apply_apply x

namespace RegularTree
namespace Branch
namespace Weak


variable {X I : Type} {v : List X} {a b c d : Aut X} {s : I → List X}

def Works (a : Aut X) (v : List X) (b : Aut X) : Prop :=
  ∀ w : List X, act a (v ++ w) = v ++ act b w

theorem Works.fixed (h : Works a v b) : act a v = v := by
  simpa using h []

theorem Works.sectionAt (h : Works a v b) : readSection a v = b := by
  apply ext_tree
  intro w
  have e := h w
  rw [below_act,h.fixed] at e
  exact List.append_cancel_left e

theorem acts_here (h : act a v = v) : Works a v (readSection a v) := by
  intro w
  rw [below_act,h]

theorem Works.mul (h : Works a v b) (k : Works c v d) :
    Works (a*c) v (b*d) := by
  intro w
  rw [act_mul,k w,h,act_mul]

theorem Works.inv (h : Works a v b) : Works a⁻¹ v b⁻¹ := by
  intro w
  rw [act_inv,Equiv.Perm.inv_eq_iff_eq,h,act_inv,perm_act_inv]

theorem Works.turn (h : Works a (act c v) b) :
    Works (tilt c⁻¹ a) v (tilt (readSection c v)⁻¹ b) := by
  intro w
  simp only [tilt,inv_inv,act_mul,act_inv,Equiv.Perm.inv_eq_iff_eq]
  rw [below_act c v w,h,below_act,perm_act_inv]

variable [Finite X] (h : Antichain s)

theorem patch_off_live (b : I → Aut X) (w : List X)
    (e : ∀ i, b i ≠ 1 → ¬ s i <+: w) : act (patch h b) w = w := by
  by_cases q : ∃ i, s i <+: w
  · obtain ⟨i,t,rfl⟩ := q
    have c : b i = 1 := by
      by_contra ne
      exact e i ne (List.prefix_append _ _)
    rw [patch_on,c,act_one]
  · exact (patched h b).2 w fun i _ u => q ⟨i,u⟩

theorem absent (b : I → Aut X) (w : List X)
    (e : ∀ i, b i ≠ 1 → apart (s i) w) : Works (patch h b) w 1 := by
  intro t
  rw [patch_off_live h b _ (fun i hi => (e i hi).below t),act_one]

def cut (s : I → List X) (m : ℕ) (b : I → Aut X) (i : I) :=
  if (s i).length < m then b i else 1

omit [Finite X] in
theorem active {m : ℕ} {b : I → Aut X} {i : I} (u : cut s m b i ≠ 1) :
    (s i).length < m := by
  by_contra e
  exact u (ite_eq_right e)

theorem chop (b : I → Aut X) (m : ℕ) :
    Agreement m (patch h (cut s m b)) (patch h b) := by
  apply ext_level
  intro v hv
  by_cases q : ∃ i, s i <+: v
  · obtain ⟨i,t,rfl⟩ := q
    rw [patch_on,patch_on,cut]
    split
    · rfl
    · rw [List.length_append] at hv
      have z : t = [] := List.length_eq_zero_iff.mp (by omega)
      simp [z]
  · push Not at q
    rw [patch_off_live h _ _ (fun i _ => q i),patch_off_live h _ _ (fun i _ => q i)]

theorem patch_turn (b : I → Aut X) (a : Aut X) (l : I → Aut X)
    (f : ∀ i, b i ≠ 1 → Works a (s i) (l i)) :
    tilt a (patch h b) = patch h (fun i => tilt (l i) (b i)) := by
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply ext_tree
  intro v
  rw [act_mul,act_mul]
  by_cases q : ∃ i, b i ≠ 1 ∧ s i <+: v
  · obtain ⟨i,u,t,rfl⟩ := q
    rw [patch_on,f i u,f i u,patch_on]
    simp only [tilt,act_mul,act_inv,perm_inv_act]
  · rw [patch_off_live h b v (fun i u e => q ⟨i,u,e⟩)]
    refine (patch_off_live h _ _ ?_).symm
    intro i u e
    have hi : b i ≠ 1 := fun z => u (by simp [z])
    exact q ⟨i,hi,(prefix_iff a _ _).mp (by rw [(f i hi).fixed]; exact e)⟩

theorem patch_bracket (b : I → Aut X) (a : Aut X) (l : I → Aut X)
    (f : ∀ i, b i ≠ 1 → Works a (s i) (l i)) :
    ⁅patch h b,a⁆ = patch h (fun i => ⁅b i,l i⁆) := by
  have e : ∀ i, b⁻¹ i ≠ 1 → Works a (s i) (l i) := by
    intro i u
    apply f
    simpa using u
  have r : ⁅patch h b,a⁆ = patch h b * tilt a (patch h b⁻¹) := by
    simp only [map_inv,commutatorElement_def,tilt,mul_assoc]
  rw [r,patch_turn h _ a l e,← map_mul]
  congr 1


end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Bracket -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {F S J X I : Type} [Group F]

/-- Iterate left-associated commutators in the indicated order. -/
def nest (x : F) (y : S → F) (l : List S) := l.foldl (fun a j => ⁅a,y j⁆) x

@[simp] theorem nest_nil (x : F) (y : S → F) : nest x y [] = x := rfl

theorem nest_cons (x : F) (y : S → F) (i : S) (l : List S) :
    nest x y (i :: l) = nest ⁅x,y i⁆ y l := rfl

theorem nest_snoc (x : F) (y : S → F) (i : S) (l : List S) :
    nest x y (l ++ [i]) = ⁅nest x y l,y i⁆ := by
  simp only [nest,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem nest_map [Group J] (f : F →* J) (x : F) (y : S → F) (l : List S) :
    f (nest x y l) = nest (f x) (fun k => f (y k)) l := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih => rw [nest_cons,nest_cons,ih];simp [commutatorElement_def]

theorem nest_one (y : S → F) (l : List S) : nest 1 y l = 1 := by
  induction l with
  | nil => rfl
  | cons s l ih => rw [nest_cons]; simpa [commutatorElement_def] using ih

theorem nest_missing (x : F) (y : S → F) {l : List S}
    {s : S} (e : s ∈ l) (z : y s = 1) : nest x y l = 1 := by
  induction l generalizing x with
  | nil => cases e
  | cons i l ih =>
    rw [nest_cons]
    rcases List.mem_cons.mp e with rfl | mem
    · simp [z,commutatorElement_def,nest_one]
    · exact ih _ mem

theorem nest_agree {n : ℕ} {x x' : Aut X} {y y' : S → Aut X} (l : List S)
    (a : Agreement n x x') (b : ∀ s, Agreement n (y s) (y' s)) :
    Agreement n (nest x y l) (nest x' y' l) := by
  induction l generalizing x x' with
  | nil => exact a
  | cons s l ih =>
    rw [nest_cons,nest_cons]
    exact ih (((a.mul (b s)).mul a.inv).mul (b s).inv)

theorem nest_derived (H : Sg X) {x : Aut X} {y : S → Aut X} {l : List S}
    (ne : l ≠ []) (a : x ∈ H) (b : ∀ s, y s ∈ H) : nest x y l ∈ ⁅H,H⁆ := by
  induction l generalizing x with
  | nil => exact False.elim (ne rfl)
  | cons s l ih =>
    rw [nest_cons]
    have h := Subgroup.commutator_mem_commutator a (b s)
    by_cases e : l = []
    · rw [e,nest_nil]
      exact h
    · exact ih e (der_le _ h)

theorem nest_tilt (a x : Aut X) (y : S → Aut X) (l : List S) :
    nest (tilt a x) (fun s => tilt a (y s)) l = tilt a (nest x y l) := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih => rw [nest_cons,nest_cons,tilt_comm,ih]

theorem nest_patch [Finite X] {v : I → List X} (h : Antichain v)
    (b : I → Aut X) (a : S → Aut X) (f : I → S → Aut X) (l : List S)
    (p : ∀ i, b i ≠ 1 → ∀ s, Works (a s) (v i) (f i s)) :
    nest (patch h b) a l = patch h (fun i => nest (b i) (f i) l) := by
  induction l generalizing b with
  | nil => rfl
  | cons s l ih =>
    rw [nest_cons,patch_bracket h b _ (fun i => f i s) (fun i e => p i e s)]
    apply ih
    intro i e
    apply p i
    intro u
    exact e (by simp [u,commutatorElement_def])

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Isolate -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X I S : Type} {v : I → List X} {m : ℕ}

/-- At the observation depth, transport can match a site or miss it
completely. A site deeper than the observation horizon is invisible. -/
def Clean (v : I → List X) (m : ℕ) (a : Aut X) : Prop :=
  ∀ i j, (v i).length < m → (v j).length < m →
    ¬ apart (act a (v i)) (v j) → act a (v i) = v j

def Touch (v : I → List X) (m : ℕ) (a : Aut X) (i : I) : Prop :=
  ∃ j, (v j).length < m ∧ act a (v i) = v j

variable [Finite X] (h : Antichain v)

theorem read_shift (b : I → Aut X) (a : Aut X) (clean : Clean v m a)
    (i : I) (hi : (v i).length < m) :
    ∃ x, Works (tilt a⁻¹ (patch h (cut v m b))) (v i) x ∧
      (x ≠ 1 → Touch v m a i) := by
  by_cases t : Touch v m a i
  · obtain ⟨j,hj,e⟩ := t
    have k : Works (patch h (cut v m b)) (act a (v i)) (cut v m b j) := by
      rw [e]
      exact patch_on h _ j
    exact ⟨_,k.turn,fun _ => ⟨j,hj,e⟩⟩
  · have e : ∀ j, cut v m b j ≠ 1 → apart (v j) (act a (v i)) := by
      intro j hj
      apply apart.symm
      by_contra f
      exact t ⟨j,active hj,clean i j hi (active hj) f⟩
    have k := (absent h _ _ e).turn
    rw [tilt_one] at k
    exact ⟨1,k,fun z => False.elim (z rfl)⟩

theorem read_table (b : I → Aut X) (a : S → Aut X) (clean : ∀ s, Clean v m (a s)) :
    ∃ f : I → S → Aut X, ∀ i, (v i).length < m → ∀ s,
      Works (tilt (a s)⁻¹ (patch h (cut v m b))) (v i) (f i s) ∧
      (f i s ≠ 1 → Touch v m (a s) i) := by
  have E : ∀ (i : I) (s : S), ∃ x, (v i).length < m →
      Works (tilt (a s)⁻¹ (patch h (cut v m b))) (v i) x ∧
      (x ≠ 1 → Touch v m (a s) i) := by
    intro i s
    by_cases u : (v i).length < m
    · obtain ⟨x,r⟩ := read_shift h b _ (clean s) i u
      exact ⟨x,fun _ => r⟩
    · exact ⟨1,fun e => False.elim (u e)⟩
  choose f hf using E
  exact ⟨f,fun i e s => hf i s e⟩

def probe (x : Aut X) (a : S → Aut X) (l : List S) :=
  nest x (fun s => tilt (a s)⁻¹ x) l

theorem isolate (b : I → Aut X) (a : S → Aut X) (l : List S)
    (all : ∀ s, s ∈ l) (clean : ∀ s, Clean v m (a s)) (w : I)
    (live : (v w).length < m)
    (only : ∀ i, (v i).length < m → (∀ s, Touch v m (a s) i) → i = w)
    (u : S → I) (hit : ∀ s, act (a s) (v w) = v (u s)) :
    Agreement m (probe (patch h b) a l)
      (place (v w) (nest (b w)
        (fun s => tilt (readSection (a s) (v w))⁻¹ (b (u s))) l)) := by
  let t := cut v m b
  obtain ⟨f,hf⟩ := read_table h b a clean
  have cutEq : Agreement m (probe (patch h b) a l) (probe (patch h t) a l) := by
    have e := (chop h b m).symm
    exact nest_agree l e (fun s => ((same m (a s)⁻¹).mul e).mul (same _ _))
  apply cutEq.trans
  have vals : f w = fun s => tilt (readSection (a s) (v w))⁻¹ (b (u s)) := by
    funext s
    have z : Works (patch h t) (act (a s) (v w)) (b (u s)) := by
      rw [hit]
      have et : t (u s) = b (u s) := ite_eq_left (by
        rw [← hit,length_preserved]
        exact live)
      rw [← et]
      exact patch_on h t (u s)
    exact ((hf w live s).1.sectionAt).symm.trans z.turn.sectionAt
  have e : (fun i => nest (t i) (f i) l) =
      (fun i => if i = w then nest (b w) (f w) l else 1) := by
    funext i
    split
    · rename_i eq
      subst i
      rw [show t w = b w from ite_eq_left live]
    · rename_i ne
      by_cases hi : t i = 1
      · rw [hi,nest_one]
      have q : ¬ ∀ s, f i s ≠ 1 := by
        intro z
        exact ne (only i (active hi) (fun s => (hf i (active hi) s).2 (z s)))
      push Not at q
      obtain ⟨s,hs⟩ := q
      exact nest_missing _ _ (all s) hs
  unfold probe
  rw [nest_patch h t _ f _ (fun i hi s => (hf i (active hi) s).1),e,patch_single,vals]
  exact same _ _

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Layout -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} {g : Aut X} {h r : ℕ}

/-- The data needed before writing any group elements.  There may be
infinitely many stages, with different alphabets and table sizes. -/
structure Layout (g : Aut X) (h r : ℕ) where
  n : ℕ → ℕ
  last : ℕ → ℕ
  cls : ℕ → Fin h
  C : ℕ → Type
  D : ℕ → ℕ
  M : ℕ → ℕ
  P : ℕ → ℕ
  key : ∀ i, C i → Label r (D i)
  keys : ∀ i, Function.Injective (key i)
  org : ∀ i, C i → List X
  len : ∀ i a, (org i a).length = n i
  orbits : ∀ i a b (u v : ℕ), act (g^u) (org i a) = act (g^v) (org i b) → a = b
  phase : Markers g h
  paint : ∀ i a, Painted phase (org i a) (low (cls i))
  uniform : ∀ i u, u ∈ phase.roots → period g u ∣ P i
  pos : ∀ i, 0 < P i
  room : ∀ i a, Room r (D i) (M i) (P i) (delta (cls i)) (period g (org i a))
  next : ∀ i, n i < last i
  space : ∀ i j, i < j → cls i = cls j → last i ≤ n j
  fixes : ∀ i j, i < j → cls i = cls j → g^(P j) ∈ level X (n i)
  fresh : ∀ i j, i < j → cls i = cls j → ∀ a b (x : Slot r (M i)),
    apart (act (g^(P i * offset (key i a) x)) (org i a)) (org j b)

namespace Layout
variable (B : Layout g h r)

structure Cell where
  step : ℕ
  cyc : B.C step
  posn : Slot r (B.M step)

def base (k : B.Cell) :=
  act (g^(B.P k.step * offset (B.key k.step k.cyc) k.posn)) (B.org k.step k.cyc)

def power (k : B.Cell) :=
  g^(whereAt (B.key k.step k.cyc) (B.P k.step) (delta (B.cls k.step)) k.posn)

def site (k : B.Cell) := act (B.power k) (B.org k.step k.cyc)

def tag (k : B.Cell) :=
  if k.posn.role = none then low (B.cls k.step) else high (B.cls k.step)

theorem site_len (k : B.Cell) : (B.site k).length = B.n k.step := by
  rw [site,length_preserved,B.len]

theorem base_len (k : B.Cell) : (B.base k).length = B.n k.step := by
  rw [base,length_preserved,B.len]

theorem first (k : B.Cell) (e : k.posn.role = none) : B.site k = B.base k := by
  simp only [site,power,whereAt,base,e,ite_true,zero_add]

theorem later (k : B.Cell) (e : k.posn.role ≠ none) :
    B.site k = act (g^delta (B.cls k.step)) (B.base k) := by
  simp only [site,power,whereAt,base,ite_eq_right e,walk]

theorem marked (k : B.Cell) : Painted B.phase (B.site k) (B.tag k) := by
  obtain ⟨u,hu,d⟩ := B.paint k.step k.cyc
  have e := preserves_prefix (g^(B.P k.step * offset (B.key k.step k.cyc) k.posn)) d
  rw [walk_fixed (B.uniform _ _ hu)] at e
  refine ⟨u,hu,?_⟩
  by_cases z : k.posn.role = none
  · rw [B.first _ z,tag,ite_eq_left z]
    exact e
  · rw [B.later _ z,tag,ite_eq_right z,← low_add_delta,add_comm,walk]
    exact preserves_prefix _ e

theorem before (k : B.Cell) (j : ℕ) (a : k.step < j)
    (c : B.cls k.step = B.cls j) (z : ℕ) :
    act (g^(B.P j*z)) (B.base k) = B.base k := by
  rw [pow_mul]
  exact (level X (B.n k.step)).pow_mem (B.fixes _ j a c) z _ (B.base_len k).le

theorem separate (k l : B.Cell) (a : k.step < l.step)
    (c : B.cls k.step = B.cls l.step) : apart (B.base k) (B.base l) := by
  have t := (apart_move (g^(B.P l.step*offset (B.key l.step l.cyc) l.posn))
    (B.base k) (B.org l.step l.cyc)).mpr (B.fresh _ _ a c _ _ _)
  rw [B.before k l.step a c] at t
  exact t

theorem same_stage {i} (a b : B.C i) (x y : Slot r (B.M i))
    (u : ¬ apart (B.base ⟨i,a,x⟩) (B.base ⟨i,b,y⟩)) : a = b ∧ x = y := by
  have e := shorter u (by rw [base_len,base_len])
  have z := B.orbits i a b _ _ e
  subst b
  have bound (s : Slot r (B.M i)) :
      B.P i * offset (B.key i a) s < period g (B.org i a) := by
    have t := where_bound (B.pos i) (B.room i a) (B.key i a) s
    unfold whereAt at t
    omega
  exact ⟨rfl,offset_inj _ (Nat.eq_of_mul_eq_mul_left (B.pos i)
      (orbit_inj (bound x) (bound y) e))⟩

theorem base_eq {k l : B.Cell} (c : B.cls k.step = B.cls l.step)
    (u : ¬ apart (B.base k) (B.base l)) : k = l := by
  rcases lt_trichotomy k.step l.step with a|a|a
  · exact False.elim (u (B.separate k l a c))
  · rcases k with ⟨i,b,x⟩
    rcases l with ⟨j,d,y⟩
    change i = j at a
    subst j
    obtain ⟨rfl,rfl⟩ := B.same_stage b d x y u
    rfl
  · exact False.elim (u (B.separate l k a c.symm).symm)

theorem antichain : Antichain B.site := by
  intro k l ne
  by_contra f
  have u := colors B.phase (B.marked k) (B.marked l) f
  unfold tag at u
  split at u <;> rename_i a <;> split at u <;> rename_i b
  · rw [B.first k a,B.first l b] at f
    exact ne (B.base_eq (low_inj u) f)
  · exact low_ne_high _ _ u
  · exact low_ne_high _ _ u.symm
  · have c := high_inj u
    rw [B.later k a,B.later l b,c,apart_move] at f
    exact ne (B.base_eq c f)

end Layout

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Meet -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} {g : Aut X} {h r : ℕ}

namespace Layout
variable (B : Layout g h r)

theorem previous {i : ℕ} {k : B.Cell} (c : B.cls k.step = B.cls i)
    (a : (B.site k).length < B.last i) : k.step ≤ i := by
  by_contra! e
  exact not_lt_of_ge (B.space i _ e c.symm) ((B.site_len _).ge.trans_lt a)

theorem cross_base {i : ℕ} {k l : B.Cell} (z : ℕ)
    (c : B.cls k.step = B.cls i) (d : B.cls l.step = B.cls i)
    (a : k.step ≤ i) (b : l.step ≤ i) (u : k ≠ l)
    (e : ¬ apart (act (g^(B.P i*z)) (B.base k)) (B.base l)) :
    k.step = i ∧ l.step = i := by
  have off : apart (B.base k) (B.base l) := by
    by_contra q
    exact u (B.base_eq (c.trans d.symm) q)
  constructor
  · exact a.eq_or_lt.resolve_right (fun t => e (by rw [B.before _ i t c];exact off))
  · apply b.eq_or_lt.resolve_right
    intro t
    have w := (apart_move (g^(B.P i*z)) _ _).mpr off
    rw [B.before _ i t d] at w
    exact e w

theorem cross_stage {i : ℕ} {k l : B.Cell} (z : ℕ)
    (a : (B.site k).length < B.last i) (b : (B.site l).length < B.last i)
    (e : ¬ apart (act (g^(delta (B.cls i) + B.P i*z)) (B.site k)) (B.site l)) :
    k.step = i ∧ l.step = i ∧ k.posn.role = none ∧ l.posn.role ≠ none := by
  obtain ⟨f,w⟩ := crossing B.phase (B.cls i) (B.marked k) (B.marked l) (B.uniform i) z e
  have y : k.posn.role = none := by
    by_contra u
    rw [tag,ite_eq_right u] at f
    exact low_ne_high _ _ f.symm
  have x : l.posn.role ≠ none := by
    intro t
    rw [tag,ite_eq_left t] at w
    exact low_ne_high _ _ w
  rw [tag,ite_eq_left y] at f
  rw [tag,ite_eq_right x] at w
  have c := low_inj f
  have d := high_inj w
  have ne : k ≠ l := fun t => x (t ▸ y)
  rw [B.first _ y,B.later _ x,d,walk,apart_move] at e
  have p := B.cross_base z c d (B.previous c a) (B.previous d b) ne e
  exact ⟨p.1,p.2,y,x⟩

theorem clean_at (i z : ℕ) :
    Clean B.site (B.last i) (g^(delta (B.cls i) + B.P i*z)) := by
  intro k l a b e
  obtain ⟨u,t,_⟩ := B.cross_stage z a b e
  exact shorter e (by rw [length_preserved,B.site_len,B.site_len,u,t])

def test (i : ℕ) (a : B.C i) (j : Fin (B.M i)) (s : Fin r) :=
  g^shift (B.key i a) (B.P i) (delta (B.cls i)) s j

def initial (i : ℕ) (a : B.C i) (j : Fin (B.M i)) : B.Cell := ⟨i,a,start j⟩
def nextCell (i : ℕ) (a : B.C i) (j : Fin (B.M i)) (s : Fin r) : B.Cell :=
  ⟨i,a,item j s⟩

theorem test_clean (i : ℕ) (a : B.C i) (j : Fin (B.M i)) (s : Fin r) :
    Clean B.site (B.last i) (B.test i a j s) :=
  B.clean_at i (jump (B.key i a) s j)

theorem shifted_power (i : ℕ) (a : B.C i) (j : Fin (B.M i)) (s : Fin r) :
    B.power (B.nextCell i a j s) = B.test i a j s * B.power (B.initial i a j) := by
  simp only [power,nextCell,test,initial,← pow_add,add_comm (shift _ _ _ _ _),where_shift]

theorem shifted (i : ℕ) (a : B.C i) (j : Fin (B.M i)) (s : Fin r) :
    act (B.test i a j s) (B.site (B.initial i a j)) = B.site (B.nextCell i a j s) := by
  rw [site,site,B.shifted_power,act_mul]
  rfl

theorem find_cell {i : ℕ} {a : B.C i} {j : Fin (B.M i)} {k : B.Cell} {s : Fin r}
    (u : (B.site k).length < B.last i)
    (e : Touch B.site (B.last i) (B.test i a j s) k) :
    ∃ b : B.C i, k = B.initial i b j ∧ B.key i a s = B.key i b s := by
  obtain ⟨l,vl,p⟩ := e
  obtain ⟨k0,l0,y,z⟩ := B.cross_stage (jump (B.key i a) s j) u vl (by
    change ¬ apart (act (B.test i a j s) (B.site k)) (B.site l)
    rw [p]
    exact fun f => f.1 (List.prefix_refl _))
  rcases k with ⟨n,b,⟨d,t⟩⟩
  rcases l with ⟨m,c,⟨w,v⟩⟩
  change n = i at k0
  change m = i at l0
  subst n m
  change t = none at y
  subst t
  cases v with
  | none => exact False.elim (z rfl)
  | some t =>
    rw [site,site,← act_mul,test,power,power,← pow_add] at p
    obtain rfl := B.orbits i b c _ _ p
    rw [pow_add,act_mul] at p
    obtain ⟨e,_,rfl,q⟩ := hit (s:=s) (t:=t) (j:=j) (l:=d) (k:=w) (c:=B.key i a)
      (b:=B.key i b) (B.pos i) (B.room i b) p
    subst d
    exact ⟨b,rfl,q⟩

theorem only_cell {i : ℕ} {a : B.C i} {j : Fin (B.M i)} (hr : 0 < r) (k : B.Cell)
    (u : (B.site k).length < B.last i)
    (e : ∀ s, Touch B.site (B.last i) (B.test i a j s) k) :
    k = B.initial i a j := by
  obtain ⟨b,t,_⟩ := B.find_cell u (e ⟨0,hr⟩)
  have q : a = b := by
    apply B.keys i
    funext s
    obtain ⟨c,p,w⟩ := B.find_cell u (e s)
    have d : b = c := by
      have r' := t.symm.trans p
      simp [initial] at r'
      exact r'
    exact d.symm ▸ w
  exact q.symm ▸ t

end Layout

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Read -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} {g : Aut X} {h r : ℕ}

theorem cancel_tilt (a b : Aut X) : tilt a⁻¹ (tilt a b) = b := by
  rw [tilt_chain,inv_mul_cancel,one_tilt]

theorem hold_tilt {m : ℕ} {a b : Aut X} (e : Agreement m a b) (c : Aut X) :
    Agreement m (tilt c a) (tilt c b) := ((same _ _).mul e).mul (same _ _)

theorem move_local {a b : Aut X} {v : List X} (e : act a v = v) :
    tilt a (place v b) = place v (tilt (readSection a v) b) := by
  rw [turn_place,e]

theorem plain_place {S : Type} (x : Aut X) (y : S → Aut X) (l : List S)
    (v : List X) : place v (nest x y l) = nest (place v x) (fun s => place v (y s)) l :=
  nest_map (putAt v) _ _ _

namespace Layout
variable (B : Layout g h r)

def payload (d : B.Cell → Aut X) (k : B.Cell) :=
  tilt (readSection (B.power k) (B.org k.step k.cyc)) (d k)

theorem payload_sec (d : B.Cell → Aut X) (i : ℕ) (a : B.C i) (j : Fin (B.M i))
    (s : Fin r) :
    tilt (readSection (B.test i a j s) (B.site (B.initial i a j)))⁻¹
      (B.payload d (B.nextCell i a j s)) =
    tilt (readSection (B.power (B.initial i a j)) (B.org i a)) (d (B.nextCell i a j s)) := by
  rw [payload,B.shifted_power,read_mul,← tilt_chain]
  exact cancel_tilt _ _

variable [Finite X]

def signal (d : B.Cell → Aut X) := patch B.antichain (B.payload d)

theorem writes (d : B.Cell → Aut X) (k : B.Cell) :
    Works (tilt (B.power k)⁻¹ (B.signal d)) (B.org k.step k.cyc) (d k) := by
  have e : Works (B.signal d) (act (B.power k) (B.org k.step k.cyc)) (B.payload d k) :=
    patch_on B.antichain _ k
  have f := e.turn
  rw [payload,cancel_tilt] at f
  exact f

theorem belongs {G : Sg X} (closed : hull G ≤ G) (hg : g ∈ G) (d : B.Cell → Aut X)
    (valid : ∀ k, place (B.org k.step k.cyc) (d k) ∈ G) : B.signal d ∈ G := by
  apply closed
  apply patch_le B.antichain
  intro k
  rw [site,payload,← turn_place]
  exact turn_mem (G.pow_mem hg _) (valid k)

def readWord (d : B.Cell → Aut X) (i : ℕ) (a : B.C i) (j : Fin (B.M i))
    (l : List (Fin r)) :=
  tilt (B.power (B.initial i a j))⁻¹ (probe (B.signal d) (B.test i a j) l)

theorem read_derived (d : B.Cell → Aut X) {H : Sg X} (hg : g ∈ H)
    (hs : B.signal d ∈ H) (i : ℕ) (a : B.C i) (j : Fin (B.M i))
    {l : List (Fin r)} (ne : l ≠ []) :
    B.readWord d i a j l ∈ ⁅H,H⁆ := by
  apply (toggle (H.inv_mem (H.pow_mem hg _))).mpr
  exact nest_derived H ne hs (fun _ => turn_mem (H.inv_mem (H.pow_mem hg _)) hs)

/-- A single word in two elements extracts any chosen entry in the
entire infinite family, up to the terminal level of its own stage. -/
theorem decode (d : B.Cell → Aut X) (hr : 0 < r) (i : ℕ) (a : B.C i) (j : Fin (B.M i))
    (l : List (Fin r)) (all : ∀ s, s ∈ l) :
    Agreement (B.last i) (B.readWord d i a j l)
      (place (B.org i a) (nest (d (B.initial i a j)) (fun s => d (B.nextCell i a j s)) l)) := by
  have p := isolate B.antichain (B.payload d) (B.test i a j) l all
    (B.test_clean i a j) (B.initial i a j) (by rw [B.site_len]; exact B.next i)
    (B.only_cell hr) (B.nextCell i a j) (B.shifted i a j)
  have y := funext (B.payload_sec d i a j)
  rw [y] at p
  let k := B.initial i a j
  have b : B.payload d k = tilt (readSection (B.power k) (B.org i a)) (d k) := rfl
  have t : B.site k = act (B.power k) (B.org i a) := rfl
  rw [b,nest_tilt,t,← turn_place] at p
  have u := hold_tilt p (B.power k)⁻¹
  rw [cancel_tilt] at u
  exact u

end Layout

end Weak
end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.Weak.Works.fixed
#print axioms PatternCharacters.RegularTree.Branch.Weak.Works.sectionAt
#print axioms PatternCharacters.RegularTree.Branch.Weak.acts_here
#print axioms PatternCharacters.RegularTree.Branch.Weak.Works.mul
#print axioms PatternCharacters.RegularTree.Branch.Weak.Works.inv
#print axioms PatternCharacters.RegularTree.Branch.Weak.Works.turn
#print axioms PatternCharacters.RegularTree.Branch.Weak.patch_off_live
#print axioms PatternCharacters.RegularTree.Branch.Weak.absent
#print axioms PatternCharacters.RegularTree.Branch.Weak.active
#print axioms PatternCharacters.RegularTree.Branch.Weak.chop
#print axioms PatternCharacters.RegularTree.Branch.Weak.patch_turn
#print axioms PatternCharacters.RegularTree.Branch.Weak.patch_bracket
#print axioms PatternCharacters.RegularTree.Branch.Weak.nest_nil
#print axioms PatternCharacters.RegularTree.Branch.Weak.nest_cons
#print axioms PatternCharacters.RegularTree.Branch.Weak.nest_snoc
#print axioms PatternCharacters.RegularTree.Branch.Weak.nest_map
#print axioms PatternCharacters.RegularTree.Branch.Weak.nest_one
#print axioms PatternCharacters.RegularTree.Branch.Weak.nest_missing
#print axioms PatternCharacters.RegularTree.Branch.Weak.nest_agree
#print axioms PatternCharacters.RegularTree.Branch.Weak.nest_derived
#print axioms PatternCharacters.RegularTree.Branch.Weak.nest_tilt
#print axioms PatternCharacters.RegularTree.Branch.Weak.nest_patch
#print axioms PatternCharacters.RegularTree.Branch.Weak.read_shift
#print axioms PatternCharacters.RegularTree.Branch.Weak.read_table
#print axioms PatternCharacters.RegularTree.Branch.Weak.isolate
#print axioms PatternCharacters.RegularTree.Branch.Weak.Layout.site_len
#print axioms PatternCharacters.RegularTree.Branch.Weak.Layout.base_len
#print axioms PatternCharacters.RegularTree.Branch.Weak.Layout.first
#print axioms PatternCharacters.RegularTree.Branch.Weak.Layout.later
#print axioms PatternCharacters.RegularTree.Branch.Weak.Layout.marked
#print axioms PatternCharacters.RegularTree.Branch.Weak.Layout.before
#print axioms PatternCharacters.RegularTree.Branch.Weak.Layout.separate
#print axioms PatternCharacters.RegularTree.Branch.Weak.Layout.same_stage
#print axioms PatternCharacters.RegularTree.Branch.Weak.Layout.base_eq
#print axioms PatternCharacters.RegularTree.Branch.Weak.Layout.antichain
#print axioms PatternCharacters.RegularTree.Branch.Weak.Layout.previous
#print axioms PatternCharacters.RegularTree.Branch.Weak.Layout.cross_base
#print axioms PatternCharacters.RegularTree.Branch.Weak.Layout.cross_stage
#print axioms PatternCharacters.RegularTree.Branch.Weak.Layout.clean_at
#print axioms PatternCharacters.RegularTree.Branch.Weak.Layout.test_clean
#print axioms PatternCharacters.RegularTree.Branch.Weak.Layout.shifted_power
#print axioms PatternCharacters.RegularTree.Branch.Weak.Layout.shifted
#print axioms PatternCharacters.RegularTree.Branch.Weak.Layout.find_cell
#print axioms PatternCharacters.RegularTree.Branch.Weak.Layout.only_cell
#print axioms PatternCharacters.RegularTree.Branch.Weak.cancel_tilt
#print axioms PatternCharacters.RegularTree.Branch.Weak.hold_tilt
#print axioms PatternCharacters.RegularTree.Branch.Weak.move_local
#print axioms PatternCharacters.RegularTree.Branch.Weak.plain_place
#print axioms PatternCharacters.RegularTree.Branch.Weak.Layout.payload_sec
#print axioms PatternCharacters.RegularTree.Branch.Weak.Layout.writes
#print axioms PatternCharacters.RegularTree.Branch.Weak.Layout.belongs
#print axioms PatternCharacters.RegularTree.Branch.Weak.Layout.read_derived
#print axioms PatternCharacters.RegularTree.Branch.Weak.Layout.decode
