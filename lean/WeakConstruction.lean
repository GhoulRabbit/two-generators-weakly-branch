import BqScale
import WeakPhases
import WeakReadout
import WeakTables

/- Schedule -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} {h r d : ℕ} {g : Aut X}

/-- Numerical hypotheses on observation intervals, periods, row lengths
and digit alphabets.  No hypothesis about a successful placement. -/
structure Schedule (d h r : ℕ) where
  n : ℕ → ℕ
  last : ℕ → ℕ
  cls : ℕ → Fin h
  T : ℕ → ℕ
  D : ℕ → ℕ
  M : ℕ → ℕ
  P : ℕ → ℕ
  inc : StrictMono n
  next : ∀ i, n i < last i
  space : ∀ i j, i < j → cls i = cls j → last i ≤ n j
  minT : ∀ i, limit h ≤ T i
  pos : ∀ i, 0 < P i
  per : ∀ i, (d * limit h).factorial ∣ P i
  old : ∀ i j, i < j → cls i = cls j → d.factorial^n i ∣ P j
  room : ∀ i, Room r (D i) (M i) (P i) (delta (cls i)) (T i)
  budget : ∀ j, ((d * limit h : ℕ) : ℝ) *
    (∑ i ∈ Finset.range j, (M i : ℝ) * (r+1 : ℕ) / T i) < 1

structure Selection (g : Aut X) (B : Schedule (Nat.card X) h r) where
  C : ℕ → Type
  key : ∀ i, C i → Label r (B.D i)
  keys : ∀ i, Function.Injective (key i)
  rep : ∀ i, C i → List X
  len : ∀ i a, (rep i a).length = B.n i
  long : ∀ i a, B.T i ≤ period g (rep i a)
  cycles : ∀ i a b (u v : ℕ), act (g^u) (rep i a) = act (g^v) (rep i b) → a = b

namespace Selection

variable {B : Schedule (Nat.card X) h r} (Q : Selection g B)

abbrev Times (i : ℕ) := Q.C i → ℕ
def origin (i : ℕ) (t : Q.Times i) (a : Q.C i) := act (g^t a) (Q.rep i a)
def anchor (i : ℕ) (t : Q.Times i) (x : Slot r (B.M i)) (a : Q.C i) :=
  act (g^(B.P i * offset (Q.key i a) x)) (Q.origin i t a)

theorem origin_len (i : ℕ) (t : Q.Times i) (a : Q.C i) :
    (Q.origin i t a).length = B.n i := by rw [origin,length_preserved,Q.len]

theorem anchor_len (i : ℕ) (t : Q.Times i) (x : Slot r (B.M i)) (a : Q.C i) :
    (Q.anchor i t x a).length = B.n i := by rw [anchor,length_preserved,Q.origin_len]

theorem origin_cyc (i : ℕ) (t : Q.Times i) (a b : Q.C i) (u v : ℕ)
    (e : act (g^u) (Q.origin i t a) = act (g^v) (Q.origin i t b)) : a = b := by
  rw [origin,origin,← walk,← walk] at e
  exact Q.cycles i a b _ _ e

theorem sparse_anchor (i : ℕ) (t : Q.Times i) (x : Slot r (B.M i)) :
    Thin g (B.T i) (Set.range (Q.anchor i t x)) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨a,rfl⟩
    rw [anchor,along,origin,along]
    exact Q.long i a
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    rw [Q.anchor_len,Q.anchor_len]
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ j e
    rw [anchor,anchor,← walk] at e
    obtain rfl := Q.origin_cyc i t a b _ _ e
    rfl

variable [Finite X]

def Safe (j : ℕ) (f : ∀ i, i < j → Q.Times i) (t : Q.Times j) :=
  (∀ a, Painted (marks g h) (Q.origin j t a) (low (B.cls j))) ∧
    (∀ i (p : i < j) x a b, apart (Q.anchor i (f i p) x a) (Q.origin j t b))

end Selection

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Choose -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} [Finite X] {g : Aut X} {h r : ℕ}

namespace Selection
variable {B : Schedule (Nat.card X) h r} (Q : Selection g B)

theorem reserve (j : ℕ) (f : ∀ i, i < j → Q.Times i) (b : Q.C j) :
    ∃ z : ℕ, Painted (marks g h) (act (g^z) (Q.rep j b)) (low (B.cls j)) ∧
      ∀ i (p : i < j) x a, apart (Q.anchor i (f i p) x a) (act (g^z) (Q.rep j b)) := by
  let v := Q.rep j b
  let S (i : ℕ) := if p : i < j then
    forbidden g v (fun x => Set.range (Q.anchor i (f i p) x)) else ∅
  have u (i) (p : i < j) : B.T i * (S i).card ≤ B.M i * (r+1) * period g v := by
    dsimp only [S]
    rw [dite_eq_left p]
    exact bound_forbidden v (Q.sparse_anchor _ _)
  have d := capacity S (fun i => Nat.lt_trans Nat.one_pos (limit_gt h) |>.trans_le
    (B.minT i)) (period_pos g v) u (B.budget j)
  obtain ⟨z,hz,free,paint⟩ := unblocked (low (B.cls j))
    ((B.minT j).trans (Q.long j b)) _ d
  refine ⟨z,paint,?_⟩
  intro i p x a
  constructor
  · intro e
    apply free
    refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr p,?_⟩
    dsimp only [S]
    rw [dite_eq_left p]
    exact forbidden_mem (x:=x) hz (Set.mem_range_self a) e
  · intro e
    have q := e.length_le
    rw [length_preserved,Q.len,Q.anchor_len] at q
    exact not_le_of_gt (B.inc p) q

theorem extend_step (j : ℕ) (f : ∀ i, i < j → Q.Times i) :
    ∃ t : Q.Times j, Q.Safe j f t := by
  choose t p u using Q.reserve j f
  exact ⟨t,p,fun i d x a b => u b i d x a⟩

def times : ∀ i, Q.Times i :=
  Nat.lt_wfRel.wf.fix (fun j f => (Q.extend_step j f).choose)

theorem available (j : ℕ) :
    Q.Safe j (fun i _ => Q.times i) (Q.times j) := by
  have e : Q.times j = (Q.extend_step j (fun i _ => Q.times i)).choose := by
    unfold times
    rw [WellFounded.fix_eq]
  rw [e]
  exact (Q.extend_step j _).choose_spec

def layout : Layout g h r where
  n := B.n
  last := B.last
  cls := B.cls
  C := Q.C
  D := B.D
  M := B.M
  P := B.P
  key := Q.key
  keys := Q.keys
  org := fun i => Q.origin i (Q.times i)
  len := fun i => Q.origin_len i _
  orbits := fun i => Q.origin_cyc i _
  phase := marks g h
  paint := fun i => (Q.available i).1
  uniform := fun i w e =>
    (Nat.dvd_factorial (period_pos g w) (mark_bound e)).trans (B.per i)
  pos := B.pos
  room := by
    intro i a
    rw [origin,along]
    exact le_trans (B.room i) (Q.long i a)
  next := B.next
  space := B.space
  fixes := fun i j u e => freeze g (B.old i j u e)
  fresh := fun i j u _ a b x => (Q.available j).2 i u x a b

theorem covers (i : ℕ) (a : Q.C i) (z : ℕ) :
    Q.layout.OnCycle i (act (g^z) (Q.rep i a)) := by
  obtain ⟨k,e⟩ := roll_back g (Q.rep i a) (Q.times i a)
  refine ⟨a,z+k,?_⟩
  change act (g^(z+k)) (act (g^(Q.times i a)) (Q.rep i a)) = _
  rw [walk,e]

theorem selected {i : ℕ} {v : List X} (u : Q.layout.OnCycle i v) :
    ∃ a : Q.C i, ∃ z : ℕ, act (g^z) (Q.rep i a) = v := by
  obtain ⟨a,k,rfl⟩ := u
  exact ⟨a,k+Q.times i a,walk ..⟩

end Selection

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Quota -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} {g : Aut X} {v : List X} {m t : ℕ}

theorem placed_deep {a : Aut X} (b : a ∈ level X (m-v.length)) :
    place v a ∈ level X m := by
  intro w len
  by_cases q : v <+: w
  · obtain ⟨u,rfl⟩ := q
    rw [List.length_append] at len
    rw [place_on,b u (by omega)]
  · exact place_off _ q

theorem read_shallow {a b : Aut X} (f : Agreement m a b) (v : List X) :
    Agreement (m-v.length) (readSection a v) (readSection b v) := by
  apply ext_level
  intro w hw
  by_cases q : v.length ≤ m
  · have e := eq_level f (v++w) (by rw [List.length_append];omega)
    rw [below_act,below_act,eq_level f v q] at e
    exact List.append_cancel_left e
  · rw [show w = [] from List.length_eq_zero_iff.mp (by omega)]
    simp

theorem project_patch (v : List X) (m : ℕ) {a b : Aut X}
    (e : Agreement (m-v.length) a b) : Agreement m (place v a) (place v b) := by
  unfold Agreement
  rw [← place_inv,← place_mul]
  exact placed_deep e

theorem same_view {a b : Aut X} :
    view v m a = view v m b ↔ window X (m-v.length) a = window X (m-v.length) b := by
  constructor
  · intro e
    have q := read_shallow (a:=place v a) (b:=place v b) (m:=m)
      (QuotientGroup.eq.mp e) v
    rw [place_sec,place_sec] at q
    exact agree_image q
  · intro e
    exact agree_image (project_patch v m (QuotientGroup.eq.mp e))

variable [Finite X]

theorem factor_size (G : Sg X) (v : List X) (m : ℕ) :
    Nat.card (factorAt G v m) ≤ (level X (m-v.length)).index := by
  rw [← whole_view]
  let K := allowed G v
  have u : ∀ z : (K.map (view v m)), ∃ a ∈ K, view v m a = z.val := fun z => z.property
  choose f _ hf using u
  let e := fun z => window X (m-v.length) (f z)
  apply Nat.card_le_card_of_injective e
  intro x y h
  exact Subtype.ext ((hf x).symm.trans (Eq.trans (same_view.mpr h) (hf y)))

def numGen (X : Type) (n m : ℕ) := letters X * Nat.card X ^ (m-n)

theorem gen_bound (d : 2 ≤ Nat.card X) (G : Sg X) (v : List X) (m : ℕ) :
    Nat.card (factorAt G v m) ≤ 2^numGen X v.length m := by
  refine (factor_size ..).trans ((cut_bound d _).trans ?_)
  rw [numGen,pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Decode -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} [Finite X] {g : Aut X} {h r n D : ℕ}

theorem code_select {C : Type} (f : C → List X) (inj : Function.Injective f)
    (len : ∀ x, (f x).length = n) (c : Nat.card X ^ n ≤ D^r) :
    Nonempty (C ↪ Label r D) := by
  let e : C ↪ Row X n :=
    ⟨fun x => ⟨f x,len x⟩,fun _ _ q => inj (congrArg Subtype.val q)⟩
  let := Fintype.ofFinite (Row X n)
  let := Fintype.ofInjective _ e.injective
  have b := Nat.card_le_card_of_injective _ e.injective
  rw [row_card,Nat.card_eq_fintype_card] at b
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  exact b.trans c

def sweep (g : Aut X) (U : Set (List X)) :=
  {v | ∃ u ∈ U, ∃ j : ℕ, act (g^j) u = v}

omit [Finite X] in
theorem rep_len {V : Set (List X)} (e : ∀ v ∈ V, v.length = n)
    (a : ↥(leader g '' V)) : a.val.length = n := by
  have q := a.property
  obtain ⟨v,hv,p⟩ := q
  obtain ⟨j,t⟩ := leads g v
  rw [← p,← t,length_preserved,e _ hv]

namespace Schedule

variable (B : Schedule (Nat.card X) h r)

theorem representatives (U : ℕ → Set (List X))
    (len : ∀ i, ∀ v ∈ U i, v.length = B.n i)
    (long : ∀ i, ∀ v ∈ U i, B.T i ≤ period g v)
    (keys : ∀ i, Nat.card X ^ B.n i ≤ B.D i ^ r) :
    ∃ Q : Selection g B, ∀ i v, Q.layout.OnCycle i v ↔ v ∈ sweep g (U i) := by
  let C (i : ℕ) := ↥(leader g '' U i)
  let key (i : ℕ) : C i ↪ Label r (B.D i) :=
    (code_select (fun x : C i => x.val) Subtype.val_injective
      (rep_len (g:=g) (len i)) (keys i)).some
  have p (i) (x : C i) : B.T i ≤ period g x.val := by
    obtain ⟨y,hy,e⟩ := x.property
    obtain ⟨j,t⟩ := leads g y
    rw [← e,← t,along]
    exact long _ _ hy
  have fixed (i) (a : C i) : leader g a.val = a.val := by
    obtain ⟨y,_,e⟩ := a.property
    obtain ⟨j,t⟩ := leads g y
    rw [← e,← t,lead_eq,t]
  have cyc (i) (a b : C i) (u v : ℕ) (e : act (g^u) a.val = act (g^v) b.val) : a=b := by
    have t := congrArg (leader g) e
    rw [lead_eq,lead_eq,fixed i a,fixed i b] at t
    exact Subtype.ext t
  let Q : Selection g B := ⟨C,fun i => key i,fun i => (key i).injective,
    fun _ x => x.val,fun i => rep_len (len i),p,cyc⟩
  refine ⟨Q,fun i v => ⟨fun u => ?_,?_⟩⟩
  · obtain ⟨a,j,rfl⟩ := Q.selected u
    change C i at a
    obtain ⟨y,hy,e⟩ := a.property
    obtain ⟨k,t⟩ := leads g y
    refine ⟨y,hy,j+k,?_⟩
    change act (g^(j+k)) y = act (g^j) a.val
    rw [walk,t,e]
  · rintro ⟨y,hy,j,rfl⟩
    let a : C i := ⟨leader g y,Set.mem_image_of_mem _ hy⟩
    obtain ⟨k,t⟩ := leads g y
    obtain ⟨d,m⟩ := roll_back g y k
    have z : act (g^(j+d)) (Q.rep i a) = act (g^j) y := by
      change act (g^(j+d)) (leader g y) = _
      rw [← t,walk,m]
    exact z ▸ Q.covers i a (j+d)

/-- The decoding proposition, with arbitrary selected long cycles.
One witness works for all stages, all cycles and all shallower quotients. -/
theorem recovery (d : 2 ≤ Nat.card X) (hr : 0 < r)
    {G : Sg X} (closed : hull G ≤ G) (hg : g ∈ G)
    (tables : ∀ i, B.M i = numGen X (B.n i) (B.last i) ^ (r+1))
    (keys : ∀ i, Nat.card X ^ B.n i ≤ B.D i ^ r)
    (U : ℕ → Set (List X)) (len : ∀ i, ∀ v ∈ U i, v.length = B.n i)
    (long : ∀ i, ∀ v ∈ U i, B.T i ≤ period g v) :
    ∃ b ∈ G, (∀ w, (∀ i, ∀ v ∈ sweep g (U i), ¬ v <+: w) → act b w = w) ∧
      ∀ H : Sg X, g ∈ H → b ∈ H → ∀ i, ∀ v ∈ sweep g (U i), ∀ m ≤ B.last i,
        lower (factorAt G v m) r ≤ (⁅H,H⁆ : Sg X).map (window X m) := by
  obtain ⟨Q,e⟩ := B.representatives U len long keys
  have lim (i) (a : Q.layout.C i) :
      Nat.card (factorAt G (Q.layout.org i a) (B.last i)) ≤ 2^numGen X (B.n i) (B.last i) := by
    have z := gen_bound d G (Q.layout.org i a) (B.last i)
    rw [Q.layout.len] at z
    exact z
  obtain ⟨b,hb,off,read⟩ := Q.layout.transmit closed hg hr
    (A:=fun i => numGen X (B.n i) (B.last i)) tables lim
  exact ⟨b,hb,fun w p => off w (fun i v a => p i v ((e i v).mp a)),
    fun H a c i v u => read H a c i v ((e i v).mpr u)⟩

end Schedule

end Weak
end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.Weak.Selection.origin_len
#print axioms PatternCharacters.RegularTree.Branch.Weak.Selection.anchor_len
#print axioms PatternCharacters.RegularTree.Branch.Weak.Selection.origin_cyc
#print axioms PatternCharacters.RegularTree.Branch.Weak.Selection.sparse_anchor
#print axioms PatternCharacters.RegularTree.Branch.Weak.Selection.reserve
#print axioms PatternCharacters.RegularTree.Branch.Weak.Selection.extend_step
#print axioms PatternCharacters.RegularTree.Branch.Weak.Selection.available
#print axioms PatternCharacters.RegularTree.Branch.Weak.Selection.covers
#print axioms PatternCharacters.RegularTree.Branch.Weak.Selection.selected
#print axioms PatternCharacters.RegularTree.Branch.Weak.placed_deep
#print axioms PatternCharacters.RegularTree.Branch.Weak.read_shallow
#print axioms PatternCharacters.RegularTree.Branch.Weak.project_patch
#print axioms PatternCharacters.RegularTree.Branch.Weak.same_view
#print axioms PatternCharacters.RegularTree.Branch.Weak.factor_size
#print axioms PatternCharacters.RegularTree.Branch.Weak.gen_bound
#print axioms PatternCharacters.RegularTree.Branch.Weak.code_select
#print axioms PatternCharacters.RegularTree.Branch.Weak.rep_len
#print axioms PatternCharacters.RegularTree.Branch.Weak.Schedule.representatives
#print axioms PatternCharacters.RegularTree.Branch.Weak.Schedule.recovery
