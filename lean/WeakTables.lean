import WeakReadout

/- Normal -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters

private theorem perm_inv_act {Y : Type*} (a : Equiv.Perm Y) (x : Y) :
    a⁻¹ (a x) = x := a.symm_apply_apply x

namespace RegularTree
namespace Branch
namespace Weak


variable {F J : Type} [Group F] [Group J]

/-- Index zero is the entire subgroup. -/
def lower (H : Subgroup F) : ℕ → Subgroup F
  | 0 => H
  | r+1 => ⁅lower H r,H⁆

theorem lower_map (H : Subgroup F) (f : F →* J) (r : ℕ) :
    (lower H r).map f = lower (H.map f) r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [lower,lower,Subgroup.map_commutator,ih]

theorem lower_sub (H : Subgroup F) (r : ℕ) : lower H r ≤ H := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [lower,Subgroup.commutator_le]
    intro x hx y hy
    exact H.mul_mem (H.mul_mem (H.mul_mem (ih hx) hy) (H.inv_mem (ih hx))) (H.inv_mem hy)

variable {H R : Subgroup F}

theorem move_into {x y : F} (u : H ≤ (Subgroup.normalizer (R : Set F))) (a : x ∈ H) (b : y ∈ R) :
    x*y*x⁻¹ ∈ R := ((Subgroup.mem_normalizer_iff.mp (u a)) _).mp b

def centralOver (u : H ≤ (Subgroup.normalizer (R : Set F))) (Z : Set F) : Subgroup F where
  carrier := {x | x ∈ H ∧ ∀ z ∈ Z, ⁅x,z⁆ ∈ R}
  one_mem' := ⟨H.one_mem,fun z _ => by rw [commutatorElement_one_left];exact R.one_mem⟩
  mul_mem' := by
    rintro a b ⟨ha,f⟩ ⟨hb,k⟩
    refine ⟨H.mul_mem ha hb,fun z hz => ?_⟩
    have e : ⁅a*b,z⁆ = (a*⁅b,z⁆*a⁻¹)*⁅a,z⁆ := by
      simp only [commutatorElement_def]
      group
    rw [e]
    exact R.mul_mem (move_into u ha (k _ hz)) (f _ hz)
  inv_mem' := by
    rintro a ⟨ha,f⟩
    refine ⟨H.inv_mem ha,fun z hz => ?_⟩
    have e : ⁅a⁻¹,z⁆ = a⁻¹*⁅a,z⁆⁻¹*(a⁻¹)⁻¹ := by
      simp only [commutatorElement_def]
      group
    rw [e]
    exact move_into u (H.inv_mem ha) (R.inv_mem (f _ hz))

theorem inv_inside {x y : F} (p : ⁅x,y⁆ ∈ R) : ⁅y,x⁆ ∈ R := by
  rw [← commutatorElement_inv]
  exact R.inv_mem p

theorem check_gens {S : Set F} (e : Subgroup.closure S = H)
    (u : H ≤ (Subgroup.normalizer (R : Set F))) {x : F} (hx : x ∈ H) (p : ∀ y ∈ S, ⁅x,y⁆ ∈ R) :
    x ∈ centralOver u H := by
  have sub : H ≤ centralOver u {x} := by
    apply e.ge.trans
    rw [Subgroup.closure_le]
    intro y hy
    refine ⟨e ▸ Subgroup.subset_closure hy,?_⟩
    rintro b (rfl : b = x)
    exact inv_inside (p y hy)
  exact ⟨hx,fun y hy => inv_inside ((sub hy).2 x rfl)⟩

theorem normal_over (u : H ≤ (Subgroup.normalizer (R : Set F))) : H ≤ (Subgroup.normalizer (centralOver u H : Set F)) := by
  have step : ∀ a ∈ H, ∀ x ∈ centralOver u H, a*x*a⁻¹ ∈ centralOver u H := by
    rintro a ha x ⟨hx,f⟩
    refine ⟨move_into Subgroup.le_normalizer ha hx,fun y hy => ?_⟩
    let z := a⁻¹*y*(a⁻¹)⁻¹
    have e : ⁅a*x*a⁻¹,y⁆ = a*⁅x,z⁆*a⁻¹ := by
      simp only [commutatorElement_def,z]
      group
    rw [e]
    exact move_into u ha (f _ (move_into Subgroup.le_normalizer (H.inv_mem ha) hy))
  intro a ha
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  refine ⟨step a ha x,fun k => ?_⟩
  simpa [mul_assoc] using step _ (H.inv_mem ha) _ k

theorem nested_in {S : Set F} (e : Subgroup.closure S = H)
    {x : F} (hx : x ∈ H) (l : List F) (p : ∀ y ∈ l, y ∈ S) : nest x id l ∈ H := by
  induction l generalizing x with
  | nil => exact hx
  | cons s l ih =>
    have h : s ∈ H := e ▸ Subgroup.subset_closure (p s (by simp))
    rw [nest_cons]
    exact ih (H.mul_mem (H.mul_mem (H.mul_mem hx h) (H.inv_mem hx)) (H.inv_mem h))
      (fun _ y => p _ (List.mem_cons_of_mem _ y))

theorem normal_generation {S : Set F} (e : Subgroup.closure S = H)
    (u : H ≤ (Subgroup.normalizer (R : Set F))) {r : ℕ}
    (p : ∀ x ∈ S, ∀ l : List F, l.length = r → (∀ y ∈ l, y ∈ S) → nest x id l ∈ R) :
    lower H r ≤ R := by
  induction r generalizing R with
  | zero =>
    rw [lower,← e,Subgroup.closure_le]
    exact fun x hx => p x hx [] rfl (by simp)
  | succ r ih =>
    have a : lower H r ≤ centralOver u H := by
      apply ih (normal_over u)
      intro x hx l hl q
      have k : x ∈ H := e ▸ Subgroup.subset_closure hx
      apply check_gens e u (nested_in e k l q)
      intro y hy
      rw [← show id y = y from rfl,← nest_snoc x id]
      exact p x hx _ (by simp [hl]) (by
        intro z hz
        rcases List.mem_append.mp hz with t|t
        · exact q _ t
        · simpa using (List.mem_singleton.mp t).symm ▸ hy)
    rw [lower,Subgroup.commutator_le]
    exact fun x hx => (a hx).2

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Window -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} {F : Type} [Group F] {r m : ℕ}

abbrev window (X : Type) (m : ℕ) := QuotientGroup.mk' (level X m)

abbrev view (v : List X) (m : ℕ) := (window X m).comp (putAt v)

theorem agree_image {a b : Aut X} (e : Agreement m a b) :
    window X m a = window X m b := QuotientGroup.eq.mpr e

theorem view_image (v : List X) (m : ℕ) (x : Aut X) :
    view v m x = window X m (place v x) := rfl

def caught (v : List X) (m : ℕ) (H : Sg X) :=
  (⁅H,H⁆.map (window X m)).comap (view v m)

theorem catches {v : List X} {H : Sg X} {y b : Aut X}
    (hy : y ∈ ⁅H,H⁆) (e : Agreement m y (place v b)) : b ∈ caught v m H :=
  show window X m (place v b) ∈ (⁅H,H⁆ : Sg X).map (window X m) from
    ⟨y,hy,agree_image e⟩

theorem catches_move {v : List X} {H : Sg X} {a b x : Aut X}
    (ha : a ∈ H) (f : Works a v b) (u : x ∈ caught v m H) :
    tilt b x ∈ caught v m H := by
  change window X m (place v x) ∈ (⁅H,H⁆ : Sg X).map (window X m) at u
  obtain ⟨y,hy,e⟩ := u
  change window X m (place v (tilt b x)) ∈ (⁅H,H⁆ : Sg X).map (window X m)
  refine ⟨tilt a y,(stable_self H).derived ha hy,?_⟩
  have p : tilt a (place v x) = place v (tilt b x) := by
    rw [move_local f.fixed,f.sectionAt]
  rw [← p]
  simp only [tilt,map_mul,e]

theorem catches_normal {v : List X} {H : Sg X} {a b : Aut X}
    (ha : a ∈ H) (f : Works a v b) (m : ℕ) : b ∈ (Subgroup.normalizer (caught v m H : Set (Aut X))) := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  refine ⟨catches_move ha f,fun u => ?_⟩
  have k : tilt b x ∈ caught v m H := u
  have t := catches_move (H.inv_mem ha) f.inv k
  rwa [cancel_tilt] at t

theorem by_list (x : F) (l : List F) {S : Set F} (h : l.length = r)
    (p : ∀ y ∈ l, y ∈ S) :
    ∃ f : Fin r → F, (∀ s, f s ∈ S) ∧ nest x id l = nest x f (List.finRange r) := by
  subst r
  refine ⟨l.get,fun i => p _ (List.get_mem _ _),?_⟩
  have e : ∀ (u : Fin l.length → F) (a : F) (t : List (Fin l.length)),
      nest a id (t.map u) = nest a u t := by
    intro u a t
    induction t generalizing a with
    | nil => rfl
    | cons s t ih => rw [List.map_cons,nest_cons,nest_cons]; exact ih _
  have q := e l.get x (List.finRange l.length)
  rw [← List.ofFn_eq_map,List.ofFn_get] at q
  exact q

theorem gamma_image {S : Set F} {R : Subgroup F}
    (move : ∀ x ∈ S, x ∈ (Subgroup.normalizer (R : Set F)))
    (p : ∀ x ∈ S, ∀ f : Fin r → F, (∀ s, f s ∈ S) → nest x f (List.finRange r) ∈ R) :
    lower (Subgroup.closure S) r ≤ R := by
  apply normal_generation rfl ((Subgroup.closure_le _).mpr move)
  intro x hx l hl q
  obtain ⟨f,t,e⟩ := by_list x _ hl q
  rw [e]
  exact p _ hx _ t

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Recover -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} {g : Aut X} {h r m : ℕ}

def rigid (G : Sg X) (v : List X) := G ⊓ (putAt v).range
def factorAt (G : Sg X) (v : List X) (m : ℕ) := (rigid G v).map (window X m)

theorem rigid_iff {G : Sg X} {v : List X} {x : Aut X} :
    x ∈ rigid G v ↔ x ∈ G ∧ ∃ a, place v a = x := Iff.rfl

theorem factor_patch {G : Sg X} {v : List X} {x : Aut X} (e : place v x ∈ G) (m : ℕ) :
    view v m x ∈ factorAt G v m :=
  ⟨_,rigid_iff.mpr ⟨e,x,rfl⟩,rfl⟩

theorem gamma_caught {H G : Sg X} {v : List X} {Y : Set (Aut X)}
    (gen : factorAt G v m ≤ (Subgroup.closure Y).map (view v m))
    (p : lower (Subgroup.closure Y) r ≤ caught v m H) :
    lower (factorAt G v m) r ≤ (⁅H,H⁆ : Sg X).map (window X m) := by
  have a : lower (factorAt G v m) r ≤ lower ((Subgroup.closure Y).map (view v m)) r := by
    clear p
    induction r with
    | zero => exact gen
    | succ r ih =>
      rw [lower,lower]
      exact Subgroup.commutator_mono ih gen
  rw [← lower_map] at a
  exact a.trans ((Subgroup.map_le_iff_le_comap).mpr p)

namespace Layout
variable [Finite X] (B : Layout g h r)

def Filled (d : B.Cell → Aut X) (i : ℕ) (a : B.C i) (Y : Set (Aut X)) : Prop :=
  ∀ x ∈ Y, ∀ f : Fin r → Aut X, (∀ s, f s ∈ Y) → ∃ j : Fin (B.M i),
    d (B.initial i a j) = x ∧ ∀ s, d (B.nextCell i a j s) = f s

theorem recover_origin {d : B.Cell → Aut X} {H G : Sg X} (hg : g ∈ H)
    (hs : B.signal d ∈ H) (hr : 0 < r) {i : ℕ} {a : B.C i} {Y : Set (Aut X)}
    (p : B.Filled d i a Y)
    (gen : factorAt G (B.org i a) (B.last i) ≤
      (Subgroup.closure Y).map (view (B.org i a) (B.last i))) :
    lower (factorAt G (B.org i a) (B.last i)) r ≤
      (⁅H,H⁆ : Sg X).map (window X (B.last i)) := by
  apply gamma_caught gen
  apply gamma_image
  · intro x hx
    obtain ⟨j,e,_⟩ := p x hx (fun _ => x) (fun _ => hx)
    rw [← e]
    exact catches_normal (turn_mem (H.inv_mem (H.pow_mem hg _)) hs)
      (B.writes d (B.initial i a j)) _
  · intro x hx f hf
    obtain ⟨j,u,w⟩ := p x hx f hf
    have eq := B.decode d hr i a j (List.finRange r) List.mem_finRange
    rw [u,funext w] at eq
    have ne : List.finRange r ≠ [] := fun t => by
      have k := List.mem_finRange (⟨0,hr⟩ : Fin r)
      rw [t] at k
      exact List.not_mem_nil k
    exact catches (B.read_derived d hg hs i a j ne) eq

end Layout

theorem rigid_turn {G : Sg X} {a x : Aut X} {v : List X} (ha : a ∈ G)
    (e : x ∈ rigid G v) : tilt a x ∈ rigid G (act a v) := by
  obtain ⟨hx,y,rfl⟩ := rigid_iff.mp e
  exact rigid_iff.mpr ⟨turn_mem ha hx,_,(turn_place _ _ _).symm⟩

theorem rigid_map {G : Sg X} {a : Aut X} (ha : a ∈ G) (v : List X) :
    rigid G (act a v) = (rigid G v).map (MulAut.conj a).toMonoidHom := by
  apply le_antisymm
  · intro x hx
    have e := rigid_turn (G.inv_mem ha) hx
    rw [act_inv,perm_inv_act] at e
    refine ⟨_,e,?_⟩
    change tilt a (tilt a⁻¹ x) = x
    rw [tilt_chain,mul_inv_cancel,one_tilt]
  · rintro x ⟨z,hz,rfl⟩
    exact rigid_turn ha hz

theorem transport_lower {H G : Sg X} {a : Aut X} {v : List X} (h : a ∈ G) (e : a ∈ H)
    (u : lower (factorAt G v m) r ≤ (⁅H,H⁆ : Sg X).map (window X m)) :
    lower (factorAt G (act a v) m) r ≤ (⁅H,H⁆ : Sg X).map (window X m) := by
  unfold factorAt at *
  rw [← lower_map] at u
  rw [← lower_map,rigid_map h,← lower_map]
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  obtain ⟨y,hy,b⟩ := u ⟨x,hx,rfl⟩
  refine ⟨tilt a y,(stable_self H).derived e hy,?_⟩
  change window X m (tilt a y) = window X m (tilt a x)
  simp only [tilt,map_mul,b]

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Greedy -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {F J : Type} [Group F] [Group J]

theorem proper_growth {S T : Subgroup J} [Finite T] (u : S ≤ T) (ne : ¬ T ≤ S) :
    Nat.card S * 2 ≤ Nat.card T := by
  obtain ⟨k,e⟩ := Subgroup.card_dvd_of_le u
  have p : 2 ≤ k := by
    by_contra! d
    have a := Nat.mul_le_mul_left (Nat.card S) (show k ≤ 1 by omega)
    rw [mul_one,← e] at a
    exact ne (Subgroup.eq_of_le_of_card_ge u a).ge
  rw [e]
  exact Nat.mul_le_mul_left _ p

theorem greedy [Finite J] (K : Subgroup F) (φ : F →* J) (n : ℕ) :
    ∃ f : Fin n → F, (∀ i, f i ∈ K) ∧
      (K.map φ ≤ (Subgroup.closure (Set.range f)).map φ ∨
        2^n ≤ Nat.card ((Subgroup.closure (Set.range f)).map φ)) := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0,fun i => i.elim0,Or.inr ?_⟩
    rw [pow_zero]
    exact Nat.card_pos
  | succ n ih =>
    obtain ⟨f,hf,w⟩ := ih
    let S := (Subgroup.closure (Set.range f)).map φ
    have more : ∃ a ∈ K, K.map φ ≤ S ∨ φ a ∉ S := by
      by_cases e : K.map φ ≤ S
      · exact ⟨1,K.one_mem,Or.inl e⟩
      · obtain ⟨z,⟨a,ha,rfl⟩,nz⟩ := Set.not_subset.mp e
        exact ⟨a,ha,Or.inr nz⟩
    obtain ⟨a,ha,p⟩ := more
    let f' : Fin (n+1) → F := Fin.cons a f
    let T := (Subgroup.closure (Set.range f')).map φ
    have grow : S ≤ T := by
      apply Subgroup.map_mono
      apply Subgroup.closure_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨i.succ,Fin.cons_succ _ _ _⟩
    refine ⟨f',fun i => Fin.cases ha hf i,?_⟩
    rcases w with e|e
    · exact Or.inl (e.trans grow)
    rcases p with b|b
    · exact Or.inl (b.trans grow)
    have ins : φ a ∈ T := ⟨a,Subgroup.subset_closure ⟨0,Fin.cons_zero _ _⟩,rfl⟩
    right
    rw [pow_succ]
    exact (Nat.mul_le_mul_right 2 e).trans (proper_growth grow (fun h => b (h ins)))

theorem small_list [Finite J] (K : Subgroup F) (φ : F →* J) {n : ℕ}
    (e : Nat.card (K.map φ) ≤ 2^n) :
    ∃ f : Fin n → F, (∀ i, f i ∈ K) ∧ K.map φ ≤ (Subgroup.closure (Set.range f)).map φ := by
  obtain ⟨f,hf,u⟩ := greedy K φ n
  refine ⟨f,hf,u.elim id (fun z => ?_)⟩
  have h : Subgroup.closure (Set.range f) ≤ K := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    exact hf i
  exact (Subgroup.eq_of_le_of_card_ge (Subgroup.map_mono h) (e.trans z)).ge

variable {X : Type}

def allowed (G : Sg X) (v : List X) := G.comap (putAt v)

theorem whole_view (G : Sg X) (v : List X) (m : ℕ) :
    (allowed G v).map (view v m) = factorAt G v m := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact factor_patch hx _
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨h,x,rfl⟩ := rigid_iff.mp hy
    exact ⟨x,h,rfl⟩

theorem generators [Finite X] {G : Sg X} {v : List X} {m n : ℕ}
    (e : Nat.card (factorAt G v m) ≤ 2^n) :
    ∃ f : Fin n → Aut X, (∀ i, place v (f i) ∈ G) ∧
      factorAt G v m ≤ (Subgroup.closure (Set.range f)).map (view v m) := by
  rw [← whole_view] at e ⊢
  exact small_list (allowed G v) (view v m) e

def tuples (r n M : ℕ) (e : M = n^(r+1)) :
    Fin M ≃ (Option (Fin r) → Fin n) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fun,Fintype.card_option];simp [e])

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Transmit -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} {g : Aut X} {h r m d : ℕ}

theorem project_lower {A B : Sg X} (p : d ≤ m)
    (e : lower (A.map (window X m)) r ≤ B.map (window X m)) :
    lower (A.map (window X d)) r ≤ B.map (window X d) := by
  let f := QuotientGroup.map (level X m) (level X d) (MonoidHom.id _) (level_le p)
  have t (K : Sg X) : (K.map (window X m)).map f = K.map (window X d) := by
    rw [Subgroup.map_map]
    rfl
  have z := Subgroup.map_mono (f:=f) e
  rwa [lower_map,t,t] at z

namespace Layout
variable (B : Layout g h r)

def write {A : ℕ → ℕ} (t : ∀ i, B.M i = (A i)^(r+1))
    (f : ∀ i, B.C i → Fin (A i) → Aut X) (k : B.Cell) :=
  f k.step k.cyc (tuples r (A k.step) _ (t k.step) k.posn.row k.posn.role)

theorem write_filled {A : ℕ → ℕ} (t : ∀ i, B.M i = (A i)^(r+1))
    (f : ∀ i, B.C i → Fin (A i) → Aut X) (i : ℕ) (a : B.C i) :
    B.Filled (B.write t f) i a (Set.range (f i a)) := by
  rintro _ ⟨z,rfl⟩ y hy
  choose v hv using hy
  let u : Option (Fin r) → Fin (A i) := fun q => q.elim z v
  let j := (tuples r _ _ (t i)).symm u
  have e : tuples r _ _ (t i) j = u := Equiv.apply_symm_apply _ _
  refine ⟨j,?_,?_⟩
  · simp only [write,initial,start]
    exact congrArg (f i a) (congrFun e none)
  · intro s
    simp only [write,nextCell,item]
    exact (congrArg (f i a) (congrFun e (some s))).trans (hv s)

def OnCycle (i : ℕ) (v : List X) : Prop :=
  ∃ a : B.C i, ∃ j : ℕ, act (g^j) (B.org i a) = v

variable [Finite X]

/-- One additional element suffices simultaneously at every stage,
for every selected cycle and throughout the observation interval.
The ambient tree group need not be self-similar. -/
theorem transmit {G : Sg X} (closed : hull G ≤ G) (hg : g ∈ G)
    (hr : 0 < r) {A : ℕ → ℕ} (tables : ∀ i, B.M i = (A i)^(r+1))
    (enough : ∀ i a, Nat.card (factorAt G (B.org i a) (B.last i)) ≤ 2^(A i)) :
    ∃ b ∈ G,
      (∀ w, (∀ i v, B.OnCycle i v → ¬ v <+: w) → act b w = w) ∧
      ∀ H : Sg X, g ∈ H → b ∈ H →
        ∀ i v, B.OnCycle i v → ∀ m ≤ B.last i,
          lower (factorAt G v m) r ≤ (⁅H,H⁆ : Sg X).map (window X m) := by
  choose f u t using fun i a => generators (enough i a)
  let d := B.write tables f
  refine ⟨B.signal d,B.belongs closed hg d (fun k => u _ _ _),?_,?_⟩
  · intro w off
    apply (patched B.antichain (B.payload d)).2
    intro k _
    exact off k.step (B.site k) ⟨k.cyc,_,rfl⟩
  · rintro H ha hb i _ ⟨a,j,rfl⟩ m hm
    have z := B.recover_origin ha hb hr (B.write_filled tables f i a) (t i a)
    exact project_lower hm (transport_lower (G.pow_mem hg j) (H.pow_mem ha j) z)

end Layout

end Weak
end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.Weak.lower_map
#print axioms PatternCharacters.RegularTree.Branch.Weak.lower_sub
#print axioms PatternCharacters.RegularTree.Branch.Weak.move_into
#print axioms PatternCharacters.RegularTree.Branch.Weak.inv_inside
#print axioms PatternCharacters.RegularTree.Branch.Weak.check_gens
#print axioms PatternCharacters.RegularTree.Branch.Weak.normal_over
#print axioms PatternCharacters.RegularTree.Branch.Weak.nested_in
#print axioms PatternCharacters.RegularTree.Branch.Weak.normal_generation
#print axioms PatternCharacters.RegularTree.Branch.Weak.agree_image
#print axioms PatternCharacters.RegularTree.Branch.Weak.view_image
#print axioms PatternCharacters.RegularTree.Branch.Weak.catches
#print axioms PatternCharacters.RegularTree.Branch.Weak.catches_move
#print axioms PatternCharacters.RegularTree.Branch.Weak.catches_normal
#print axioms PatternCharacters.RegularTree.Branch.Weak.by_list
#print axioms PatternCharacters.RegularTree.Branch.Weak.gamma_image
#print axioms PatternCharacters.RegularTree.Branch.Weak.rigid_iff
#print axioms PatternCharacters.RegularTree.Branch.Weak.factor_patch
#print axioms PatternCharacters.RegularTree.Branch.Weak.gamma_caught
#print axioms PatternCharacters.RegularTree.Branch.Weak.Layout.recover_origin
#print axioms PatternCharacters.RegularTree.Branch.Weak.rigid_turn
#print axioms PatternCharacters.RegularTree.Branch.Weak.rigid_map
#print axioms PatternCharacters.RegularTree.Branch.Weak.transport_lower
#print axioms PatternCharacters.RegularTree.Branch.Weak.proper_growth
#print axioms PatternCharacters.RegularTree.Branch.Weak.greedy
#print axioms PatternCharacters.RegularTree.Branch.Weak.small_list
#print axioms PatternCharacters.RegularTree.Branch.Weak.whole_view
#print axioms PatternCharacters.RegularTree.Branch.Weak.generators
#print axioms PatternCharacters.RegularTree.Branch.Weak.project_lower
#print axioms PatternCharacters.RegularTree.Branch.Weak.Layout.write_filled
#print axioms PatternCharacters.RegularTree.Branch.Weak.Layout.transmit
