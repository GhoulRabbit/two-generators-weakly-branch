import BqRate
import WeakConstruction

/- Pressure -/
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} {P Q R : Sg X} {a : Aut X} {m t : ℕ}

def thicken (Q : Sg X) (m : ℕ) := (Q.map (window X m)).comap (window X m)

theorem thick_mem {x : Aut X} : x ∈ thicken Q m ↔ ∃ y ∈ Q, Agreement m y x := by
  exact ⟨fun ⟨y,hy,e⟩ => ⟨y,hy,QuotientGroup.eq.mp e⟩,
    fun ⟨y,hy,e⟩ => ⟨y,hy,agree_image e⟩⟩

theorem thick_sub (Q : Sg X) (m : ℕ) : Q ≤ thicken Q m :=
  fun _ e => thick_mem.mpr ⟨_,e,same _ _⟩

theorem thick_low (Q : Sg X) (m : ℕ) : level X m ≤ thicken Q m := by
  intro x e
  exact thick_mem.mpr ⟨_,Q.one_mem,by simpa [Agreement] using e⟩

theorem thick_mono (u : P ≤ Q) (m : ℕ) : thicken P m ≤ thicken Q m :=
  Subgroup.comap_mono (Subgroup.map_mono u)

variable [Finite X]

theorem thick_fin (P Q : Sg X) (m : ℕ) : (thicken Q m).relindex P ≠ 0 :=
  finite_of_over (inf_le_right.trans (thick_low Q m))

theorem thick_above (Q P : Sg X) (m : ℕ) :
    (thicken Q m).relindex (thicken P m) = (thicken Q m).relindex P := by
  haveI : Finite (View (thicken Q m) P) := Nat.finite_of_card_ne_zero (thick_fin _ _ _)
  refine le_antisymm ?_ (Subgroup.relindex_le_of_le_right (thick_sub P m) (thick_fin _ _ _))
  let W := View (thicken Q m) (thicken P m)
  choose f uf ef using fun x : W => thick_mem.mp (sample_in x)
  apply code_bound (fun x => Branch.view _ (H:=P) ⟨_,uf x⟩)
  intro x y e
  obtain ⟨b,hb,t⟩ := thick_mem.mp (view_eq.mp e)
  exact thick_mem.mpr ⟨b,hb,t.trans ((ef x).inv.mul (ef y))⟩

def lossCap (X : Type) (m t z : ℕ) := (level X t).index ^ z * (level X m).index

theorem pressure {s : Finset (Row X m)} (hs : Spans a s) (t : ℕ) (qp : Q ≤ P)
    (u : ∀ x ∈ P, drift a x ∈ Q) :
    (thicken Q (m+t)).relindex P ≤ lossCap X m t s.card := by
  let A := level X m ⊓ P
  let D := thicken Q (m+t)
  have k (x : Aut X) (hx : x ∈ A) : drift a x ∈ D :=
    thick_sub _ _ (u _ hx.2)
  have b : D.relindex A ≤ (level X t).index ^ s.card := by
    let E := D ⊓ level X m
    have h : ∀ x ∈ A, drift a x ∈ E ⊓ A := by
      intro x hx
      have l := (level X m).mul_mem ((level X m).inv_mem hx.1) (tilt_st hx.1 a)
      exact ⟨⟨k x hx,l⟩,l,qp (u _ hx.2)⟩
    have e : (E ⊓ A).relindex A = D.relindex A := by
      rw [Subgroup.inf_relindex_right]
      have w : E ⊓ A = D ⊓ A := by
        rw [show E = D ⊓ level X m from rfl,inf_assoc,inf_of_le_right (show A ≤ level X m from inf_le_left)]
      rw [← Subgroup.inf_relindex_right D A,← w,Subgroup.inf_relindex_right]
    rw [← e]
    apply loss inf_le_left _ inf_le_right hs h
    intro x hx
    exact ⟨⟨thick_low _ _ hx.2,hx.1.1⟩,hx.1⟩
  exact (index_cut (thick_fin _ _ _) (cut_fin m P)).trans
    (Nat.mul_le_mul b (index_bound _ _))

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Force -/
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} {P Q R : Sg X} {a : Aut X} {m t : ℕ}

theorem lower_stable (Q : Sg X) (r : ℕ) : Stable Q (lower Q r) := by
  induction r with
  | zero => exact stable_self Q
  | succ r ih =>
    intro x hx y hy
    let f := (MulAut.conj x).toMonoidHom
    have e : (lower Q r).map f ≤ lower Q r := by
      rintro _ ⟨y',u,rfl⟩
      exact ih hx u
    have p : Q.map f ≤ Q := by
      rintro _ ⟨y',u,rfl⟩
      exact stable_self _ hx u
    have k : (lower Q (r+1)).map f ≤ lower Q (r+1) := by
      rw [lower,Subgroup.map_commutator]
      exact Subgroup.commutator_mono e p
    exact k ⟨_,hy,rfl⟩

theorem next_lower (Q : Sg X) (r : ℕ) : lower Q (r+1) ≤ lower Q r := by
  rw [lower,Subgroup.commutator_le]
  intro x hx y hy
  rw [commutatorElement_def,mul_assoc,mul_assoc,← mul_assoc y]
  exact (lower Q r).mul_mem hx (lower_stable Q r hy ((lower Q r).inv_mem hx))

theorem drift_next (Q : Sg X) (r : ℕ) (ha : a ∈ Q) {x} (hx : x ∈ lower Q r) :
    drift a x ∈ lower Q (r+1) := by
  have q := Subgroup.commutator_mem_commutator ((lower Q r).inv_mem hx) ha
  rw [lower]
  simpa only [commutatorElement_def,inv_inv,drift,mul_assoc] using q

variable [Finite X]

theorem lower_cost {s : Finset (Row X m)} (hs : Spans a s) (ha : a ∈ Q) (t r : ℕ) :
    (thicken (lower Q r) (m+t)).relindex Q ≤ lossCap X m t s.card ^ r := by
  induction r with
  | zero =>
    rw [pow_zero]
    exact le_of_eq (Subgroup.relindex_eq_one.mpr (thick_sub Q _))
  | succ r ih =>
    let L := m+t
    let E := thicken (lower Q (r+1)) L
    let W := thicken (lower Q r) L
    have b : E.relindex W ≤ lossCap X m t s.card := by
      dsimp only [E,W]
      rw [thick_above]
      exact pressure hs t (next_lower Q r) (fun _ u => drift_next _ _ ha u)
    have j := index_cut (M := W) (thick_fin Q (lower Q (r+1)) L) (thick_fin Q (lower Q r) L)
    rw [pow_succ']
    have k := Subgroup.relindex_le_of_le_right (show W ⊓ Q ≤ W from inf_le_left)
      (show E.relindex W ≠ 0 from thick_fin _ _ _)
    exact j.trans (Nat.mul_le_mul (k.trans b) ih)

omit [Finite X] in
theorem in_budget {m : ℕ} (Q P : Sg X) (qp : Q ≤ P) (u : P ⊓ level X m ≤ Q) :
    (thicken Q m).relindex P = Q.relindex P := by
  have e : thicken Q m ⊓ P = Q ⊓ P := by
    apply le_antisymm
    · rintro x ⟨hx,hp⟩
      obtain ⟨y,hy,f⟩ := thick_mem.mp hx
      refine ⟨?_,hp⟩
      have eq := Q.mul_mem hy (u (show y⁻¹ * x ∈ P ⊓ level X m from ⟨P.mul_mem (P.inv_mem (qp hy)) hp,f⟩))
      simpa using eq
    · exact inf_le_inf_right _ (thick_sub _ _)
  rw [← Subgroup.inf_relindex_right (thicken Q m) P,e,Subgroup.inf_relindex_right]

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Sides -/
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} {n m t : ℕ} {G N H : Sg X} {a : Aut X}

def cone (G : Sg X) {n : ℕ} (v : Row X n) :=
  project ⊤ (level X n ⊓ G) v inf_le_left

def joint (G N : Sg X) {n : ℕ} (v : Row X n) :=
  project (allowed G v.val) (level X n ⊓ N) v inf_le_left

theorem inside_cone (G : Sg X) (v : Row X n) :
    allowed G v.val ≤ cone G v := by
  intro x e
  exact ⟨Subgroup.mem_top _,place v.val x,⟨level_le v.property.ge (place_st _ _),e⟩,
    place_sec _ _⟩

theorem full_joint (G N : Sg X) (sub : N ≤ G) (v : Row X n) :
    allowed N v.val ≤ joint G N v := by
  intro x e
  exact ⟨sub (show place v.val x ∈ N from e),
    place v.val x,⟨level_le v.property.ge (place_st _ _),e⟩,place_sec _ _⟩

theorem allowed_le (sub : N ≤ G) (v : List X) : allowed N v ≤ allowed G v :=
  Subgroup.comap_mono sub

theorem allowed_card (G N : Sg X) (v : List X) :
    (allowed N v).relindex (allowed G v) = N.relindex (rigid G v) := by
  have eq : (allowed G v).map (putAt v) = rigid G v := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact rigid_iff.mpr ⟨hx,_,rfl⟩
    · rintro x hx
      obtain ⟨u,y,rfl⟩ := rigid_iff.mp hx
      exact ⟨_,u,rfl⟩
  rw [← eq,allowed,Subgroup.relindex_comap]

theorem local_comm (R : Kernel G N) (v : Row X n) {b y : Aut X}
    (hy : y ∈ level X n ⊓ N) (hb : b ∈ allowed G v.val) :
    drift b (readSection y v.val) ∈ allowed N v.val := by
  have h := (level X n).inv_mem hy.1
  have e := R.comm (N.inv_mem hy.2) (show place v.val b ∈ G from hb)
  rw [commutatorElement_def,place_conj,h _ v.property.le,section_inv hy.1,
    ← place_inv,← place_mul] at e
  change place v.val (drift b (readSection y v.val)) ∈ N
  simpa only [drift,inv_inv,mul_assoc] using e

theorem self_kernel (G : Sg X) : Kernel G G :=
  ⟨le_rfl,stable_self G,0,inf_le_left⟩

theorem deep_side (p : G ⊓ level X (n+m) ≤ N) (v : Row X n) :
    allowed G v.val ⊓ level X m ≤ allowed N v.val :=
  fun _ e => p ⟨e.1,place_level v.property e.2⟩

variable [Finite X]

theorem cone_bound (v : Row X n) (e : a ∈ allowed G v.val)
    {s : Finset (Row X m)} (hs : Spans a s) (t : ℕ) :
    (thicken (allowed G v.val) (m+t)).relindex (cone G v) ≤ lossCap X m t s.card := by
  apply pressure hs t (inside_cone G v)
  rintro _ ⟨_,y,hy,rfl⟩
  exact local_comm (self_kernel G) v hy e

theorem joint_bound (R : Kernel G N) (v : Row X n) (e : a ∈ allowed G v.val)
    {s : Finset (Row X m)} (hs : Spans a s) (p : G ⊓ level X (n+(m+t)) ≤ N) :
    (allowed N v.val).relindex (joint G N v) ≤ lossCap X m t s.card := by
  have a' : joint G N v ⊓ level X (m+t) ≤ allowed N v.val :=
    fun _ k => deep_side p v ⟨k.1.1,k.2⟩
  rw [← in_budget _ _ (full_joint G N R.sub v) a']
  apply pressure hs t (full_joint G N R.sub v)
  rintro _ ⟨_,y,hy,rfl⟩
  exact local_comm R v hy e

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Pieces -/
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} {n m t : ℕ} {G N : Sg X} {a : Aut X}

def Transitive (G : Sg X) : Prop :=
  ∀ {n}, ∀ v w : Row X n, ∃ g ∈ G, act g v.val = w.val

def sizeAt (N G : Sg X) (v : List X) := N.relindex (rigid G v)

variable [Finite X]

theorem size_le (T : Transitive G) (R : Kernel G N) (v w : Row X n) :
    sizeAt N G v.val ≤ sizeAt N G w.val := by
  obtain ⟨g,hg,h⟩ := T v w
  haveI := R.views (show rigid G w.val ≤ G from inf_le_left)
  have ok (x : View N (rigid G v.val)) : g*sample x*g⁻¹ ∈ rigid G w.val :=
    h ▸ rigid_turn hg (sample_in x)
  apply code_bound (fun x => Branch.view N (H := rigid G w.val) ⟨_,ok x⟩)
  intro x y e
  have d := R.stable (G.inv_mem hg) (view_eq.mp e)
  change g⁻¹ * ((g * sample x * g⁻¹)⁻¹ * (g * sample y * g⁻¹)) * g⁻¹⁻¹ ∈ N at d
  simpa [mul_assoc] using d

theorem size_uniform (T : Transitive G) (R : Kernel G N) (v w : Row X n) :
    sizeAt N G v.val = sizeAt N G w.val :=
  Nat.le_antisymm (size_le T R _ _) (size_le T R _ _)

theorem size_pos (R : Kernel G N) (v : List X) : sizeAt N G v ≠ 0 :=
  R.fin (show rigid G v ≤ G from inf_le_left)

theorem cone_size (R : Kernel G N) (v : Row X n) (e : a ∈ allowed G v.val)
    {s : Finset (Row X m)} (hs : Spans a s) (p : G ⊓ level X (n+(m+t)) ≤ N) :
    (thicken (allowed N v.val) (m+t)).relindex (cone G v) ≤
      sizeAt N G v.val * lossCap X m t s.card := by
  let D := thicken (allowed N v.val) (m+t)
  let U := thicken (allowed G v.val) (m+t)
  have k : D.relindex U = sizeAt N G v.val := by
    unfold D U
    rw [thick_above,in_budget _ _ (allowed_le R.sub _) (deep_side p v),allowed_card]
    rfl
  have d := index_cut (H:=cone G v) (N:=D) (M:=U) (thick_fin _ _ _) (thick_fin _ _ _)
  have j := Subgroup.relindex_le_of_le_right
    (show U ⊓ cone G v ≤ U from inf_le_left) (show D.relindex U ≠ 0 from thick_fin _ _ _)
  exact d.trans (Nat.mul_le_mul (j.trans k.le) (cone_bound v e hs t))

theorem common_fin (R : Kernel G N) (v : Row X n) :
    (joint G N v).relindex (allowed G v.val) ≠ 0 := by
  intro e
  have f := Subgroup.relindex_eq_zero_of_le_left (full_joint G N R.sub v) e
  rw [allowed_card] at f
  exact size_pos R v.val f

omit [Finite X] in
theorem map_less {K L P : Sg X} (e : K ≤ P) (u : P ⊓ level X m ≤ L)
    (fin : L.relindex P ≠ 0) :
    L.relindex (thicken K m ⊓ P) ≤ L.relindex K := by
  haveI : Finite (View L K) := Nat.finite_of_card_ne_zero (finite_sub e fin)
  choose f uf ef using fun x : View L (thicken K m ⊓ P) => thick_mem.mp (sample_in x).1
  apply code_bound (fun x => Branch.view L (H:=K) ⟨_,uf x⟩)
  intro x y eq
  have d (x : View L (thicken K m ⊓ P)) : (f x)⁻¹*sample x ∈ L :=
    u ⟨P.mul_mem (P.inv_mem (e (uf x))) (sample_in x).2,ef x⟩
  have h : (f x)⁻¹ * f y ∈ L := view_eq.mp eq
  have k := L.mul_mem (L.mul_mem (L.inv_mem (d x)) h) (d y)
  simpa [mul_assoc] using k

theorem joint_size (R : Kernel G N) (v : Row X n) (e : a ∈ allowed G v.val)
    {s : Finset (Row X m)} (hs : Spans a s) (p : G ⊓ level X (n+(m+t)) ≤ N) (r : ℕ) :
    sizeAt N G v.val ≤
      (joint G N v).relindex (lower (allowed G v.val) r) * lossCap X m t s.card ^ (r+1) := by
  let D := allowed N v.val
  let U := allowed G v.val
  let W := joint G N v
  have lo : U ⊓ level X (m+t) ≤ W := (deep_side p v).trans (full_joint _ _ R.sub v)
  have h := index_cut (common_fin R v) (thick_fin U (lower U r) (m+t))
  have q := h.trans (Nat.mul_le_mul
    (map_less (lower_sub U r) lo (common_fin R v)) (lower_cost hs e t r))
  have k : W ≤ U := project_le v inf_le_left
  unfold sizeAt
  rw [← allowed_card,← Subgroup.relindex_mul_relindex D W U (full_joint _ _ R.sub v) k,
    mul_comm (D.relindex W),pow_succ,← mul_assoc]
  exact Nat.mul_le_mul q (joint_bound R v e hs p)

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Upper -/
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} [Finite X] {n m t : ℕ} {G H N : Sg X}

theorem assembled_near {x : Aut X} (u : x ∈ level X n) (F : Sg X)
    (p : ∀ v : Row X n, readSection x v.val ∈ thicken (allowed F v.val) m) :
    x ∈ thicken F (n+m) := by
  choose b hb e using fun v => thick_mem.mp (p v)
  refine thick_mem.mpr ⟨layer b,layer_in b hb,?_⟩
  apply level_add.mpr
  have k := (level X n).inv_mem (layer_le b)
  refine ⟨(level X n).mul_mem k u,?_⟩
  intro v
  rw [read_mul,u _ v.property.le,section_inv (layer_le b),layer_at]
  exact e v

omit [Finite X] in
theorem true_mem {x : Aut X} {d : ℕ} (u : G ⊓ level X d ≤ N)
    (sub : N ≤ G) (hx : x ∈ G) (e : x ∈ thicken N d) : x ∈ N := by
  obtain ⟨y,hy,a⟩ := thick_mem.mp e
  have f := u (show y⁻¹ * x ∈ G ⊓ level X d from
    ⟨G.mul_mem (G.inv_mem (sub hy)) hx,a⟩)
  simpa using N.mul_mem hy f

theorem upper_table {s : Set (Row X n)} (p : Supports s H) (h : H ≤ G)
    (R : Kernel G N) (d : G ⊓ level X (n+m) ≤ N) :
    N.relindex (level X n ⊓ H) ≤
      Nat.card ((v : s) → View (thicken (allowed N v.val.val) m) (cone G v.val)) := by
  let L := level X n ⊓ H
  let Q := fun v : s => thicken (allowed N v.val.val) m
  haveI (v : s) : Finite (View (Q v) (cone G v.val)) :=
    Nat.finite_of_card_ne_zero (thick_fin _ _ _)
  have k (x : View N L) (v : Row X n) : readSection (sample x) v.val ∈ cone G v :=
    ⟨Subgroup.mem_top _,_,⟨(sample_in x).1,h (sample_in x).2⟩,rfl⟩
  let code := fun (x : View N L) (v : s) => Branch.view (Q v)
    (H:=cone G v.val) ⟨_,k x v.val⟩
  apply code_bound code
  intro x y eq
  have e := L.mul_mem (L.inv_mem (sample_in x)) (sample_in y)
  apply true_mem d R.sub (h e.2)
  apply assembled_near e.1
  intro v
  rw [read_mul,(sample_in y).1 _ v.property.le,section_inv (sample_in x).1 v]
  by_cases hv : v ∈ s
  · exact view_eq.mp (congrFun eq ⟨v,hv⟩)
  · rw [p.sec (sample_in x).2 v hv,p.sec (sample_in y).2 v hv,inv_one,one_mul]
    exact Subgroup.one_mem _

def Local (G : Sg X) (a : Aut X) := ∀ v, place v a ∈ G

theorem upper {S : Set (Row X n)} (p : Supports S H) (h : H ≤ G)
    (T : Transitive G) (R : Kernel G N) (d : G ⊓ level X (n+(m+t)) ≤ N)
    {a : Aut X} (e : Local G a) {s : Finset (Row X m)} (hs : Spans a s) (w : Row X n) :
    N.relindex H ≤ (sizeAt N G w.val * lossCap X m t s.card) ^ Nat.card S *
      (level X n).index := by
  letI := Fintype.ofFinite S
  have q := upper_table p h R d
  haveI (v : S) : Finite (View (thicken (allowed N v.val.val) (m+t)) (cone G v.val)) :=
    Nat.finite_of_card_ne_zero (thick_fin _ _ _)
  rw [Nat.card_pi] at q
  have u (v : S) (_ : v ∈ Finset.univ) :
      Nat.card (View (thicken (allowed N v.val.val) (m+t)) (cone G v.val)) ≤
        sizeAt N G w.val * lossCap X m t s.card := by
    rw [view_card,← size_uniform T R v.val w]
    exact cone_size R v.val (e _) hs d
  have y := Finset.prod_le_prod (fun (_ : S) _ => Nat.zero_le _) u
  rw [Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card] at y
  exact (index_cut (R.fin h) (cut_fin n H)).trans
    (Nat.mul_le_mul (q.trans y) (index_bound _ _))

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Lower -/
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} {G H N : Sg X} {n m t r : ℕ}

def Obtains (S : Set (Row X n)) (G H : Sg X) (r d : ℕ) : Prop :=
  ∀ v ∈ S, lower (factorAt G v.val d) r ≤ H.map (window X d)

theorem Obtains.site {S : Set (Row X n)} (p : Obtains S G H r m) (v : Row X n)
    (u : v ∈ S) (x : Aut X) (hx : x ∈ lower (allowed G v.val) r) :
    place v.val x ∈ thicken H m := by
  have a := p v u
  rw [← whole_view,← lower_map] at a
  exact a ⟨x,hx,rfl⟩

theorem Obtains.univ (G : Sg X) (r m n : ℕ) :
    Obtains (Set.univ : Set (Row X n)) G G r m :=
  fun v _ => (lower_sub ..).trans (Subgroup.map_mono (show rigid G v.val ≤ G from inf_le_left))

variable [Finite X]

theorem lower_table {S : Set (Row X n)} (p : Obtains S G H r (n+m)) (h : H ≤ G)
    (R : Kernel G N) (d : G ⊓ level X (n+m) ≤ N) :
    Nat.card ((v : S) → View (joint G N v.val) (lower (allowed G v.val.val) r)) ≤
      N.relindex H := by
  let I := (v : S) → View (joint G N v.val) (lower (allowed G v.val.val) r)
  let a := fun (x : I) (v : S) => sample (x v)
  let b := fun x : I => patch (subset_apart S) (a x)
  have bg (x : I) : b x ∈ G :=
    patch_finite _ _ (fun v => lower_sub (allowed G v.val.val) r (sample_in (x v)))
  have j (x : I) : b x ∈ thicken H (n+m) :=
    patch_finite _ _ (fun v => p.site _ v.property _ (sample_in (x v)))
  choose f hf q using fun x : I => thick_mem.mp (j x)
  let k (x : I) := Branch.view N (H:=H) ⟨f x,hf x⟩
  haveI := R.views h
  apply Nat.card_le_card_of_injective k
  intro x y eq
  have u : (b x)⁻¹ * b y ∈ N := by
    apply true_mem d R.sub (G.mul_mem (G.inv_mem (bg x)) (bg y))
    exact thick_mem.mpr ⟨_,view_eq.mp eq,(q x).inv.mul (q y)⟩
  have e : patch (subset_apart S) ((a x)⁻¹ * a y) ∈ N := by
    rw [map_mul,map_inv]
    exact u
  have l : patch (subset_apart S) ((a x)⁻¹ * a y) ∈ level X n :=
    (patched _ _).fixes (fun v _ => v.val.property.ge)
  funext v
  apply sample_eq
  exact ⟨lower_sub _ _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ (sample_in _)) (sample_in _)),
    _,⟨l,e⟩,patch_at (subset_apart S) _ v⟩

theorem lower_bound {S : Set (Row X n)} (p : Obtains S G H r (n+(m+t))) (h : H ≤ G)
    (T : Transitive G) (R : Kernel G N) (d : G ⊓ level X (n+(m+t)) ≤ N)
    {a : Aut X} (e : Local G a) {s : Finset (Row X m)} (hs : Spans a s) (w : Row X n) :
    sizeAt N G w.val ^ Nat.card S ≤ N.relindex H *
      (lossCap X m t s.card ^ (r+1)) ^ Nat.card S := by
  letI := Fintype.ofFinite S
  have q := lower_table p h R d
  let W (v : S) := (joint G N v.val).relindex (lower (allowed G v.val.val) r)
  haveI (v : S) : Finite (View (joint G N v.val) (lower (allowed G v.val.val) r)) :=
    Nat.finite_of_card_ne_zero (finite_sub (lower_sub _ _) (common_fin R _))
  have b : (∏ v : S, W v) ≤ N.relindex H := by
    rw [Nat.card_pi] at q
    exact q
  have u (v : S) (_ : v ∈ Finset.univ) :
      sizeAt N G w.val ≤ W v * lossCap X m t s.card ^ (r+1) := by
    rw [← size_uniform T R v.val w]
    exact joint_size R v.val (e _) hs d r
  have y := Finset.prod_le_prod (fun (_ : S) _ => Nat.zero_le _) u
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_const,
    Finset.card_univ,← Nat.card_eq_fintype_card] at y
  exact y.trans (Nat.mul_le_mul_right _ b)

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Bounds -/
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} [Finite X] {n m t r : ℕ} {G H J N : Sg X}

theorem loss_pos (X : Type) [Finite X] (m t z : ℕ) : lossCap X m t z ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (Subgroup.index_ne_zero_of_finite)) Subgroup.index_ne_zero_of_finite

theorem small_log {S : Set (Row X n)} (p : Supports S H) (h : H ≤ G)
    (T : Transitive G) (R : Kernel G N) (d : G ⊓ level X (n+(m+t)) ≤ N)
    {a : Aut X} (e : Local G a) {s : Finset (Row X m)} (hs : Spans a s) (w : Row X n) :
    mass N H ≤ (Nat.card S : ℝ) *
      bits (sizeAt N G w.val * lossCap X m t s.card) + bits (level X n).index := by
  have k := bits_mono (R.fin h) (upper p h T R d e hs w)
  rw [bits_times (pow_ne_zero _ (mul_ne_zero (size_pos R w.val) (loss_pos _ _ _ _)))
    Subgroup.index_ne_zero_of_finite,bits_pow] at k
  exact k

theorem large_log {S : Set (Row X n)} (p : Obtains S G H r (n+(m+t))) (h : H ≤ G)
    (T : Transitive G) (R : Kernel G N) (d : G ⊓ level X (n+(m+t)) ≤ N)
    {a : Aut X} (e : Local G a) {s : Finset (Row X m)} (hs : Spans a s) (w : Row X n) :
    (Nat.card S : ℝ) * bits (sizeAt N G w.val * lossCap X m t s.card) ≤
    mass N H + (Nat.card S : ℝ) * ((r+2) * bits (lossCap X m t s.card)) := by
  have k := bits_mono (pow_ne_zero _ (size_pos R w.val)) (lower_bound p h T R d e hs w)
  rw [bits_pow,bits_times (R.fin h) (pow_ne_zero _ (pow_ne_zero _ (loss_pos _ _ _ _))),
      bits_pow,bits_pow,Nat.cast_succ] at k
  rw [bits_times (size_pos R w.val) (loss_pos _ _ _ _),mass]
  linarith only [k]

theorem full_card (n : ℕ) : (Nat.card (↥(Set.univ : Set (Row X n))) : ℝ) =
    (Nat.card X : ℝ)^n := by
  rw [Nat.card_congr (Equiv.Set.univ _),row_card,Nat.cast_pow]

theorem size_restricted (S : Set (Row X n)) : (Nat.card S : ℝ) ≤ (Nat.card X : ℝ)^n := by
  have q := Nat.card_le_card_of_injective (fun x : S => x.val) Subtype.val_injective
  rw [row_card] at q
  exact_mod_cast q

theorem control {S A : Set (Row X n)} (u : Supports A H)
    (p : Obtains S G J r (n+(m+t))) (h : H ≤ G) (j : J ≤ G)
    (T : Transitive G) (R : Kernel G N) (d : G ⊓ level X (n+(m+t)) ≤ N)
    {a : Aut X} (e : Local G a) {s : Finset (Row X m)} (hs : Spans a s)
    (w : Row X n) {α δ : ℝ} (hα : 0 ≤ α) (h1 : α ≤ 1) (hδ : 0 ≤ δ) (h2 : δ ≤ 1)
    (lo : (α-δ)*(Nat.card X : ℝ)^n ≤ Nat.card S)
    (hi : (Nat.card A : ℝ) ≤ (α+δ)*(Nat.card X : ℝ)^n) :
    let error := δ*mass N G + bits (level X n).index +
      2*(Nat.card X : ℝ)^n*((r+2) * bits (lossCap X m t s.card))
    α*mass N G - error ≤ mass N J ∧ mass N H ≤ α*mass N G + error := by
  have f := small_log (Supports.trivial (n:=n)) le_rfl T R d e hs w
  have k := large_log (Obtains.univ G r _ n) le_rfl T R d e hs w
  rw [full_card] at f k
  have z := bits_nonneg (mul_ne_zero (size_pos R w.val) (loss_pos X m t s.card))
  have c := bits_nonneg (show (level X n).index ≠ 0 from Subgroup.index_ne_zero_of_finite)
  have l := bits_nonneg (loss_pos X m t s.card)
  exact squeeze_counts ⟨f,k,small_log u h T R d e hs w,large_log p j T R d e hs w⟩
    hα h1 hδ h2 z c (by positivity) (by positivity) lo hi (size_restricted S)

end Weak
end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.Weak.thick_mem
#print axioms PatternCharacters.RegularTree.Branch.Weak.thick_sub
#print axioms PatternCharacters.RegularTree.Branch.Weak.thick_low
#print axioms PatternCharacters.RegularTree.Branch.Weak.thick_mono
#print axioms PatternCharacters.RegularTree.Branch.Weak.thick_fin
#print axioms PatternCharacters.RegularTree.Branch.Weak.thick_above
#print axioms PatternCharacters.RegularTree.Branch.Weak.pressure
#print axioms PatternCharacters.RegularTree.Branch.Weak.lower_stable
#print axioms PatternCharacters.RegularTree.Branch.Weak.next_lower
#print axioms PatternCharacters.RegularTree.Branch.Weak.drift_next
#print axioms PatternCharacters.RegularTree.Branch.Weak.lower_cost
#print axioms PatternCharacters.RegularTree.Branch.Weak.in_budget
#print axioms PatternCharacters.RegularTree.Branch.Weak.inside_cone
#print axioms PatternCharacters.RegularTree.Branch.Weak.full_joint
#print axioms PatternCharacters.RegularTree.Branch.Weak.allowed_le
#print axioms PatternCharacters.RegularTree.Branch.Weak.allowed_card
#print axioms PatternCharacters.RegularTree.Branch.Weak.local_comm
#print axioms PatternCharacters.RegularTree.Branch.Weak.self_kernel
#print axioms PatternCharacters.RegularTree.Branch.Weak.deep_side
#print axioms PatternCharacters.RegularTree.Branch.Weak.cone_bound
#print axioms PatternCharacters.RegularTree.Branch.Weak.joint_bound
#print axioms PatternCharacters.RegularTree.Branch.Weak.size_le
#print axioms PatternCharacters.RegularTree.Branch.Weak.size_uniform
#print axioms PatternCharacters.RegularTree.Branch.Weak.size_pos
#print axioms PatternCharacters.RegularTree.Branch.Weak.cone_size
#print axioms PatternCharacters.RegularTree.Branch.Weak.common_fin
#print axioms PatternCharacters.RegularTree.Branch.Weak.map_less
#print axioms PatternCharacters.RegularTree.Branch.Weak.joint_size
#print axioms PatternCharacters.RegularTree.Branch.Weak.assembled_near
#print axioms PatternCharacters.RegularTree.Branch.Weak.true_mem
#print axioms PatternCharacters.RegularTree.Branch.Weak.upper_table
#print axioms PatternCharacters.RegularTree.Branch.Weak.upper
#print axioms PatternCharacters.RegularTree.Branch.Weak.Obtains.site
#print axioms PatternCharacters.RegularTree.Branch.Weak.Obtains.univ
#print axioms PatternCharacters.RegularTree.Branch.Weak.lower_table
#print axioms PatternCharacters.RegularTree.Branch.Weak.lower_bound
#print axioms PatternCharacters.RegularTree.Branch.Weak.loss_pos
#print axioms PatternCharacters.RegularTree.Branch.Weak.small_log
#print axioms PatternCharacters.RegularTree.Branch.Weak.large_log
#print axioms PatternCharacters.RegularTree.Branch.Weak.full_card
#print axioms PatternCharacters.RegularTree.Branch.Weak.size_restricted
#print axioms PatternCharacters.RegularTree.Branch.Weak.control
