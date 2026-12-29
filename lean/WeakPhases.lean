import BqLong
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Row -/
noncomputable section
open scoped Classical
namespace PatternCharacters

private theorem perm_act_inv {Y : Type*} (a : Equiv.Perm Y) (x : Y) :
    a (a⁻¹ x) = x := a.apply_symm_apply x

private theorem perm_inv_act {Y : Type*} (a : Equiv.Perm Y) (x : Y) :
    a⁻¹ (a x) = x := a.symm_apply_apply x

namespace RegularTree
namespace Branch
namespace Weak


variable {r D M : ℕ}

abbrev Label (r D : ℕ) := Fin r → Fin D

/-- The high block records both the position in the list and one digit of
the label of the cycle. -/
def block (c : Label r D) (s : Fin r) := 1 + ((c s).val + D * s.val)

def tail (c : Label r D) (s : Fin r) (j : Fin M) :=
  M * (j.val + M * block c s)

def jump (c : Label r D) (s : Fin r) (j : Fin M) := tail c s j - j.val

theorem divmod_unique {a b c d L : ℕ} (u : a < L) (v : b < L)
    (h : a + L*c = b + L*d) : a=b ∧ c=d := by
  have e := congrArg (· % L) h
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt u,Nat.mod_eq_of_lt v] at e
  subst b
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)⟩

theorem block_unique {c b : Label r D} {s t : Fin r}
    (h : block c s = block b t) : s=t ∧ c s = b t := by
  obtain ⟨w,v⟩ := divmod_unique (c s).isLt (b t).isLt (Nat.add_left_cancel h)
  exact ⟨Fin.ext v,Fin.ext w⟩

theorem block_bounds (c : Label r D) (s : Fin r) :
    1 ≤ block c s ∧ block c s ≤ D*r := by
  have h := Nat.mul_le_mul_left D s.isLt
  rw [Nat.mul_succ] at h
  have l := (c s).isLt
  unfold block
  omega

theorem tail_low (c : Label r D) (s : Fin r) (j : Fin M) :
    M ≤ tail c s j := by
  have h : 0 < j.val + M * block c s :=
    Nat.add_pos_right _ (Nat.mul_pos (Nat.zero_lt_of_lt j.isLt) (block_bounds c s).1)
  exact Nat.le_mul_of_pos_right _ h

theorem tail_unique {c b : Label r D} {s t : Fin r} {j k : Fin M}
    (e : tail c s j = tail b t k) : j=k ∧ s=t ∧ c s = b t := by
  obtain ⟨a,u⟩ := divmod_unique j.isLt k.isLt
    (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt j.isLt) e)
  exact ⟨Fin.ext a,block_unique u⟩

theorem read_digit {c b : Label r D} {s t : Fin r} {j l k : Fin M}
    (h : l.val + jump c s j = tail b t k) :
    l=j ∧ j=k ∧ s=t ∧ c s = b t := by
  have e : l.val + tail c s j = j.val + tail b t k := by
    unfold jump at h
    have := tail_low c s j
    omega
  obtain ⟨u,w⟩ := divmod_unique l.isLt j.isLt e
  exact ⟨Fin.ext u,tail_unique (congrArg (M * ·) w)⟩

theorem read_label {c b : Label r D} {j l : Fin M} (pos : 0 < r)
    (h : ∀ s, ∃ t k, l.val + jump c s j = tail b t (k : Fin M)) : l=j ∧ c=b := by
  obtain ⟨_,_,e⟩ := h ⟨0,pos⟩
  refine ⟨(read_digit e).1,?_⟩
  funext s
  obtain ⟨t,k,q⟩ := h s
  obtain ⟨_,_,rfl,f⟩ := read_digit q
  exact f

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Shift -/
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} {r D M : ℕ}

structure Slot (r M : ℕ) where
  row : Fin M
  role : Option (Fin r)

def start (j : Fin M) : Slot r M := ⟨j,none⟩
def item (j : Fin M) (s : Fin r) : Slot r M := ⟨j,some s⟩

def offset (c : Label r D) (a : Slot r M) : ℕ :=
  match a.role with
  | none => a.row.val
  | some s => tail c s a.row

theorem offset_inj (c : Label r D) : Function.Injective (offset (M := M) c) := by
  rintro ⟨i,_|s⟩ ⟨j,_|t⟩ e <;> simp only [offset] at e
  · rw [Fin.ext e]
  · have := tail_low c t j
    omega
  · have := tail_low c s i
    omega
  · obtain ⟨u,v,_⟩ := tail_unique e
    rw [u,v]

def whereAt (c : Label r D) (P Δ : ℕ) (a : Slot r M) :=
  (if a.role = none then 0 else Δ) + P * offset c a

def shift (c : Label r D) (P Δ : ℕ) (s : Fin r) (j : Fin M) :=
  Δ + P * jump c s j

theorem where_shift (c : Label r D) (P Δ : ℕ) (s : Fin r) (j : Fin M) :
    whereAt c P Δ (start j) + shift c P Δ s j = whereAt c P Δ (item j s) := by
  simp only [whereAt,offset,start,item,shift,jump,ite_true,Option.some_ne_none,ite_false]
  have h := tail_low c s j
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left P (show j.val ≤ tail c s j by omega)
  omega

theorem offset_bound (c : Label r D) (a : Slot r M) :
    offset c a < (r * D + 1) * M^2 := by
  have z : 0 < M := Nat.zero_lt_of_lt a.row.isLt
  have l : a.row.val < M := a.row.isLt
  unfold offset
  split
  · exact lt_of_lt_of_le l (le_trans (Nat.le_mul_of_pos_left M z)
      (by rw [sq]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  · rename_i s _
    have u : a.row.val + M * block c s < M * (1 + D*r) := by
      rw [Nat.mul_add,Nat.mul_one]
      exact Nat.add_lt_add_of_lt_of_le l (Nat.mul_le_mul_left M (block_bounds c s).2)
    exact lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left u z) (by ring)

theorem orbit_inj {g : Aut X} {v : List X} {i j : ℕ} (a : i < period g v)
    (b : j < period g v) (e : act (g^i) v = act (g^j) v) : i=j := by
  rcases lt_trichotomy i j with k|k|k
  · have := Nat.le_of_dvd (by omega : 0 < j-i) ((same_orbit_power g v k.le).mp e)
    omega
  · exact k
  · have := Nat.le_of_dvd (by omega : 0 < i-j) ((same_orbit_power g v k.le).mp e.symm)
    omega

def Room (r D M P Δ T : ℕ) := 2 * (Δ + P * ((r*D + 1) * M^2)) ≤ T

theorem where_bound {T P Δ : ℕ} (p : 0 < P) (room : Room r D M P Δ T)
    (c : Label r D) (a : Slot r M) : 2 * whereAt c P Δ a < T := by
  have := Nat.mul_lt_mul_of_pos_left (offset_bound c a) p
  unfold Room at room
  unfold whereAt
  split <;> omega

theorem hit {g : Aut X} {v : List X} {P Δ : ℕ} (p : 0 < P)
    (room : Room r D M P Δ (period g v)) {c b : Label r D} {s t : Fin r}
    {j l k : Fin M}
    (e : act (g^shift c P Δ s j) (act (g^whereAt b P Δ (start l)) v) =
      act (g^whereAt b P Δ (item k t)) v) :
    l=j ∧ j=k ∧ s=t ∧ c s = b t := by
  rw [← act_mul,← pow_add] at e
  have u := where_shift c P Δ s j
  have := where_bound p room b (start l)
  have := where_bound p room c (item j s)
  have := where_bound p room b (item k t)
  have h := orbit_inj (by omega) (by omega) e
  simp [whereAt,shift,offset,start,item] at h
  apply read_digit
  apply Nat.eq_of_mul_eq_mul_left p
  rw [Nat.mul_add]
  omega

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Phase -/
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} {h : ℕ} {g : Aut X}

def low (c : Fin h) : Fin (2*h) := ⟨2*c.val,by omega⟩
def high (c : Fin h) : Fin (2*h) := ⟨2*c.val+1,by omega⟩
def delta (c : Fin h) := tick (high c) - tick (low c)
def limit (h : ℕ) := 2^(2*h+2)

theorem low_lt (c : Fin h) : low c < high c := by
  change 2*c.val < 2*c.val + 1
  omega

theorem low_ne_high (c b : Fin h) : low c ≠ high b := by
  intro e
  have : 2*c.val = 2*b.val+1 := congrArg Fin.val e
  omega

theorem low_inj : Function.Injective (@low h) := by
  intro c b e
  have : 2*c.val = 2*b.val := congrArg Fin.val e
  exact Fin.ext (by omega)

theorem high_inj : Function.Injective (@high h) := by
  intro c b e
  have : 2*c.val + 1 = 2*b.val + 1 := congrArg Fin.val e
  exact Fin.ext (by omega)

theorem low_add_delta (c : Fin h) : tick (low c) + delta c = tick (high c) :=
  Nat.add_sub_of_le (tick_mono (low_lt c)).le

theorem phase_lt (j : Fin (2*h)) : tick j < limit h := by
  have := tick_size j
  rw [limit,pow_succ,pow_succ]
  omega

theorem cross_lt (c : Fin h) (j : Fin (2*h)) : delta c + tick j < limit h := by
  have := tick_size j
  have := tick_size (high c)
  rw [limit,pow_succ,pow_succ,delta]
  omega

theorem apart_move (a : Aut X) (u v : List X) :
    apart (act a u) (act a v) ↔ apart u v := by
  simp only [apart,prefix_iff]

theorem apart_part {u v w z : List X} (e : ¬ apart w z) (p : u <+: w)
    (q : v <+: z) : ¬ apart u v := by
  obtain ⟨s,rfl⟩ := p
  obtain ⟨t,rfl⟩ := q
  exact fun d => e (d.extend s t)

theorem shorter {u v : List X} (e : ¬ apart u v) (h : u.length = v.length) :
    u = v := by
  by_contra ne
  exact e ⟨fun a => ne (a.eq_of_length h),fun a => ne (a.eq_of_length h.symm).symm⟩

theorem apart_rev {u v : List X} (e : ¬ apart u v) : ¬ apart v u :=
  fun k => e k.symm

theorem walk (g : Aut X) (a b : ℕ) (v : List X) :
    act (g^(a+b)) v = act (g^a) (act (g^b) v) := by rw [pow_add,act_mul]

theorem walk_fixed {u : List X} {P : ℕ} (hp : period g u ∣ P) (j t : ℕ) :
    act (g^(P*j)) (act (g^t) u) = act (g^t) u := by
  rw [← walk,add_comm,walk,(returns g u _).mpr (dvd_mul_of_dvd_left hp j)]

/-- Representatives of the cycles of the first prefixes to cross the
period threshold. Distinct representatives have disjoint orbit cylinders. -/
structure Markers (g : Aut X) (h : ℕ) where
  roots : Set (List X)
  long : ∀ u ∈ roots, limit h ≤ period g u
  sep : ∀ u ∈ roots, ∀ v ∈ roots, ∀ i j : ℕ,
    ¬ apart (act (g^i) u) (act (g^j) v) → u = v

variable (A : Markers g h)

def Painted (v : List X) (j : Fin (2*h)) :=
  ∃ u ∈ A.roots, act (g^tick j) u <+: v

theorem colors {v w : List X} {j k : Fin (2*h)}
    (a : Painted A v j) (b : Painted A w k) (e : ¬ apart v w) : j = k := by
  obtain ⟨u,hu,f⟩ := a
  obtain ⟨z,hz,d⟩ := b
  have h' := apart_part e f d
  obtain rfl := A.sep _ hu _ hz _ _ h'
  exact tick_inject (orbit_inj ((phase_lt j).trans_le (A.long u hu))
    ((phase_lt k).trans_le (A.long u hu)) (shorter h' (by rw [length_preserved,length_preserved])))

theorem crossing {v w : List X} {j k : Fin (2*h)} (c : Fin h)
    (a : Painted A v j) (b : Painted A w k)
    {P : ℕ} (hp : ∀ u ∈ A.roots, period g u ∣ P) (z : ℕ)
    (e : ¬ apart (act (g^(delta c + P*z)) v) w) : j = low c ∧ k = high c := by
  obtain ⟨u,hu,f⟩ := a
  obtain ⟨y,hy,d⟩ := b
  have l := preserves_prefix (g^(delta c + P*z)) f
  rw [walk, walk_fixed (hp u hu),← walk] at l
  have e' := apart_part e l d
  obtain rfl := A.sep _ hu _ hy _ _ e'
  have eq := orbit_inj ((cross_lt c j).trans_le (A.long u hu))
    ((phase_lt k).trans_le (A.long u hu))
    (shorter e' (by rw [length_preserved,length_preserved]))
  exact (tick_eq (low_lt c) eq.symm).symm

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Periods -/
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} {g : Aut X} {h : ℕ}

theorem along (g : Aut X) (v : List X) (t : ℕ) :
    period g (act (g^t) v) = period g v := by
  have e (k : ℕ) : period g (act (g^t) v) ∣ k ↔ period g v ∣ k := by
    rw [← returns,← returns,← walk,add_comm,walk,Equiv.apply_eq_iff_eq]
  exact Nat.dvd_antisymm ((e _).mpr dvd_rfl) ((e _).mp dvd_rfl)

theorem act_mod (g : Aut X) (v : List X) (n : ℕ) :
    act (g^(n % period g v)) v = act (g^n) v := by
  apply (same_orbit_power g v (Nat.mod_le _ _)).mpr
  have e := Nat.mod_add_div n (period g v)
  exact ⟨n / period g v,by omega⟩

theorem walk_right {v : List X} {P : ℕ} (hp : period g v ∣ P) (j : ℕ) :
    act (g^(P*j)) v = v := (returns g v _).mpr (dvd_mul_of_dvd_left hp j)

variable [Finite X]

theorem roll_back (g : Aut X) (v : List X) (j : ℕ) :
    ∃ k : ℕ, act (g^k) (act (g^j) v) = v := by
  refine ⟨period g v - j % period g v,?_⟩
  rw [← act_mod g v j,← walk,Nat.sub_add_cancel (Nat.mod_lt _ (period_pos g v)).le,home]

theorem child_bound (g : Aut X) (v : List X) (x : X) :
    ∃ k, 0 < k ∧ k ≤ Nat.card X ∧ period g (v ++ [x]) = period g v * k := by
  obtain ⟨k,hk⟩ := period_dvd g (List.prefix_append v [x])
  have p := period_pos g (v ++ [x])
  have a := period_pos g v
  refine ⟨k,by by_contra! z;rw [show k=0 by omega,mul_zero] at hk;omega,?_,hk⟩
  let f (i : Fin k) := label (g^(period g v*i.val)) v x
  have hf : Function.Injective f := by
    intro i j e
    have b (u : Fin k) : period g v*u.val < period g (v ++ [x]) := by
      rw [hk]
      exact Nat.mul_lt_mul_of_pos_left u.isLt a
    apply Fin.ext
    apply Nat.eq_of_mul_eq_mul_left a
    apply orbit_inj (b i) (b j)
    rw [edge,edge,walk_right (dvd_refl (period g v)),walk_right (dvd_refl (period g v))]
    rw [show label (g^(period g v*i.val)) v x =
      label (g^(period g v*j.val)) v x from e]
  simpa using Nat.card_le_card_of_injective f hf

theorem divides_full (g : Aut X) (v : List X) :
    period g v ∣ (Nat.card X).factorial^v.length := by
  induction v using List.reverseRecOn with
  | nil =>
    rw [List.length_nil,pow_zero,← returns,pow_one,act_nil]
  | append_singleton v x ih =>
    obtain ⟨k,hk,b,e⟩ := child_bound g v x
    rw [e,List.length_append,List.length_singleton,pow_succ]
    exact Nat.mul_dvd_mul ih (Nat.dvd_factorial hk b)

theorem freeze (g : Aut X) {m P : ℕ} (a : (Nat.card X).factorial^m ∣ P) :
    g^P ∈ level X m := by
  intro v hv
  exact (returns g v _).mpr ((divides_full g v).trans ((pow_dvd_pow _ hv).trans a))

def Stops (g : Aut X) (h : ℕ) (v : List X) : Prop :=
  limit h ≤ period g v ∧ ∀ w : List X, w <+: v → w.length < v.length → period g w < limit h

omit [Finite X] in
theorem limit_gt (h : ℕ) : 1 < limit h := by
  unfold limit
  exact one_lt_pow₀ (by decide) (by omega)

theorem short_stop {v : List X} (a : Stops g h v) :
    period g v ≤ Nat.card X * limit h := by
  induction v using List.reverseRecOn with
  | nil =>
    have u := (returns g [] 1).mp (by simp)
    have := Nat.le_of_dvd (by decide : 0 < (1:ℕ)) u
    exact False.elim (not_le_of_gt (limit_gt h) (a.1.trans this))
  | append_singleton v x _ =>
    obtain ⟨k,_,u,e⟩ := child_bound g v x
    rw [e,mul_comm]
    exact Nat.mul_le_mul u (a.2 _ (List.prefix_append _ _) (by simp)).le

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Markers -/
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} {g : Aut X} {h : ℕ} {v w : List X}

theorem stopped (e : limit h ≤ period g v) :
    ∃ w, w <+: v ∧ Stops g h w := by
  have E : ∃ n, ∃ w : List X, w.length = n ∧ w <+: v ∧ limit h ≤ period g w :=
    ⟨_,v,rfl,List.prefix_refl _,e⟩
  obtain ⟨w,u,a,b⟩ := Nat.find_spec E
  refine ⟨w,a,b,?_⟩
  intro y hy lt
  by_contra! k
  exact Nat.find_min E (lt.trans_eq u) ⟨_,rfl,hy.trans a,k⟩

theorem Stops.compare (a : Stops g h v) (b : Stops g h w) (p : v <+: w) :
    v = w := by
  apply p.eq_of_length_le
  by_contra! lt
  exact not_lt_of_ge a.1 (b.2 v p lt)

theorem Stops.identify (a : Stops g h v) (b : Stops g h w) (p : ¬ apart v w) :
    v = w := by
  by_contra ne
  exact p ⟨fun e => ne (a.compare b e),fun e => ne (b.compare a e).symm⟩

theorem Stops.transport (a : Stops g h v) (j : ℕ) : Stops g h (act (g^j) v) := by
  refine ⟨by rw [along];exact a.1,?_⟩
  intro u p e
  have t := preserves_prefix (g^j)⁻¹ p
  rw [act_inv,perm_inv_act] at t
  rw [length_preserved] at e
  have k := a.2 _ t (by rw [← act_inv,length_preserved]; exact e)
  rw [← along g _ j,perm_act_inv] at k
  exact k

def lap (g : Aut X) (u : List X) : Set (List X) :=
  {w | ∃ j : ℕ, act (g^j) u = w}

theorem in_lap (g : Aut X) (u : List X) : (lap g u).Nonempty :=
  ⟨u,0,by simp⟩

def leader (g : Aut X) (u : List X) := (in_lap g u).choose

theorem leads (g : Aut X) (u : List X) : ∃ j : ℕ, act (g^j) u = leader g u :=
  (in_lap g u).choose_spec

variable [Finite X]

theorem lap_eq (g : Aut X) (u : List X) (j : ℕ) :
    lap g (act (g^j) u) = lap g u := by
  ext v
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t+j,walk ..⟩
  · rintro ⟨t,rfl⟩
    obtain ⟨s,e⟩ := roll_back g u j
    exact ⟨t+s,by rw [walk,e]⟩

theorem lead_eq (g : Aut X) (u : List X) (j : ℕ) :
    leader g (act (g^j) u) = leader g u := by
  let pick : {S : Set (List X) // S.Nonempty} → List X := fun S => S.property.choose
  exact congrArg pick (Subtype.ext (lap_eq g u j) :
    (⟨_,in_lap g (act (g^j) u)⟩ : {S : Set (List X) // S.Nonempty}) = ⟨_,in_lap g u⟩)

def marks (g : Aut X) (h : ℕ) : Markers g h where
  roots := {v | Stops g h v ∧ leader g v = v}
  long := fun _ h' => h'.1.1
  sep := by
    rintro u ⟨a,b⟩ v ⟨c,d⟩ i j p
    have e := (a.transport i).identify (c.transport j) p
    have t := congrArg (leader g) e
    rwa [lead_eq,lead_eq,b,d] at t

theorem mark_bound {v : List X} (p : v ∈ (marks g h).roots) :
    period g v ≤ Nat.card X * limit h :=
  short_stop p.1

theorem find_phase (e : limit h ≤ period g v) (j : Fin (2*h)) :
    ∃ i : ℕ, Painted (marks g h) (act (g^i) v) j := by
  obtain ⟨w,l,a⟩ := stopped e
  obtain ⟨n,p⟩ := leads g w
  refine ⟨tick j + n,act (g^n) w,⟨a.transport n,(lead_eq g w n).trans p.symm⟩,?_⟩
  rw [walk]
  exact preserves_prefix _ (preserves_prefix _ l)

theorem keep_phase {j : Fin (2*h)} (e : Painted (marks g h) v j) :
    ∃ t, 0 < t ∧ t ≤ Nat.card X * limit h ∧ t ∣ period g v ∧
      ∀ k : ℕ, Painted (marks g h) (act (g^(t*k)) v) j := by
  obtain ⟨y,u,p⟩ := e
  have dvd := period_dvd g p
  rw [along] at dvd
  refine ⟨period g y,period_pos _ _,mark_bound u,dvd,fun k => ⟨y,u,?_⟩⟩
  have q := preserves_prefix (g^(period g y*k)) p
  rwa [walk_fixed (dvd_refl (period g y))] at q

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Blocks -/
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} {g : Aut X} {v w u : List X}

def CutOff (g : Aut X) (v : List X) (U : Set (List X)) : Finset ℕ :=
  (Finset.range (period g v)).filter (fun j => ∃ w ∈ U, w <+: act (g^j) v)

theorem move_prefix {i j : ℕ} (p : i ≤ j)
    (e : u <+: act (g^i) v) (f : w <+: act (g^j) v) (a : u.length = w.length) :
    act (g^(j-i)) u = w := by
  have d := preserves_prefix (g^(j-i)) e
  rw [← walk,Nat.sub_add_cancel p] at d
  have len : (act (g^(j-i)) u).length = w.length := (length_preserved _ _).trans a
  rcases List.prefix_or_prefix_of_prefix d f with t|t
  · exact t.eq_of_length len
  · exact (t.eq_of_length len.symm).symm

theorem span_sep {i j : ℕ} (p : i < j)
    (e : u <+: act (g^i) v) (f : u <+: act (g^j) v) : period g u ≤ j-i :=
  Nat.le_of_dvd (by omega) ((returns _ _ _).mp (move_prefix p.le e f rfl))

theorem block_dup {q i j : ℕ} (p : 0 < q) (e : i / q = j / q) : j-i < q := by
  have a := Nat.lt_mul_div_succ j p
  have b := Nat.mul_div_le i q
  rw [← e,Nat.mul_add,mul_one] at a
  omega

theorem one_block [Finite X] (v u : List X) (S : Finset ℕ)
    (e : ∀ j ∈ S, j < period g v ∧ u <+: act (g^j) v) :
    period g u * S.card ≤ period g v := by
  by_cases b : S.Nonempty
  · obtain ⟨j,f⟩ := b
    have p := period_dvd g (e j f).2
    rw [along] at p
    have k := period_pos g u
    have d : S.card ≤ (Finset.range (period g v / period g u)).card := by
      refine Finset.card_le_card_of_injOn (fun i => i / period g u) ?_ ?_
      · intro i hi
        apply Finset.mem_range.mpr
        rw [Nat.div_lt_iff_lt_mul k,mul_comm,Nat.mul_div_cancel' p]
        exact (e _ hi).1
      · intro a ha z hz eq
        rcases lt_trichotomy a z with l|l|l
        · exact False.elim (not_lt_of_ge (span_sep l (e _ ha).2 (e _ hz).2) (block_dup k eq))
        · exact l
        · exact False.elim (not_lt_of_ge (span_sep l (e _ hz).2 (e _ ha).2) (block_dup k eq.symm))
    rw [Finset.card_range,Nat.le_div_iff_mul_le k,mul_comm] at d
    exact d
  · rw [Finset.not_nonempty_iff_eq_empty.mp b,Finset.card_empty,mul_zero]
    exact Nat.zero_le _

theorem sparse [Finite X] {U : Set (List X)} {T : ℕ}
    (long : ∀ u ∈ U, T ≤ period g u)
    (flat : ∀ u ∈ U, ∀ w ∈ U, u.length = w.length)
    (sep : ∀ u ∈ U, ∀ w ∈ U, ∀ i : ℕ, act (g^i) u = w → u = w) (v : List X) :
    T * (CutOff g v U).card ≤ period g v := by
  by_cases b : (CutOff g v U).Nonempty
  · obtain ⟨i,hi⟩ := b
    obtain ⟨u,hu,e⟩ := (Finset.mem_filter.mp hi).2
    apply le_trans (Nat.mul_le_mul_right _ (long _ hu))
    apply one_block
    intro j hj
    obtain ⟨a,w,hw,f⟩ := Finset.mem_filter.mp hj
    have eq : u = w := by
      rcases le_total i j with l|l
      · exact sep _ hu _ hw _ (move_prefix l e f (flat _ hu _ hw))
      · exact (sep _ hw _ hu _ (move_prefix l f e (flat _ hw _ hu))).symm
    exact ⟨Finset.mem_range.mp a,eq.symm ▸ f⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp b,Finset.card_empty,mul_zero]
    exact Nat.zero_le _

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Avoid -/
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} {r M T h : ℕ} {g : Aut X} {v : List X}

def forbidden (g : Aut X) (v : List X) (U : Slot r M → Set (List X)) :=
  (Finset.univ : Finset (Fin M × Option (Fin r))).biUnion
    (fun x => CutOff g v (U ⟨x.1,x.2⟩))

def Thin (g : Aut X) (T : ℕ) (U : Set (List X)) : Prop :=
  (∀ u ∈ U, T ≤ period g u) ∧
  (∀ u ∈ U, ∀ w ∈ U, u.length = w.length) ∧
  ∀ u ∈ U, ∀ w ∈ U, ∀ i : ℕ, act (g^i) u = w → u = w

theorem forbidden_mem {j : ℕ} {u : List X} {x : Slot r M} {U : Slot r M → Set (List X)}
    (a : j < period g v) (e : u ∈ U x) (f : u <+: act (g^j) v) :
    j ∈ forbidden g v U :=
  Finset.mem_biUnion.mpr ⟨(x.row,x.role),Finset.mem_univ _,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr a,u,e,f⟩⟩

variable [Finite X]

theorem bound_forbidden (v : List X) {U : Slot r M → Set (List X)}
    (e : ∀ x, Thin g T (U x)) :
    T * (forbidden g v U).card ≤ M * (r+1) * period g v := by
  unfold forbidden
  refine le_trans (Nat.mul_le_mul_left T Finset.card_biUnion_le) ?_
  rw [Finset.mul_sum]
  have w : ∀ y : Fin M × Option (Fin r),
      T * (CutOff g v (U ⟨y.1,y.2⟩)).card ≤ period g v := fun y =>
    sparse (e _).1 (e _).2.1 (e _).2.2 _
  have a := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => w i)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_option,
    Fintype.card_fin,smul_eq_mul] using a

theorem capacity {n : ℕ} (S : ℕ → Finset ℕ) {K N : ℕ} {M T : ℕ → ℕ}
    (pos : ∀ i, 0 < T i) (nn : 0 < N)
    (bounds : ∀ i < n, T i * (S i).card ≤ M i * (r+1) * N)
    (budget : (K : ℝ) * (∑ i ∈ Finset.range n, (M i : ℝ) * (r+1 : ℕ) / T i) < 1) :
    K * ((Finset.range n).biUnion S).card < N := by
  have lim : ((Finset.range n).biUnion S).card ≤
      (∑ i ∈ Finset.range n, (M i : ℝ) * (r+1 : ℕ) / T i) * (N:ℝ) := by
    rw [Finset.sum_mul]
    apply le_trans (Nat.cast_le.mpr (Finset.card_biUnion_le (s:=Finset.range n) (t:=S)))
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro i hi
    have p : 0 < (T i : ℝ) := by exact_mod_cast pos i
    rw [div_mul_eq_mul_div,le_div_iff₀ p,mul_comm]
    exact_mod_cast bounds i (Finset.mem_range.mp hi)
  have n' : 0 < (N : ℝ) := by exact_mod_cast nn
  have u := mul_le_mul_of_nonneg_left lim (Nat.cast_nonneg (α:=ℝ) K)
  rw [← mul_assoc] at u
  have t := u.trans_lt (mul_lt_mul_of_pos_right budget n')
  rw [one_mul] at t
  exact_mod_cast t

theorem unblocked (c : Fin (2*h)) (long : limit h ≤ period g v) (S : Finset ℕ)
    (u : Nat.card X * limit h * S.card < period g v) :
    ∃ j : ℕ, j < period g v ∧ j ∉ S ∧ Painted (marks g h) (act (g^j) v) c := by
  obtain ⟨i,p⟩ := find_phase long c
  obtain ⟨t,ht,b,d,e⟩ := keep_phase p
  rw [along] at d
  let f (k : ℕ) := (t*k+i) % period g v
  have actf (k) : act (g^f k) v = act (g^(t*k)) (act (g^i) v) :=
    (act_mod _ _ _).trans (walk _ _ _ _)
  have T : ¬ ∀ j ∈ Finset.range (period g v/t), f j ∈ S := by
    intro z
    have q : ∀ j ∈ Finset.range (period g v/t), t*j < period g (act (g^i) v) := by
      intro j hj
      rw [along,← Nat.mul_div_cancel' d]
      exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hj) ht
    have a := Finset.card_le_card_of_injOn f z (by
      intro x hx y hy eq
      apply Nat.eq_of_mul_eq_mul_left ht
      apply orbit_inj (q x hx) (q y hy)
      rw [← actf,← actf,eq])
    rw [Finset.card_range] at a
    have l := Nat.mul_le_mul b a
    rw [Nat.mul_div_cancel' d] at l
    omega
  push Not at T
  obtain ⟨k,_,s⟩ := T
  exact ⟨f k,Nat.mod_lt _ (period_pos g v),s,by rw [actf];exact e k⟩

end Weak
end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.Weak.divmod_unique
#print axioms PatternCharacters.RegularTree.Branch.Weak.block_unique
#print axioms PatternCharacters.RegularTree.Branch.Weak.block_bounds
#print axioms PatternCharacters.RegularTree.Branch.Weak.tail_low
#print axioms PatternCharacters.RegularTree.Branch.Weak.tail_unique
#print axioms PatternCharacters.RegularTree.Branch.Weak.read_digit
#print axioms PatternCharacters.RegularTree.Branch.Weak.read_label
#print axioms PatternCharacters.RegularTree.Branch.Weak.offset_inj
#print axioms PatternCharacters.RegularTree.Branch.Weak.where_shift
#print axioms PatternCharacters.RegularTree.Branch.Weak.offset_bound
#print axioms PatternCharacters.RegularTree.Branch.Weak.orbit_inj
#print axioms PatternCharacters.RegularTree.Branch.Weak.where_bound
#print axioms PatternCharacters.RegularTree.Branch.Weak.hit
#print axioms PatternCharacters.RegularTree.Branch.Weak.low_lt
#print axioms PatternCharacters.RegularTree.Branch.Weak.low_ne_high
#print axioms PatternCharacters.RegularTree.Branch.Weak.low_inj
#print axioms PatternCharacters.RegularTree.Branch.Weak.high_inj
#print axioms PatternCharacters.RegularTree.Branch.Weak.low_add_delta
#print axioms PatternCharacters.RegularTree.Branch.Weak.phase_lt
#print axioms PatternCharacters.RegularTree.Branch.Weak.cross_lt
#print axioms PatternCharacters.RegularTree.Branch.Weak.apart_move
#print axioms PatternCharacters.RegularTree.Branch.Weak.apart_part
#print axioms PatternCharacters.RegularTree.Branch.Weak.shorter
#print axioms PatternCharacters.RegularTree.Branch.Weak.apart_rev
#print axioms PatternCharacters.RegularTree.Branch.Weak.walk
#print axioms PatternCharacters.RegularTree.Branch.Weak.walk_fixed
#print axioms PatternCharacters.RegularTree.Branch.Weak.colors
#print axioms PatternCharacters.RegularTree.Branch.Weak.crossing
#print axioms PatternCharacters.RegularTree.Branch.Weak.along
#print axioms PatternCharacters.RegularTree.Branch.Weak.act_mod
#print axioms PatternCharacters.RegularTree.Branch.Weak.walk_right
#print axioms PatternCharacters.RegularTree.Branch.Weak.roll_back
#print axioms PatternCharacters.RegularTree.Branch.Weak.child_bound
#print axioms PatternCharacters.RegularTree.Branch.Weak.divides_full
#print axioms PatternCharacters.RegularTree.Branch.Weak.freeze
#print axioms PatternCharacters.RegularTree.Branch.Weak.limit_gt
#print axioms PatternCharacters.RegularTree.Branch.Weak.short_stop
#print axioms PatternCharacters.RegularTree.Branch.Weak.stopped
#print axioms PatternCharacters.RegularTree.Branch.Weak.Stops.compare
#print axioms PatternCharacters.RegularTree.Branch.Weak.Stops.identify
#print axioms PatternCharacters.RegularTree.Branch.Weak.Stops.transport
#print axioms PatternCharacters.RegularTree.Branch.Weak.in_lap
#print axioms PatternCharacters.RegularTree.Branch.Weak.leads
#print axioms PatternCharacters.RegularTree.Branch.Weak.lap_eq
#print axioms PatternCharacters.RegularTree.Branch.Weak.lead_eq
#print axioms PatternCharacters.RegularTree.Branch.Weak.mark_bound
#print axioms PatternCharacters.RegularTree.Branch.Weak.find_phase
#print axioms PatternCharacters.RegularTree.Branch.Weak.keep_phase
#print axioms PatternCharacters.RegularTree.Branch.Weak.move_prefix
#print axioms PatternCharacters.RegularTree.Branch.Weak.span_sep
#print axioms PatternCharacters.RegularTree.Branch.Weak.block_dup
#print axioms PatternCharacters.RegularTree.Branch.Weak.one_block
#print axioms PatternCharacters.RegularTree.Branch.Weak.sparse
#print axioms PatternCharacters.RegularTree.Branch.Weak.forbidden_mem
#print axioms PatternCharacters.RegularTree.Branch.Weak.bound_forbidden
#print axioms PatternCharacters.RegularTree.Branch.Weak.capacity
#print axioms PatternCharacters.RegularTree.Branch.Weak.unblocked
