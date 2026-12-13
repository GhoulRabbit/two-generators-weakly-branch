import WeakConstruction
import WeakDensity

/- Stairs -/
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {F z i j h r d : ℕ}

def stairs (F z : ℕ) : ℕ → ℕ
| 0 => z
| i+1 => stairs F z i + stairs F z i / F

theorem stairs_min (F z i : ℕ) : z ≤ stairs F z i := by
  induction i with
  | zero => exact le_rfl
  | succ i h => rw [stairs];exact h.trans (Nat.le_add_right _ _)

theorem stairs_mono (hf : 0 < F) (hz : F ≤ z) : StrictMono (stairs F z) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [stairs]
  exact Nat.lt_add_of_pos_right (Nat.div_pos (hz.trans (stairs_min F z i)) hf)

theorem stairs_ge (hf : 0 < F) (hz : F ≤ z) (i : ℕ) : z + i ≤ stairs F z i := by
  induction i with
  | zero => exact le_rfl
  | succ i h =>
    exact Nat.succ_le_of_lt (h.trans_lt (stairs_mono hf hz (Nat.lt_succ_self i)))

theorem stairs_far (hf : 0 < F) (hz : F ≤ z) (i j : ℕ) :
    stairs F z i + j*(stairs F z i / F) ≤ stairs F z (i+j) := by
  induction j with
  | zero => simp
  | succ j h =>
    have e : stairs F z i / F ≤ stairs F z (i+j) / F := Nat.div_le_div_right ((stairs_mono hf hz).monotone
      (Nat.le_add_right i j))
    rw [← add_assoc i j 1,stairs,Nat.succ_mul,← add_assoc]
    exact Nat.add_le_add h e

theorem stairs_double (F z i : ℕ) : stairs F z (i+1) ≤ 2*stairs F z i := by
  rw [stairs]
  have := Nat.div_le_self (stairs F z i) F
  omega

theorem stairs_close (F z i : ℕ) :
    F*(stairs F z (i+2)-stairs F z i) ≤ 3*stairs F z i := by
  have e := stairs_double F z i
  have a := Nat.mul_div_le (stairs F z i) F
  have b := Nat.mul_div_le (stairs F z (i+1)) F
  rw [show stairs F z (i+2)-stairs F z i =
      stairs F z i / F + stairs F z (i+1) / F by
    rw [stairs,stairs]
    simp only [add_assoc,Nat.add_sub_cancel_left],mul_add]
  omega

def width (r : ℕ) := 4*(r*(r+1))
def slots (d r : ℕ) := (r*d.factorial+1)*(2*width r)

theorem width_pos (hr : 0 < r) : 0 < width r := by unfold width;positivity

theorem slots_two (d : ℕ) (hr : 0 < r) : 2 ≤ slots d r := by
  unfold slots
  have a := width_pos hr
  have b := Nat.mul_le_mul_right (2*width r) (show 1 ≤ r*d.factorial+1 by omega)
  omega

theorem near_bound (r z i : ℕ) :
    (r*stairs (width r) z (i+2)-r*stairs (width r) z i)*(r+1) ≤ stairs (width r) z i := by
  have p := stairs_close (width r) z i
  rw [show width r * _ = 4*(r*(stairs (width r) z (i+2)-stairs (width r) z i)*(r+1))
    from (show width r * (stairs (width r) z (i+2)-stairs (width r) z i) = _ by
      unfold width;ring)] at p
  rw [← Nat.mul_sub]
  omega

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Spacing -/
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {F z i j h r d : ℕ}

theorem apart_time (e : i < j) (p : i%h = j%h) : i+h ≤ j := by
  have x := Nat.mod_add_div i h
  have y := Nat.mod_add_div j h
  have u : i/h < j/h := by
    by_contra! a
    have q := Nat.mul_le_mul_left h a
    omega
  have q := Nat.mul_le_mul_left h u
  rw [Nat.mul_succ] at q
  omega

def color (d : ℕ) (hr : 0 < r) (i : ℕ) : Fin (slots d r) :=
  ⟨i%slots d r,Nat.mod_lt _ (lt_of_lt_of_le (by decide) (slots_two d hr))⟩

theorem sep (hr : 0 < r) (e : i < j) (p : color d hr i = color d hr j) :
    i+2 ≤ j :=
  (Nat.add_le_add_left (slots_two d hr) i).trans (apart_time e (congrArg Fin.val p))

theorem half_floor {n : ℕ} (f : 0 < F) (b : F ≤ n) :
    n ≤ 2*F*(n/F) := by
  have a := Nat.mod_add_div n F
  have t := Nat.mod_lt n f
  have y := Nat.mul_le_mul_left F (Nat.div_pos b f)
  change F*1 ≤ _ at y
  rw [mul_one] at y
  rw [mul_assoc]
  omega

theorem stale (hr : 0 < r) (hz : width r ≤ z)
    (e : i < j) (p : color d hr i = color d hr j) :
    r*stairs (width r) z i ≤ stairs (width r) z j/d.factorial := by
  have y : i+slots d r ≤ j := apart_time e (congrArg Fin.val p)
  have a := stairs_far (width_pos hr) hz i (slots d r)
  have b := ((stairs_mono (width_pos hr) hz).monotone y)
  have t := half_floor (width_pos hr) (hz.trans (stairs_min (width r) z i))
  rw [Nat.le_div_iff_mul_le (Nat.factorial_pos d)]
  calc
    _ = r*d.factorial*stairs (width r) z i := by ring
    _ ≤ (r*d.factorial+1)*(2*width r*(stairs (width r) z i/width r)) :=
      Nat.mul_le_mul (Nat.le_succ _) t
    _ ≤ _ := by
      rw [← mul_assoc,← slots]
      exact (Nat.le_add_left _ _).trans (a.trans b)

def periodStep (d h q : ℕ) := (d * limit h).factorial * d.factorial^(q/d.factorial)

theorem multiple (hr : 0 < r) (hz : width r ≤ z)
    (e : i < j) (p : color d hr i = color d hr j) :
    d.factorial^(r*stairs (width r) z i) ∣ periodStep d (slots d r) (stairs (width r) z j) :=
  dvd_mul_of_dvd_right (pow_dvd_pow _ (stale hr hz e p)) _

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Shelf -/
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {d r z q n M P h : ℕ}

theorem big_power (hd : 2 ≤ d) (q : ℕ) : q ≤ d^q :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hd _)

theorem per_bound (hd : 2 ≤ d) (h q : ℕ) :
    periodStep d h q ≤ (d * limit h).factorial*d^q := by
  apply Nat.mul_le_mul_left
  apply le_trans (Nat.pow_le_pow_left (big_power hd d.factorial) _)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (Nat.mul_div_le q d.factorial)

variable {X : Type}

def lists (X : Type) (r z i : ℕ) :=
  numGen X (r*stairs (width r) z i) (r*stairs (width r) z (i+2)) ^ (r+1)

theorem list_bound (hd : 2 ≤ Nat.card X) (r z i : ℕ) :
    lists X r z i ≤ (letters X)^(r+1) * Nat.card X^(stairs (width r) z i) := by
  rw [lists,numGen,mul_pow,← pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (near_bound r z i))

def need (d h r L : ℕ) :=
  2 * (limit h + (d * limit h).factorial * ((r+1)*L^2))

theorem fits {L : ℕ} (hd : 2 ≤ d) (b : need d h r L ≤ q)
    (l : M ≤ L*d^q) (a : Fin h) :
    Room r (d^q) M (periodStep d h q) (delta a) (d^(6*q)) := by
  have s := (Nat.sub_le _ (tick (low a))).trans (phase_lt (high a)).le
  have p : 1 ≤ d^q := one_le_pow₀ (by omega)
  have t : 1 ≤ (d^q)^4 := one_le_pow₀ p
  have u : r*d^q+1 ≤ (r+1)*d^q := by rw [add_mul,one_mul];omega
  unfold Room
  calc
    _ ≤ 2*(limit h*(d^q)^4 + (d*limit h).factorial*d^q * (((r+1)*d^q)*(L*d^q)^2)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add
        (s.trans (by simpa using Nat.mul_le_mul_left (limit h) t))
        (Nat.mul_le_mul (per_bound hd _ _) (Nat.mul_le_mul u (Nat.pow_le_pow_left l 2))))
    _ = need d h r L * (d^q)^4 := by unfold need;ring
    _ ≤ (d^q)^2 * (d^q)^4 := Nat.mul_le_mul_right _
      ((b.trans (big_power hd q)).trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _))
    _ = _ := by rw [← pow_add,← pow_mul,mul_comm q]

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Series -/
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} {d q z K M r i L : ℕ}

theorem fuel (hd : 2 ≤ d) (a : 2*K*L*(r+1) ≤ z)
    (p : z+i ≤ q) (l : M ≤ L*d^q) :
    K*(M*(r+1))*2^(i+1) ≤ d^(6*q) := by
  calc
    _ ≤ K*(L*d^q*(r+1))*2^(i+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ l))
    _ = (2*K*L*(r+1))*2^i * d^q := by rw [pow_succ];ring
    _ ≤ d^z*d^i*d^q := Nat.mul_le_mul_right _
        (Nat.mul_le_mul (a.trans (big_power hd _)) (Nat.pow_le_pow_left hd _))
    _ ≤ _ := by
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)

theorem binary_sum (n : ℕ) :
    (∑ i ∈ Finset.range n, (1:ℝ) / 2^(i+1)) < 1 := by
  have e : (∑ i ∈ Finset.range n, (1:ℝ) / 2^(i+1)) + 1/2^n = 1 := by
    induction n with
    | zero => simp
    | succ n h =>
      rw [Finset.sum_range_succ,pow_succ]
      rw [div_mul_eq_div_div]
      linarith
  linarith [show (0:ℝ) < 1/2^n by positivity]

theorem budget (hd : 2 ≤ Nat.card X) (hr : 0 < r) (hz : width r ≤ z)
    (x : 2*K*(letters X)^(r+1)*(r+1) ≤ z) (j : ℕ) :
    (K : ℝ) * (∑ i ∈ Finset.range j,
      (lists X r z i : ℝ)*(r+1 : ℕ) / (Nat.card X^(6*stairs (width r) z i) : ℕ)) < 1 := by
  apply lt_of_le_of_lt _ (binary_sum j)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have e := fuel hd x (stairs_ge (width_pos hr) hz i) (list_bound hd r z i)
  have d : 0 < Nat.card X := by omega
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast e

def enough (X : Type) (h r : ℕ) := width r + limit h +
  need (Nat.card X) h r ((letters X)^(r+1)) +
  2*(Nat.card X*limit h)*(letters X)^(r+1)*(r+1)

def run (hd : 2 ≤ Nat.card X) (hr : 0 < r) (b : enough X (slots (Nat.card X) r) r ≤ z) :
    Schedule (Nat.card X) (slots (Nat.card X) r) r := by
  let d := Nat.card X
  let h := slots (Nat.card X) r
  let q := stairs (width r) z
  unfold enough at b
  have hz : width r ≤ z := by omega
  have inc : StrictMono (fun i => r*q i) :=
    fun _ _ e => Nat.mul_lt_mul_of_pos_left (stairs_mono (width_pos hr) hz e) hr
  refine ⟨fun i => r*q i,fun i => r*q (i+2),color d hr,fun i => d^(6*q i),
    fun i => d^q i,lists X r z,fun i => periodStep d h (q i),inc,fun i => inc (by omega),
    fun _ _ e p => inc.monotone (sep hr e p),?_,?_,?_,?_,?_,?_⟩
  · intro i
    have a : limit h ≤ z := by unfold h;omega
    have t : z ≤ q i := stairs_min _ _ _
    exact (a.trans t).trans ((big_power hd _).trans (Nat.pow_le_pow_right (by omega)
      (show q i ≤ 6*q i by omega)))
  · intro i
    exact Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Nat.factorial_pos _) _)
  · intro i
    exact dvd_mul_right _ _
  · exact fun _ _ e p => multiple hr hz e p
  · intro i
    apply fits hd _ (list_bound hd r z i)
    exact le_trans (show need _ _ _ _ ≤ z by unfold h;omega) (stairs_min _ _ _)
  · exact budget hd hr hz (by omega)

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Build -/
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} [Finite X] {l c r z m : ℕ} {a : Aut X} {G : Sg X}

def depth (r z i : ℕ) := r*stairs (width r) z i

theorem build_pair (hd : 2 ≤ Nat.card X) (hl : 0 < l) (e : Step (Nat.card X) l c)
    (f : Fast a l) (w : l*c*7+1 ≤ r) (cl : hull G ≤ G) (p : Local G a)
    (b : enough X (slots (Nat.card X) r) r ≤ z) {α : ℝ} (ha : 0 ≤ α) (hb : α ≤ 1) :
    ∃ y : Fin 2 → Aut X, span y ≤ G ∧ ∀ i,
      Band G (span y) α r (stairs (width r) z i) (depth r z (i+2)) := by
  let B := run hd (show 0 < r by omega) b
  apply pair hd hl e f w cl p B _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _ ha hb
  intro i
  change Nat.card X^(r*stairs (width r) z i) ≤ (Nat.card X^stairs (width r) z i)^r
  rw [← pow_mul,mul_comm]

theorem deeper (hr : 0 < r) (hz : width r ≤ z) : StrictMono (depth r z) :=
  fun _ _ e => Nat.mul_lt_mul_of_pos_left (stairs_mono (width_pos hr) hz e) hr

theorem bookends (hr : 0 < r) (hz : width r ≤ z) (h : depth r z 1 ≤ m) :
    ∃ i, depth r z (i+1) ≤ m ∧ m < depth r z (i+2) := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨0,le_rfl,deeper hr hz (by decide : 1 < 2)⟩
  | succ m _ ih =>
    obtain ⟨i,l,u⟩ := ih
    by_cases g : m+1 < depth r z (i+2)
    · exact ⟨i,by omega,g⟩
    · exact ⟨i+1,le_of_not_gt g,lt_of_le_of_lt u (deeper hr hz (Nat.lt_succ_self _))⟩

def stretch (r l c : ℕ) := (r+1) * (width r * (l*c+1))

structure Split (r l c q M j m t : ℕ) : Prop where
  decomp : M = r*q+(m+t)
  span : l*c*j ≤ m
  free : j ≤ t
  prior : j ≤ q
  cost : M ≤ stretch r l c * (j+1)

theorem split_level (l c : ℕ) (hr : 0 < r) (_hz : width r ≤ z)
    {M i : ℕ} (u : depth r z (i+1) ≤ M) (v : M < depth r z (i+2)) :
    ∃ j m t, Split r l c (stairs (width r) z i) M j m t := by
  let q := stairs (width r) z i
  let A := width r * (l*c+1)
  let j := q/A
  have f := width_pos hr
  have g : 0 < A := by unfold A;positivity
  have cap : A*j ≤ q := Nat.mul_div_le q A
  have prior : j ≤ q := Nat.div_le_self q A
  have a : q ≤ A*(j+1) := by
    rw [mul_add,mul_one]
    have := Nat.mod_add_div q A
    have := Nat.mod_lt q g
    unfold j
    omega
  have step : (l*c+1)*j ≤ q/width r := by
    rw [Nat.le_div_iff_mul_le f,mul_comm,← mul_assoc]
    exact cap
  change r*stairs (width r) z (i+1) ≤ M at u
  rw [stairs,mul_add] at u
  change r*q + r*(q/width r) ≤ M at u
  have x : q/width r ≤ r*(q/width r) := by simpa using Nat.mul_le_mul_right (q/width r) hr
  rw [add_mul,one_mul] at step
  have low : r*q + l*c*j + j ≤ M := by omega
  have close := near_bound r z i
  change (depth r z (i+2) - r*q)*(r+1) ≤ q at close
  have t : depth r z (i+2) - r*q ≤ q :=
    le_trans (by simpa using Nat.mul_le_mul_left (depth r z (i+2) - r*q) (show 1 ≤ r+1 by omega)) close
  change ∃ j m t, Split r l c q M j m t
  refine ⟨j,l*c*j,M-(r*q+l*c*j),?_⟩
  refine ⟨?_,le_rfl,?_,prior,?_⟩
  · rw [← add_assoc,Nat.add_sub_of_le ((Nat.le_add_right _ _).trans low)]
  · exact Nat.le_sub_of_add_le (by rw [add_comm];exact low)
  unfold stretch
  rw [mul_assoc]
  exact le_trans (show M ≤ (r+1)*q by rw [add_mul,one_mul];omega) (Nat.mul_le_mul_left _ a)

end Weak
end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.Weak.stairs_min
#print axioms PatternCharacters.RegularTree.Branch.Weak.stairs_mono
#print axioms PatternCharacters.RegularTree.Branch.Weak.stairs_ge
#print axioms PatternCharacters.RegularTree.Branch.Weak.stairs_far
#print axioms PatternCharacters.RegularTree.Branch.Weak.stairs_double
#print axioms PatternCharacters.RegularTree.Branch.Weak.stairs_close
#print axioms PatternCharacters.RegularTree.Branch.Weak.width_pos
#print axioms PatternCharacters.RegularTree.Branch.Weak.slots_two
#print axioms PatternCharacters.RegularTree.Branch.Weak.near_bound
#print axioms PatternCharacters.RegularTree.Branch.Weak.apart_time
#print axioms PatternCharacters.RegularTree.Branch.Weak.sep
#print axioms PatternCharacters.RegularTree.Branch.Weak.half_floor
#print axioms PatternCharacters.RegularTree.Branch.Weak.stale
#print axioms PatternCharacters.RegularTree.Branch.Weak.multiple
#print axioms PatternCharacters.RegularTree.Branch.Weak.big_power
#print axioms PatternCharacters.RegularTree.Branch.Weak.per_bound
#print axioms PatternCharacters.RegularTree.Branch.Weak.list_bound
#print axioms PatternCharacters.RegularTree.Branch.Weak.fits
#print axioms PatternCharacters.RegularTree.Branch.Weak.fuel
#print axioms PatternCharacters.RegularTree.Branch.Weak.binary_sum
#print axioms PatternCharacters.RegularTree.Branch.Weak.budget
#print axioms PatternCharacters.RegularTree.Branch.Weak.build_pair
#print axioms PatternCharacters.RegularTree.Branch.Weak.deeper
#print axioms PatternCharacters.RegularTree.Branch.Weak.bookends
#print axioms PatternCharacters.RegularTree.Branch.Weak.split_level
