import BqLimits
import WeakDensity
import WeakSchedule

/- Entropy -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} [Finite X] {G N : Sg X} {j q m n M t k : ℕ}

theorem level_bound (hd : 2 ≤ Nat.card X) (m : ℕ) :
    bits (level X m).index ≤ (Nat.card X : ℝ)^m * bits (letters X) := by
  have e := bits_mono Subgroup.index_ne_zero_of_finite (cut_bound hd m)
  rwa [bits_pow,Nat.cast_pow] at e

theorem mass_bound (hd : 2 ≤ Nat.card X) (R : Kernel G N) (h : G ⊓ level X M ≤ N) :
    mass N G ≤ (Nat.card X : ℝ)^M * bits (letters X) :=
  (bits_mono (R.fin le_rfl) (index_below h)).trans (level_bound hd M)

theorem base_bound (hd : 2 ≤ Nat.card X) (p : n+j ≤ M) :
    bits (level X n).index * (Nat.card X : ℝ)^j ≤
      (Nat.card X : ℝ)^M * bits (letters X) := by
  refine (mul_le_mul_of_nonneg_right (level_bound hd n) (by positivity)).trans ?_
  rw [mul_right_comm,← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (base_unit hd) p)
    (bits_nonneg (letters_pos X).ne')

theorem auxiliary (hd : 2 ≤ Nat.card X) (p : k*Nat.card X^j ≤ Nat.card X^m) (w : j ≤ t) :
    bits (lossCap X m t k) * (Nat.card X : ℝ)^j ≤
      2*(Nat.card X : ℝ)^(m+t) * bits (letters X) := by
  have e : (k:ℝ)*(Nat.card X:ℝ)^j ≤ (Nat.card X:ℝ)^m := by exact_mod_cast p
  have a := mul_le_mul_of_nonneg_right e (show 0 ≤ (Nat.card X : ℝ)^t *
      bits (letters X) from mul_nonneg (by positivity) (bits_nonneg (letters_pos X).ne'))
  have b := base_bound hd (Nat.add_le_add_left w m)
  have y := mul_le_mul_of_nonneg_left (level_bound hd t) (Nat.cast_nonneg (α:=ℝ) k)
  have s := mul_le_mul_of_nonneg_right y (show 0 ≤ (Nat.card X : ℝ)^j by positivity)
  rw [lossCap,bits_times (pow_ne_zero _ Subgroup.index_ne_zero_of_finite)
      Subgroup.index_ne_zero_of_finite,bits_pow,pow_add]
  rw [pow_add] at b
  linarith only [a,b,s]

theorem compare_slack (hd : 2 ≤ Nat.card X) (u : j ≤ q)
    (R : Kernel G N) (h : G ⊓ level X M ≤ N) :
    slack (Nat.card X) q * mass N G * (Nat.card X : ℝ)^j ≤
      2*((Nat.card X : ℝ)^M * bits (letters X)) := by
  have g : 0 < (Nat.card X:ℝ)^q := pow_pos (by linarith [real_base hd]) _
  have p : slack (Nat.card X) q * (Nat.card X : ℝ)^j ≤ 2 := by
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (base_unit hd) u)
      (show 0 ≤ slack (Nat.card X) q by unfold slack;positivity))
    rw [slack,div_mul_cancel₀ _ g.ne']
  rw [mul_right_comm]
  exact mul_le_mul p (mass_bound hd R h) (mass_ge R le_rfl) (by norm_num)

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Charge -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} [Finite X] {l c r q M j m t k : ℕ} {G H N : Sg X}

def charge (X : Type) (r : ℕ) := (3+4*((r:ℝ)+2)) * bits (letters X)

theorem charge_nn (X : Type) [Finite X] (r : ℕ) : 0 ≤ charge X r :=
  mul_nonneg (by positivity) (bits_nonneg (letters_pos X).ne')

def expense (X : Type) (y : ℝ) (r q m t k : ℕ) :=
  slack (Nat.card X) q * y + bits (level X (r*q)).index +
  2*(Nat.card X : ℝ)^(r*q)*(((r:ℝ)+2) * bits (lossCap X m t k))

theorem cost_bound (hd : 2 ≤ Nat.card X) (R : Kernel G N) (h : G ⊓ level X M ≤ N)
    (s : Split r l c q M j m t) (p : k*Nat.card X^j ≤ Nat.card X^m) :
    expense X (mass N G) r q m t k * (Nat.card X : ℝ)^j ≤ charge X r * (Nat.card X : ℝ)^M := by
  have a := compare_slack hd s.prior R h
  have b := base_bound hd (n:=r*q) (M:=M) (j:=j) (by rw [s.decomp];have := s.free;omega)
  have e := mul_le_mul_of_nonneg_left (auxiliary hd p s.free)
    (show 0 ≤ 2*(Nat.card X:ℝ)^(r*q)*((r:ℝ)+2) by positivity)
  have x : (Nat.card X:ℝ)^M = (Nat.card X:ℝ)^(r*q)*(Nat.card X:ℝ)^(m+t) := by
    rw [s.decomp,pow_add]
  unfold charge expense
  rw [x] at a b ⊢
  linarith only [a,b,e]

def Estimate (N G H : Sg X) (α E : ℝ) :=
  α*mass N G - E ≤ mass N (hull ⁅H,H⁆) ∧ mass N H ≤ α*mass N G + E

omit [Finite X] in
theorem Estimate.enlarge {α E E' : ℝ} (a : Estimate N G H α E) (p : E ≤ E') :
    Estimate N G H α E' :=
  ⟨(sub_le_sub_left p _).trans a.1,a.2.trans (add_le_add_right p _)⟩

theorem Band.estimate {α : ℝ} {last : ℕ} (v : Band G H α r q last) (hH : H ≤ G)
    (cl : hull G ≤ G) (T : Transitive G) (hd : 2 ≤ Nat.card X)
    (ha : 0 ≤ α) (hb : α ≤ 1) (R : Kernel G N) (h : G ⊓ level X M ≤ N)
    (hl : 0 < l) (e : Step (Nat.card X) l c) {a : Aut X} (z : Fast a l)
    (p : Local G a) (s : Split r l c q M j m t) (hq : 0 < q) (u : M ≤ last) :
    Estimate N G H α (charge X r * ((1/(Nat.card X : ℝ))^j * (Nat.card X : ℝ)^M)) := by
  obtain ⟨S,A,localH,bound,low,high⟩ := v.bounds
  obtain ⟨y,hy,k⟩ := z m
  have cn := (Nat.mul_le_mul_right (Nat.card X^j) k).trans (small_cycles hd hl e s.span)
  have cp := cost_bound hd R h s cn
  have f : hull ⁅H,H⁆ ≤ G := (hull_mono ((der_le H).trans hH)).trans cl
  have : Nonempty X := (Nat.card_pos_iff.mp (show 0 < Nat.card X by omega)).1
  let w : Row X (r*q) := ⟨List.replicate _ (Classical.arbitrary X),List.length_replicate⟩
  have z' := slack_ok hd hq
  apply Estimate.enlarge (E:=expense X (mass N G) r q m t y.card)
  · rw [s.decomp] at h u
    exact control localH (bound _ u) hH f T R h p hy w ha hb z'.1 z'.2 low high
  · have b : 0 < (Nat.card X:ℝ)^j := pow_pos (by linarith [real_base hd]) _
    have a' := (le_div_iff₀ b).mpr cp
    rw [div_pow,one_pow]
    exact a'.trans_eq (by simp only [div_eq_mul_inv];ring)

end Weak
end Branch
end RegularTree
end PatternCharacters
end

/- Saving -/
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch
namespace Weak


variable {X : Type} [Finite X] {l c r q M j m t k : ℕ} {G H N : Sg X} {α η C : ℝ}

theorem trivial_bracket (R : Kernel G N) (h : H ≤ G) (p : hull H ≤ H)
    (ha : 0 ≤ α) (hb : α ≤ 1) :
    Bracket N G H α (mass N G) := by
  have a := mass_ge R (le_refl G)
  have x := derived_closed_le p
  refine ⟨sub_nonpos.mpr (mul_le_of_le_one_left a hb) |>.trans (mass_ge R (x.trans h)),
    mass_le R x h,?_⟩
  exact (mass_le R h le_rfl).trans (le_add_of_nonneg_left (mul_nonneg ha a))

theorem bounded_depth (hd : 2 ≤ Nat.card X) (R : Kernel G N)
    (h : G ⊓ level X M ≤ N) (p : M ≤ k) (c : (Nat.card X:ℝ)^k * bits (letters X) ≤ C)
    (e : η ≤ 1) : mass N G ≤ C*((Nat.card X:ℝ)^M)^(1-η) := by
  have u := (mass_bound hd R h).trans ((mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (base_unit hd) p) (bits_nonneg (letters_pos X).ne')).trans c)
  exact u.trans (le_mul_of_one_le_right ((mass_ge R le_rfl).trans u)
    (Real.one_le_rpow (one_le_pow₀ (base_unit hd)) (by linarith)))

def PowerBound (G : Sg X) (C η : ℝ) :=
  ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∃ f : Fin 2 → Aut X, span f ≤ G ∧
    ∀ (M : ℕ) (N : Sg X), Kernel G N → G ⊓ level X M ≤ N →
      Bracket N G (span f) α (C*((Nat.card X:ℝ)^M)^(1-η))

/-- One pair for the chosen density. The same constants work for
all densities, all levels and all normal quotients of those levels. -/
theorem all_images {K : Sg X} (B : Branching G K) (hd : 2 ≤ Nat.card X) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η < 1 ∧ PowerBound G C η := by
  obtain ⟨l,u,b,hb,mv⟩ := B.moves
  obtain ⟨a,ha,z⟩ := mover B.copy hb mv
  have hl := moved_length mv
  obtain ⟨c,e⟩ := choose_step hd hl
  let r := l*c*7+1
  have hr : 0 < r := Nat.succ_pos _
  let n := enough X (slots (Nat.card X) r) r
  have hn : width r ≤ n := by unfold n enough;omega
  let D := (Nat.card X : ℝ)^(stretch r l c)
  have dp : 1 ≤ D := one_le_pow₀ (base_unit hd)
  have y : 1 < (Nat.card X:ℝ) := by linarith [real_base hd]
  obtain ⟨η,hη,small,bound⟩ := convert_rate dp dp (one_div_pos.mpr (by linarith : 0 < (Nat.card X:ℝ)))
    (by rw [div_lt_iff₀ (show 0 < (Nat.card X:ℝ) by linarith),one_mul];exact y)
  let V := (Nat.card X:ℝ)^(depth r n 1) * bits (letters X)
  have hv : 0 ≤ V := mul_nonneg (by positivity) (bits_nonneg (letters_pos X).ne')
  have ch := charge_nn X r
  have cd := mul_nonneg ch (show 0 ≤ D by linarith)
  let C := 1+V+charge X r*D
  refine ⟨C,η,by unfold C;linarith,hη,small,?_⟩
  intro α hα α1
  obtain ⟨g,hg,good⟩ := build_pair hd hl e z (r:=r) le_rfl B.closed (B.localizes ha)
    (z:=n) le_rfl hα α1
  refine ⟨g,hg,fun M N R h => ?_⟩
  rcases le_total M (depth r n 1) with p|p
  · exact (trivial_bracket R hg (hull_hull _) hα α1).weaken
      (bounded_depth hd R h p (show V ≤ C by unfold C;linarith) small.le)
  obtain ⟨i,lo,up⟩ := bookends hr hn p
  obtain ⟨j,m,t,split⟩ := split_level l c hr hn lo up
  have pos := (width_pos hr).trans_le (hn.trans (stairs_min (width r) n i))
  have est := (good i).estimate hg B.closed B.trans hd hα α1 R h hl e z (B.localizes ha)
    split pos up.le
  have cap : (Nat.card X:ℝ)^M ≤ D*D^j := by
    unfold D
    rw [← pow_succ',← pow_mul]
    exact pow_le_pow_right₀ (base_unit hd) split.cost
  have rate := mul_le_mul_of_nonneg_left (bound j _ (by positivity) cap) ch
  rw [← mul_assoc (charge X r) D] at rate
  have t' := est.enlarge (rate.trans (mul_le_mul_of_nonneg_right
    (show charge X r * D ≤ C by unfold C;linarith) (Real.rpow_nonneg (by positivity) _)))
  exact ⟨t'.1,mass_le R (derived_closed_le (hull_hull _)) hg,t'.2⟩

end Weak
end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.Weak.level_bound
#print axioms PatternCharacters.RegularTree.Branch.Weak.mass_bound
#print axioms PatternCharacters.RegularTree.Branch.Weak.base_bound
#print axioms PatternCharacters.RegularTree.Branch.Weak.auxiliary
#print axioms PatternCharacters.RegularTree.Branch.Weak.compare_slack
#print axioms PatternCharacters.RegularTree.Branch.Weak.charge_nn
#print axioms PatternCharacters.RegularTree.Branch.Weak.cost_bound
#print axioms PatternCharacters.RegularTree.Branch.Weak.Estimate.enlarge
#print axioms PatternCharacters.RegularTree.Branch.Weak.Band.estimate
#print axioms PatternCharacters.RegularTree.Branch.Weak.trivial_bracket
#print axioms PatternCharacters.RegularTree.Branch.Weak.bounded_depth
#print axioms PatternCharacters.RegularTree.Branch.Weak.all_images
