import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite estimates used in fitting logarithmic orders to prescribed curves. -/
namespace TrackCounts

open Finset

def Admissible (f : ℝ → ℝ) : Prop :=
  f 0 = 0 ∧ ∀ u v, 0 ≤ u → u ≤ v → 0 ≤ f v - f u ∧ f v - f u ≤ v - u

theorem stable {f : ℝ → ℝ} (h : Admissible f) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |f v - f u| ≤ |v-u| := by
  rcases le_total u v with hle|hle
  · have hh := h.2 _ _ hu hle
    rw [abs_of_nonneg hh.1, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hh.2
  · have hh := h.2 _ _ hv hle
    rw [abs_of_nonpos (by linarith : f v - f u ≤ 0), abs_of_nonpos (by linarith : v-u ≤ 0)]
    linarith

/-- For an interval of nominal logarithmic length V, a single floor rounding
of the secant slope costs at most V/k in the final logarithmic order. -/
theorem round {k : ℕ} (hk : 0 < k) {V D : ℝ} (hV : 0 < V)
    (hD : 0 ≤ D) (hmax : D ≤ V) :
    ∃ j : ℕ, j ≤ k ∧ 0 ≤ D - V*(j:ℝ)/k ∧ D - V*(j:ℝ)/k ≤ V/k := by
  let a := (k:ℝ)*D/V
  have hp : (0:ℝ) < k := by positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have hu : a ≤ k := by
    unfold a
    exact (div_le_iff₀ hV).mpr (mul_le_mul_of_nonneg_left hmax hp.le)
  have h₁ := Nat.floor_le ha
  have h₂ := Nat.lt_floor_add_one a
  refine ⟨⌊a⌋₊,?_,?_,?_⟩
  · exact_mod_cast h₁.trans hu
  · have hx := (le_div_iff₀ hV).mp h₁
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hp).mpr
    nlinarith
  · have hx := (div_lt_iff₀ hV).mp h₂
    apply (sub_le_iff_le_add).mpr
    rw [← add_div]
    apply (le_div_iff₀ hp).mpr
    nlinarith

/-- Construct all selections in a prescribed finite schedule at once.
The same formula, evaluated separately at each j, works for every horizon. -/
theorem all_prefixes {f : ℝ → ℝ} (hf : Admissible f) (s : ℕ → ℝ)
    (start : s 0 = 0) (inc : StrictMono s)
    (k : ℕ → ℕ) (hk : ∀ j, 0 < k j) :
    ∃ a : ℕ → ℕ, (∀ j, a j ≤ k j) ∧ ∀ N,
     0 ≤ f (s N) - ∑ j ∈ range N, (s (j+1) - s j)*(a j:ℝ)/k j ∧
     f (s N) - (∑ j ∈ range N, (s (j+1) - s j)*(a j:ℝ)/k j) ≤
       ∑ j ∈ range N, (s (j+1)-s j)/(k j:ℝ) := by
  have r (j : ℕ) := inc (Nat.lt_succ_self j)
  have sn (j : ℕ) : 0 ≤ s j := by simpa only [start] using inc.monotone (Nat.zero_le j)
  have chooseOne (j : ℕ) := round (hk j) (sub_pos.mpr (r j))
    (hf.2 (s j) (s (j+1)) (sn j) (r j).le).1
    (hf.2 (s j) (s (j+1)) (sn j) (r j).le).2
  choose a ha using chooseOne
  refine ⟨a,fun j => (ha j).1,?_⟩
  intro N
  induction N with
  | zero => simp [start,hf.1]
  | succ N ih =>
    have hh := (ha N).2
    rw [sum_range_succ, sum_range_succ]
    constructor <;> linarith

/-- Error due to the observed numerator, summed rounding, and the discrepancy
between actual and nominal log index. -/
theorem transfer {f : ℝ → ℝ} (hf : Admissible f) {a b s r ea eb er : ℝ}
    (hb : 0 ≤ b) (hs : 0 ≤ s) (ha : |a-r| ≤ ea)
    (hr : 0 ≤ f s - r ∧ f s - r ≤ er) (hd : |b-s| ≤ eb) :
    |a-f b| ≤ ea+er+eb := by
  have ht := abs_le.mp ((stable hf hs hb).trans hd)
  have hu := abs_le.mp ha
  exact abs_le.mpr (by constructor <;> linarith)

/-- Inserting observations between two endpoints changes the worst
error by at most the maximum allowed logarithmic jump. -/
theorem refine_between {f : ℝ → ℝ} (hf : Admissible f) {a a' b b' cap e : ℝ}
    (h : |a-f b| ≤ e) (hb : 0 ≤ b)
    (ha : a ≤ a') (step : a'-a ≤ b'-b) (cost : b'-b ≤ cap) :
    |a'-f b'| ≤ e+cap := by
  have ht := hf.2 b b' hb (by linarith)
  have hu := abs_le.mp h
  exact abs_le.mpr (by constructor <;> linarith)

/-- Re-centering after intersecting an inverse image with an auxiliary
filtration loses the padding once, even though it enters two estimates. -/
theorem lift_error {orig aux lift pad : ℝ}
    (o : 0 ≤ aux-orig ∧ aux-orig ≤ pad)
    (p : 0 ≤ aux-lift ∧ aux-lift ≤ pad) : |lift-orig| ≤ pad :=
  abs_le.mpr (by constructor <;> linarith)


/-- The normalized jump of any constrained path between two scales. -/
theorem ratio_change {a a' b b' : ℝ}
    (hb : 0 < b) (hb' : b ≤ b') (ha : 0 ≤ a) (small : a ≤ b)
    (grow : 0 ≤ a'-a ∧ a'-a ≤ b'-b) :
    |a'/b' - a/b| ≤ 1-b/b' := by
  have hbp := hb.trans_le hb'
  rw [show a'/b' - a/b = (a'*b - a*b')/(b'*b) by field_simp,
    show 1-b/b' = ((b'-b)*b)/(b'*b) by field_simp, abs_le]
  have d := mul_pos hbp hb
  constructor
  · rw [← neg_div, div_le_div_iff_of_pos_right d]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr small),
      mul_nonneg grow.1 hb.le]
  · rw [div_le_div_iff_of_pos_right d]
    nlinarith [mul_le_mul_of_nonneg_right grow.2 hb.le,
      mul_nonneg ha (sub_nonneg.mpr hb')]

/-- With bounded multiplicative gaps an intermediate ratio is controlled
by the next sample. The result does not require a small-jump hypothesis. -/
theorem bounded_sampling {a a' b b' C : ℝ}
    (hb : 0 < b) (hp : 0 < b') (nonneg : 0 ≤ a)
    (inc : a ≤ a') (gap : b' ≤ C*b) : a/b ≤ C*(a'/b') := by
  rw [← mul_div_assoc, div_le_div_iff₀ hb hp]
  calc
    a*b' ≤ a'*b' := mul_le_mul_of_nonneg_right inc hp.le
    _ ≤ a'*(C*b) := mul_le_mul_of_nonneg_left gap (nonneg.trans inc)
    _ = C*a'*b := by ring

end TrackCounts
#print axioms TrackCounts.stable
#print axioms TrackCounts.round
#print axioms TrackCounts.all_prefixes
#print axioms TrackCounts.transfer
#print axioms TrackCounts.refine_between
#print axioms TrackCounts.lift_error

#print axioms TrackCounts.ratio_change
#print axioms TrackCounts.bounded_sampling
