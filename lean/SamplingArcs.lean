import TrackCounts

/-! Scalar restrictions on the observed ratios in a gap of multiplicative size R. -/
namespace SamplingArcs

/-- A count normalized to start at time one. -/
def Valid (R : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ s t : ℝ, 1 ≤ s → s ≤ t → t ≤ R → 0 ≤ f t - f s ∧ f t - f s ≤ t - s

theorem endpoints {R a b : ℝ} {f : ℝ → ℝ} (h : Valid R f)
    (hR : 1 ≤ R) (ha : f 1 = a) (hb : f R = R*b) :
    0 ≤ R*b-a ∧ R*b-a ≤ R-1 := by
  simpa only [ha,hb] using h 1 R le_rfl hR le_rfl

theorem holes {R v w : ℝ} {f g : ℝ → ℝ} (hR : 1 ≤ R)
    (hf : Valid R f) (hg : Valid R g)
    (down : w ≤ f 1 ∧ f R ≤ R*v) (up : g 1 ≤ v ∧ R*w ≤ g R) :
    w ≤ R*v ∧ 1-v ≤ R*(1-w) := by
  constructor
  · linarith [(hf 1 R le_rfl hR le_rfl).1]
  · linarith [(hg 1 R le_rfl hR le_rfl).2]

theorem extremes {R a b s : ℝ} {f : ℝ → ℝ} (h : Valid R f)
    (h1 : 1 ≤ s) (h2 : s ≤ R) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (first : a ≤ f 1 ∧ f 1 ≤ b) (last : R*a ≤ f R ∧ f R ≤ R*b) :
    a/(a+R*(1-a)) ≤ f s/s ∧ f s/s ≤ R*b/(1-b+R*b) := by
  have hs : 0 < s := by linarith
  have hR := h1.trans h2
  have ra : 0 ≤ R*(1-a) := mul_nonneg (by linarith) (by linarith)
  have left : 0 < a+R*(1-a) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr (hab.trans hb))]
  have right : 0 < 1-b+R*b := by nlinarith [mul_nonneg (sub_nonneg.mpr hR) (ha.trans hab)]
  have i := h 1 s le_rfl h1 h2
  have j := h s R h1 h2 le_rfl
  have base : a ≤ f s := by linarith
  have cap : f s ≤ R*b := by linarith
  constructor
  · rw [div_le_div_iff₀ left hs]
    have g : s ≤ f s + R*(1-a) := by linarith
    linarith [mul_le_mul_of_nonneg_left g ha, mul_le_mul_of_nonneg_right base ra]
  · rw [div_le_div_iff₀ hs right]
    have g : f s + (1-b) ≤ s := by linarith
    have rb : 0 ≤ R*b := mul_nonneg (by linarith) (ha.trans hab)
    linarith [mul_le_mul_of_nonneg_left g rb,
      mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr hb)]

def low (R a s : ℝ) := max a (s-R*(1-a))
def high (R b s : ℝ) := min (b+s-1) (R*b)

theorem low_valid (R a : ℝ) : Valid R (low R a) := by
  intro s t _ st _
  unfold low
  constructor
  · exact sub_nonneg.mpr (max_le_max le_rfl (by linarith))
  rw [sub_le_iff_le_add]
  exact max_le (by linarith [le_max_left a (s-R*(1-a))])
    (by linarith [le_max_right a (s-R*(1-a))])

theorem high_valid (R b : ℝ) : Valid R (high R b) := by
  intro s t _ st _
  unfold high
  constructor
  · exact sub_nonneg.mpr (min_le_min (by linarith) le_rfl)
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  exact le_min (by linarith [min_le_left (b+t-1) (R*b)])
    (by linarith [min_le_right (b+t-1) (R*b)])

theorem attain {R a : ℝ} (r : 1 ≤ R) (p : 0 ≤ a) (q : a ≤ 1) :
    low R a 1 = a ∧ low R a R = R*a ∧
    high R a 1 = a ∧ high R a R = R*a ∧
    (1 ≤ a+R*(1-a) ∧ a+R*(1-a) ≤ R) ∧ low R a (a+R*(1-a)) = a ∧
    (1 ≤ 1-a+R*a ∧ 1-a+R*a ≤ R) ∧ high R a (1-a+R*a) = R*a := by
  have h := mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr q)
  have g := mul_nonneg (sub_nonneg.mpr r) p
  unfold low high
  rw [max_eq_left (show 1-R*(1-a) ≤ a by linarith),
    max_eq_right (show a ≤ R-R*(1-a) by linarith),
    min_eq_left (show a+1-1 ≤ R*a by linarith),
    min_eq_right (show R*a ≤ a+R-1 by linarith),
    max_eq_left (show a+R*(1-a)-R*(1-a) ≤ a by linarith),
    min_eq_right (show R*a ≤ a+(1-a+R*a)-1 by linarith)]
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩ <;> linarith

end SamplingArcs
#print axioms SamplingArcs.endpoints
#print axioms SamplingArcs.holes
#print axioms SamplingArcs.extremes
#print axioms SamplingArcs.low_valid
#print axioms SamplingArcs.high_valid
#print axioms SamplingArcs.attain
