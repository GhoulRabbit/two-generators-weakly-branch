import Mathlib.Topology.Sequences
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-! Pointwise cluster sets of continuous observations. -/
open Filter Topology Metric
namespace ClusterHits
variable {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]

theorem test {C : Set Y} (hc : IsCompact C) (f : ℕ → Y) :
    (∃ y ∈ C, MapClusterPt y atTop f) ↔
    ∀ h : ℕ, ∃ i ≥ h, ∃ y ∈ C, dist (f i) y < 1/((h:ℝ)+1) := by
  constructor
  · rintro ⟨y,hy,hf⟩ h
    have hball := mapClusterPt_iff_frequently.mp hf
      (ball y (1/((h:ℝ)+1))) (ball_mem_nhds y (by positivity))
    obtain ⟨i,hi,mem⟩ := frequently_atTop.mp hball h
    exact ⟨i,hi,y,hy,mem⟩
  intro h
  choose i hi using h
  have ys (j : ℕ) := (hi j).2
  choose y hy using ys
  obtain ⟨z,hz,s,hs,hzs⟩ := hc.tendsto_subseq (x:=y) (fun n => (hy n).1)
  have ti : Tendsto i atTop atTop := tendsto_atTop_mono (fun n => (hi n).1) tendsto_id
  have d0 : Tendsto (fun n => dist (f (i n)) (y n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => (hy n).2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨z,hz,MapClusterPt.of_comp (ti.comp hs.tendsto_atTop) ?_⟩
  apply Tendsto.mapClusterPt
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun n => dist_triangle (f (i (s n))) (y (s n)) z) ?_
  have t := (d0.comp hs.tendsto_atTop).add (tendsto_iff_dist_tendsto_zero.mp hzs)
  rw [zero_add] at t
  exact t

theorem hit {C : Set Y} (hc : IsCompact C) {f : ℕ → X → Y}
    (hf : ∀ i, Continuous (f i)) :
    IsGδ {x | ∃ y ∈ C, MapClusterPt y atTop (fun i => f i x)} := by
  let V (h : ℕ) := {x | ∃ i ≥ h, ∃ y ∈ C, dist (f i x) y < 1/((h:ℝ)+1)}
  have eq : {x | ∃ y ∈ C, MapClusterPt y atTop (fun i => f i x)} = ⋂ h, V h := by
    ext x
    rw [Set.mem_iInter]
    exact test hc (fun i => f i x)
  rw [eq]
  apply IsGδ.iInter_of_isOpen
  intro h
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨i,hi,y,hy,hd⟩
  exact ⟨(f i) ⁻¹' ball y (1/((h:ℝ)+1)),
    (fun _ he => ⟨i,hi,y,hy,he⟩), isOpen_ball.preimage (hf i),hd⟩

theorem sampled_hit [CompactSpace Y] {C : Set Y} (hc : IsClosed C)
    {f : ℕ → X → Y} (hf : ∀ i, Continuous (f i)) (s : ℕ → ℕ) :
    IsGδ {x | ∃ y ∈ C, MapClusterPt y atTop (fun i => f (s i) x)} :=
  hit hc.isCompact (f:=fun i => f (s i)) (fun i => hf (s i))

theorem inclusion {f : ℕ → Y} {s : ℕ → ℕ} (hs : StrictMono s) :
    {y | MapClusterPt y atTop (f ∘ s)} ⊆ {y | MapClusterPt y atTop f} :=
  fun _ => MapClusterPt.of_comp hs.tendsto_atTop

end ClusterHits

#print axioms ClusterHits.test
#print axioms ClusterHits.hit
#print axioms ClusterHits.sampled_hit
#print axioms ClusterHits.inclusion
