import ClusterHits

/-! Necessity of connectedness for the set of joint limits, in a compact metric space. -/
open Filter Topology Metric
namespace ClusterHits

theorem repeated_exit {P : ℕ → Prop} (yes : ∃ᶠ n in atTop, P n)
    (no : ∃ᶠ n in atTop, ¬ P n) (N : ℕ) :
    ∃ n ≥ N, P n ∧ ¬ P (n+1) := by
  obtain ⟨a,ha,hpa⟩ := frequently_atTop.mp yes N
  obtain ⟨b,hb,hpb⟩ := frequently_atTop.mp no a
  by_contra h
  apply hpb
  refine Nat.le_induction (motive:=fun j _ => P j) hpa ?_ b hb
  intro n hn hp
  by_contra hn'
  exact h ⟨n, ha.trans hn, hp, hn'⟩

variable {Y : Type*} [MetricSpace Y] [CompactSpace Y]

theorem connected {f : ℕ → Y} (vanish : Tendsto (fun n => dist (f (n+1)) (f n)) atTop (𝓝 0)) :
    IsConnected {y | MapClusterPt y atTop f} := by
  have c : IsClosed {y | MapClusterPt y atTop f} := isClosed_setOfPred_clusterPt
  constructor
  · obtain ⟨x,_,s,hs,hx⟩ := isCompact_univ.tendsto_subseq (x:=f) (fun _ => Set.mem_univ _)
    exact ⟨x,MapClusterPt.of_comp hs.tendsto_atTop hx.mapClusterPt⟩
  apply isPreconnected_closed_iff.mpr
  rintro u v hu hv cover ⟨a,ha,au⟩ ⟨b,hb,bv⟩
  by_contra dis
  have d : Disjoint ({y | MapClusterPt y atTop f} ∩ u) ({y | MapClusterPt y atTop f} ∩ v) :=
    Set.disjoint_left.mpr (fun z h1 h2 => dis ⟨z,h1.1,h1.2,h2.2⟩)
  obtain ⟨U,V,oU,oV,leU,leV,dUV⟩ := normal_separation (c.inter hu) (c.inter hv) d
  have yes : ∃ᶠ n in atTop, f n ∈ U :=
    mapClusterPt_iff_frequently.mp ha U (oU.mem_nhds (leU ⟨ha,au⟩))
  have no : ∃ᶠ n in atTop, f n ∉ U :=
    (mapClusterPt_iff_frequently.mp hb V (oV.mem_nhds (leV ⟨hb,bv⟩))).mono
      (fun _ h => Set.disjoint_left.mp dUV.symm h)
  choose i hi using repeated_exit yes no
  have ti : Tendsto i atTop atTop := tendsto_atTop_mono (fun n => (hi n).1) tendsto_id
  obtain ⟨z,_,s,hs,hz⟩ :=
    isCompact_univ.tendsto_subseq (x:=f ∘ i) (fun _ => Set.mem_univ _)
  have hcl : MapClusterPt z atTop f := MapClusterPt.of_comp (ti.comp hs.tendsto_atTop) hz.mapClusterPt
  have hnext : Tendsto (fun n => f (i (s n)+1)) atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg)
      (fun n => dist_triangle (f (i (s n)+1)) (f (i (s n))) z) ?_
    have h := (vanish.comp (ti.comp hs.tendsto_atTop)).add
      (tendsto_iff_dist_tendsto_zero.mp hz)
    rw [zero_add] at h
    exact h
  rcases cover hcl with hzu | hzv
  · have out : z ∈ Uᶜ := oU.isClosed_compl.mem_of_tendsto hnext
      (Eventually.of_forall (fun n => (hi (s n)).2.2))
    exact out (leU ⟨hcl,hzu⟩)
  · have out : z ∈ Vᶜ := oV.isClosed_compl.mem_of_tendsto hz
      (Eventually.of_forall (fun n => Set.disjoint_left.mp dUV (hi (s n)).2.1))
    exact out (leV ⟨hcl,hzv⟩)

end ClusterHits
#print axioms ClusterHits.repeated_exit
#print axioms ClusterHits.connected
