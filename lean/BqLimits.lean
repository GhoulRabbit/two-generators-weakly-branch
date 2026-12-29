import BqAllKernels
noncomputable section
open scoped Classical BigOperators commutatorElement
namespace PatternCharacters
namespace RegularTree
namespace Branch

variable {X : Type}

open Filter Topology

variable {c r : ℕ} {G K H : Sg X}

structure Filtration (G : Sg X) (N : ℕ → Sg X) : Prop where
  normal : ∀ i, Kernel G (N i)
  decreasing : Antitone N
  separates : ∀ g, (∀ i, g ∈ N i) → g = 1

def Strong (N : ℕ → Sg X) (G H : Sg X) (α : ℝ) : Prop :=
  Tendsto (fun i => mass (N i) H / mass (N i) G) atTop (𝓝 α)

theorem log_ratio_limit {y z : ℕ → ℝ} {α C η : ℝ} (hη : 0 < η)
    (hy : Tendsto y atTop atTop)
    (bounds : ∀ i, α*y i - C*y i^(1-η) ≤ z i ∧ z i ≤ α*y i + C*y i^(1-η)) :
    Tendsto (fun i => z i / y i) atTop (𝓝 α) := by
  have grows : Tendsto (fun i => y i ^ η) atTop atTop := by
    apply tendsto_atTop.mpr
    intro B
    have e : 0 ≤ max B 0 := le_max_right _ _
    apply (tendsto_atTop.mp hy ((max B 0)^η⁻¹)).mono
    intro i h
    exact (le_max_left B 0).trans
      ((Real.rpow_inv_rpow e hη.ne').ge.trans
        (Real.rpow_le_rpow (Real.rpow_nonneg e _) h hη.le))
  have delta : Tendsto (fun i => C * (y i ^ η)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_inv_atTop_zero.comp grows).const_mul C
  have low := (tendsto_const_nhds (x := α)).sub delta
  have high := (tendsto_const_nhds (x := α)).add delta
  rw [sub_zero] at low
  rw [add_zero] at high
  have p : ∀ᶠ i in atTop, 0 < y i := hy.eventually (eventually_gt_atTop _)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · apply p.mono
    intro i e
    apply (le_div_iff₀ e).mpr
    have h := (bounds i).1
    rw [Real.rpow_sub e,Real.rpow_one,div_eq_mul_inv] at h
    linarith only [h]
  · apply p.mono
    intro i e
    apply (div_le_iff₀ e).mpr
    have h := (bounds i).2
    rw [Real.rpow_sub e,Real.rpow_one,div_eq_mul_inv] at h
    linarith only [h]

theorem from_quotients {C η α : ℝ} (hη : 0 < η)
    (e : ∀ N : Sg X, Kernel G N → Bracket N G H α (C * mass N G ^ (1-η)))
    (N : ℕ → Sg X) (kn : ∀ i, Kernel G (N i))
    (size : Tendsto (fun i => (N i).relIndex G) atTop atTop) :
    Strong N G H α ∧ Strong N G (hull ⁅H,H⁆) α := by
  have h : Tendsto (fun i => mass (N i) G) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp size)
  have k (i : ℕ) := e _ (kn i)
  exact ⟨log_ratio_limit (C := C) hη h (fun i =>
    ⟨(k i).1.trans (k i).2.1,(k i).2.2⟩),
    log_ratio_limit (C := C) hη h (fun i =>
    ⟨(k i).1,(k i).2.1.trans (k i).2.2⟩)⟩

variable [Finite X] [Nonempty X]

theorem index_growth (T : System G K c) (d : 2 ≤ Nat.card X)
    {N : ℕ → Sg X} (f : Filtration G N) :
    Tendsto (fun i => (N i).relIndex G) atTop atTop := by
  let p := fun i => (N i).relIndex G
  have mono : Monotone p := fun i j e =>
    Subgroup.relIndex_le_of_le_left (f.decreasing e) ((f.normal j).fin le_rfl)
  have unbounded : ¬ BddAbove (Set.range p) := by
    intro b
    obtain ⟨i,hi⟩ := Nat.sSup_mem (Set.range_nonempty p) b
    have all (j : ℕ) : N i ≤ N j := by
      rcases le_total i j with e|e
      · have w : p i = p j :=
          Nat.le_antisymm (mono e) ((le_csSup b (Set.mem_range_self j)).trans hi.ge)
        have z : (N j).relIndex (N i) * p i = 1 * p i := by
          rw [one_mul]
          exact (Subgroup.relIndex_mul_relIndex _ _ _ (f.decreasing e)
            (f.normal i).sub).trans w.symm
        exact Subgroup.relIndex_eq_one.mp
          (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero ((f.normal i).fin le_rfl)) z)
      · exact f.decreasing e
    obtain ⟨m,q⟩ := (f.normal i).detected T d
    obtain ⟨v,a,ha,h⟩ := q.moves
    exact h (by rw [f.separates a (fun j => all j ha),act_one])
  apply tendsto_atTop.mpr
  intro w
  have ex : ∃ i, w ≤ p i := by
    by_contra! e
    exact unbounded ⟨w,by rintro _ ⟨i,rfl⟩;exact (e i).le⟩
  obtain ⟨i,hi⟩ := ex
  exact eventually_atTop.mpr ⟨i,fun j e => hi.trans (mono e)⟩

/-- One and the same tuple works for all normal filtrations.
    Strong is stated as convergence of logarithmic index ratios. -/
theorem question_five (T : System G K c) (d : 2 ≤ Nat.card X)
    (f : Fin r → K) (gen : Generates f) (α : ℝ) (hα : 0 ≤ α) (α1 : α ≤ 1) :
    ∃ y : Fin (r+1) → Aut X, span y ≤ K ∧
      ∀ N : ℕ → Sg X, Filtration G N →
        Strong N G (span y) α ∧ Strong N G (hull ⁅span y,span y⁆) α := by
  obtain ⟨C,η,_,hη,_,q⟩ := uniform_dimension T d f gen
  obtain ⟨y,hy,ey⟩ := q α hα α1
  exact ⟨y,hy,fun N h => from_quotients hη ey N h.normal (index_growth T d h)⟩

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.log_ratio_limit
#print axioms PatternCharacters.RegularTree.Branch.from_quotients
#print axioms PatternCharacters.RegularTree.Branch.index_growth
#print axioms PatternCharacters.RegularTree.Branch.question_five
