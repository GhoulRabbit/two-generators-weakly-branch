import Mathlib.Algebra.Module.CharacterModule
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
/-!
The finite obstruction used for the character argument.  We keep an actual
table of errors on the quotient, instead of invoking a cohomology package.
-/
noncomputable section
open scoped BigOperators
namespace PatternCharacters

abbrev Torus := AddCircle (1 : ℚ)

theorem finite_killed (n : ℕ) (hn : 0 < n) :
    Set.Finite {a : Torus | n • a = 0} := by
  let : Fact (0 < (1 : ℚ)) := ⟨by decide⟩
  let f : Fin n → Set Torus := fun i => {a | addOrderOf a = i.val + 1}
  have h : (⋃ i, f i).Finite :=
    Set.finite_iUnion (fun i => AddCircle.finite_setOfPred_addOrderOf_eq 1 (Nat.succ_pos i.val))
  refine h.subset ?_
  intro a ha
  have hd : addOrderOf a ∣ n := addOrderOf_dvd_of_nsmul_eq_zero ha
  have hp := Nat.pos_of_dvd_of_pos hd hn
  have hl := Nat.le_of_dvd hn hd
  exact Set.mem_iUnion.mpr ⟨⟨addOrderOf a - 1, by omega⟩, by
    change addOrderOf a = addOrderOf a - 1 + 1
    omega⟩

variable {B F : Type*} [Group B] [Group F]

structure Invariant (π : B →* F) (θ : B → Torus) : Prop where
  add : ∀ v w, π v = 1 → π w = 1 → θ (v * w) = θ v + θ w
  conj : ∀ g v, π v = 1 → θ (g * v * g⁻¹) = θ v

variable (π : B →* F) (t : F → B) (θ : B → Torus)

def residue (g : B) : B := g * (t (π g))⁻¹
def factor (a b : F) : B := t a * t b * (t (a*b))⁻¹
def bare (g : B) : Torus := θ (residue π t g)
def table (a b : F) : Torus := -θ (factor t a b)

variable {π t θ}

theorem residue_mem (ht : ∀ a, π (t a) = a) (g : B) :
    π (residue π t g) = 1 := by simp [residue,ht]

theorem factor_mem (ht : ∀ a, π (t a) = a) (a b : F) :
    π (factor t a b) = 1 := by
  simp only [factor,map_mul,map_inv,ht]
  group

theorem defect (ht : ∀ a, π (t a) = a) (hi : Invariant π θ) (g h : B) :
    bare π t θ g + bare π t θ h - bare π t θ (g*h) = table t θ (π g) (π h) := by
  let z := t (π g)
  have hv : π (z * residue π t h * z⁻¹) = 1 := by
    rw [map_mul,map_mul,residue_mem ht,map_inv]
    group
  have hh : residue π t (g*h) =
      residue π t g * (z * residue π t h * z⁻¹) * factor t (π g) (π h) := by
    simp only [residue,factor,map_mul,z]
    group
  unfold bare table
  rw [hh,hi.add _ _ (by rw [map_mul,residue_mem ht,hv,one_mul]) (factor_mem ht _ _),
      hi.add _ _ (residue_mem ht _) hv,hi.conj _ _ (residue_mem ht _)]
  abel

theorem cocycle (ht : ∀ a, π (t a) = a) (hi : Invariant π θ) (a b c : F) :
    table t θ a b + table t θ (a*b) c = table t θ b c + table t θ a (b*c) := by
  have f := defect ht hi (t a) (t b)
  have g := defect ht hi (t a*t b) (t c)
  have h := defect ht hi (t b) (t c)
  have k := defect ht hi (t a) (t b*t c)
  simp only [map_mul,ht,mul_assoc] at f g h k
  rw [← f,← g,← h,← k]
  abel

variable [Fintype F]

def totals (c : F → F → Torus) (a : F) : Torus := ∑ b, c a b

theorem averaged (ht : ∀ a, π (t a) = a) (hi : Invariant π θ) (a b : F) :
    Fintype.card F • table t θ a b =
      totals (table t θ) a + totals (table t θ) b - totals (table t θ) (a*b) := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun c _ => cocycle ht hi a b c)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ] at h
  have e : ∑ c, table t θ a (b*c) = totals (table t θ) a :=
    Equiv.sum_comp (Equiv.mulLeft b) (table t θ a)
  rw [e] at h
  exact eq_sub_iff_add_eq.mpr (h.trans (add_comm _ _))

def corr (c : F → F → Torus) (a : F) : Torus :=
  (↑(((Fintype.card F : ℤ) : ℚ)⁻¹ * (AddCircle.equivIco (1 : ℚ) 0 (totals c a) : ℚ)) : Torus)

theorem corr_spec (c : F → F → Torus) (a : F) :
    Fintype.card F • corr c a = totals c a :=
  by
    have hp : (Fintype.card F : ℤ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := F)).ne'
    let n : ℤ := Fintype.card F
    have hn : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp
    suffices n • corr c a = totals c a by simpa [n] using this
    change n • QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))
      ((n : ℚ)⁻¹ * ↑(AddCircle.equivIco (1 : ℚ) 0 (totals c a))) = totals c a
    rw [← map_zsmul, ← smul_mul_assoc, zsmul_eq_mul, mul_inv_cancel₀ hn, one_mul]
    exact (AddCircle.equivIco (1 : ℚ) 0).symm_apply_apply _


def patched (π : B →* F) (t : F → B) (θ : B → Torus) (g : B) : Torus :=
  bare π t θ g - corr (table t θ) (π g)

def short (t : F → B) (θ : B → Torus) (a b : F) : Torus :=
  let c := table t θ
  c a b - (corr c a + corr c b - corr c (a*b))

theorem patch_eq (ht : ∀ a, π (t a) = a) (hi : Invariant π θ) (g h : B) :
    patched π t θ g + patched π t θ h - patched π t θ (g*h) =
      short t θ (π g) (π h) := by
  simp only [patched,short,map_mul]
  nth_rw 1 [← defect ht hi g h]
  abel

theorem short_bound (ht : ∀ a, π (t a) = a) (hi : Invariant π θ) (a b : F) :
    Fintype.card F • short t θ a b = 0 := by
  simp only [short,smul_sub,smul_add,corr_spec,averaged ht hi a b,sub_self]

theorem patch_on (ht : ∀ a, π (t a) = a) (hi : Invariant π θ) (v : B)
    (hv : π v = 1) :
    patched π t θ v - patched π t θ 1 = θ v := by
  have e : π (t 1)⁻¹ = 1 := by rw [map_inv,ht,inv_one]
  simp only [patched,bare,residue,hv,map_one,one_mul,hi.add _ _ hv e]
  abel

/-- Identical finite codes give a character extending the difference. -/
theorem finite_codes {H Q : Type} [Group H] [Group Q] [Finite Q]
    (ρ : H →* Q) (sur : Function.Surjective ρ) :
    ∃ (P : Type) (_ : Finite P)
      (code : {χ : H → Torus // Invariant ρ χ} → P),
      ∀ χ ψ, code χ = code ψ →
       ∃ f : H → Torus, (∀ g h, f (g*h) = f g + f h) ∧
         ∀ k, ρ k = 1 → f k = χ.val k - ψ.val k := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  choose t ht using sur
  let A := {a : Torus // Fintype.card Q • a = 0}
  let : Finite A := (finite_killed (Fintype.card Q) Fintype.card_pos).to_subtype
  let code : {χ : H → Torus // Invariant ρ χ} → Q → Q → A :=
    fun χ a b => ⟨short t χ.val a b,short_bound ht χ.property a b⟩
  refine ⟨Q → Q → A,inferInstance,code,?_⟩
  intro χ ψ eq
  let f := fun g => patched ρ t χ.val g - patched ρ t ψ.val g
  have h : ∀ g h : H, f (g*h) = f g + f h := by
    intro g h
    have e : short t χ.val (ρ g) (ρ h) = short t ψ.val (ρ g) (ρ h) :=
      congrArg Subtype.val (congrFun (congrFun eq (ρ g)) (ρ h))
    rw [← patch_eq ht χ.property,← patch_eq ht ψ.property] at e
    apply sub_eq_zero.mp
    calc
      f (g*h) - (f g + f h) =
          (patched ρ t ψ.val g + patched ρ t ψ.val h - patched ρ t ψ.val (g*h)) -
          (patched ρ t χ.val g + patched ρ t χ.val h - patched ρ t χ.val (g*h)) := by unfold f; abel
      _ = 0 := by rw [e,sub_self]
  refine ⟨f,h,?_⟩
  intro k hk
  have hu : f 1 = 0 := by
    have hh := h 1 1
    rw [one_mul] at hh
    exact (add_left_cancel (hh.symm.trans (add_zero _).symm))
  calc
    f k = f k - f 1 := by rw [hu,sub_zero]
    _ = (patched ρ t χ.val k - patched ρ t χ.val 1) -
       (patched ρ t ψ.val k - patched ρ t ψ.val 1) := by unfold f; abel
    _ = _ := by rw [patch_on ht χ.property k hk,patch_on ht ψ.property k hk]

end PatternCharacters
end

#print axioms PatternCharacters.finite_killed
#print axioms PatternCharacters.residue_mem
#print axioms PatternCharacters.factor_mem
#print axioms PatternCharacters.defect
#print axioms PatternCharacters.cocycle
#print axioms PatternCharacters.averaged
#print axioms PatternCharacters.corr_spec
#print axioms PatternCharacters.patch_eq
#print axioms PatternCharacters.short_bound
#print axioms PatternCharacters.patch_on
#print axioms PatternCharacters.finite_codes
