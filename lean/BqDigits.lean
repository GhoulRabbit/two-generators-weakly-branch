import BqCompress
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters
namespace RegularTree
namespace Branch

variable {X : Type}

/-- Prefix counts use the nonterminating expansion at positive d-adic
    rationals. Thus one definition also covers alpha = 1. -/
structure Digits (d : ℕ) where
  size : ℕ → ℕ
  digit : ℕ → ℕ
  zero : size 0 = 0
  low : ∀ j, digit j < d
  step : ∀ j, size (j+1) = size j * d + digit j

def Tracks {d : ℕ} (b : Digits d) (α : ℝ) : Prop :=
  ∀ j, (b.size j : ℝ) ≤ α * (d:ℝ)^j ∧ α * (d:ℝ)^j ≤ (b.size j : ℝ) + 1

theorem make_digits {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (ha : 0 ≤ α) (hb : α ≤ 1) :
    ∃ b : Digits d, Tracks b α := by
  by_cases e : α = 0
  · subst α
    refine ⟨⟨fun _ => 0,fun _ => 0,rfl,fun _ => by show 0 < d;omega,fun _ => by simp⟩,?_⟩
    intro j
    simp
  have pa : 0 < α := lt_of_le_of_ne ha (Ne.symm e)
  have pd : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  let f := fun j : ℕ => α * (d:ℝ)^j
  let p := fun j => ⌈f j⌉₊ - 1
  have good (j) : (p j : ℝ) < f j ∧ f j ≤ (p j : ℝ) + 1 := by
    have pos : 0 < f j := mul_pos pa (pow_pos pd _)
    have h : 1 ≤ ⌈f j⌉₊ := Nat.ceil_pos.mpr pos
    dsimp only [p]
    rw [Nat.cast_sub h,Nat.cast_one]
    exact ⟨by linarith [Nat.ceil_lt_add_one pos.le],by linarith [Nat.le_ceil (f j)]⟩
  have start : p 0 = 0 := by
    have q := (good 0).1
    simp only [f,pow_zero,mul_one] at q
    have : (p 0:ℝ) < 1 := q.trans_le hb
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by exact_mod_cast this))
  have bnds (j) : p j * d ≤ p (j+1) ∧ p (j+1) < p j * d + d := by
    have u : f (j+1) = f j * (d:ℝ) := by dsimp [f];rw [pow_succ,mul_assoc]
    obtain ⟨a,b⟩ := good (j+1)
    rw [u] at a b
    have z : ((p j * d:ℕ) : ℝ) < ((p (j+1) + 1:ℕ) : ℝ) := by
      push_cast
      exact (mul_lt_mul_of_pos_right (good j).1 pd).trans_le b
    have y : (p (j+1):ℝ) < ((p j * d + d:ℕ):ℝ) := by
      push_cast
      exact a.trans_le (by simpa [add_mul] using mul_le_mul_of_nonneg_right (good j).2 pd.le)
    exact ⟨Nat.le_of_lt_succ (by exact_mod_cast z),by exact_mod_cast y⟩
  refine ⟨⟨p,fun j => p (j+1) - p j * d,start,fun j => ?_,
    fun j => (Nat.add_sub_of_le (bnds j).1).symm⟩,?_⟩
  · have := bnds j
    dsimp only
    omega
  · intro j
    exact ⟨(good j).1.le,(good j).2⟩

variable {d : ℕ}

abbrev Choices (b : Digits d) := (j : ℕ) × Fin (b.digit j)

def address (b : Digits d) (i : Choices b) := d*i.1 + i.2.val

theorem addr_small (b : Digits d) (i : Choices b) : i.2.val < d :=
  i.2.isLt.trans (b.low _)

theorem addr_bound (b : Digits d) (i : Choices b) : address b i < d*(i.1+1) := by
  rw [address,Nat.mul_succ]
  exact Nat.add_lt_add_left (addr_small b i) _

theorem addr_inj (b : Digits d) : Function.Injective (address b) := by
  rintro ⟨j,u⟩ ⟨k,v⟩ e
  change d*j+u.val = d*k+v.val at e
  have a := u.isLt.trans (b.low j)
  have c := v.isLt.trans (b.low k)
  have w := congrArg (· % d) e
  dsimp only at w
  rw [Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt c] at w
  have eq : j = k := Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) (by omega)
  subst k
  rw [Fin.ext w]

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.make_digits
#print axioms PatternCharacters.RegularTree.Branch.addr_small
#print axioms PatternCharacters.RegularTree.Branch.addr_bound
#print axioms PatternCharacters.RegularTree.Branch.addr_inj
