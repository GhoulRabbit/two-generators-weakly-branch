import RadDefect
/-!
Unbundled characters on subgroups, with an explicit subgroup of
constancy.  Values off the indicated subgroup are immaterial.
-/
noncomputable section
open scoped BigOperators
namespace PatternCharacters

variable {G : Type} [Group G] {H K L : Subgroup G} {f g : G → Torus}

def AddOn (H : Subgroup G) (f : G → Torus) :=
  ∀ a ∈ H, ∀ b ∈ H, f (a*b) = f a + f b

def Kills (K : Subgroup G) (f : G → Torus) :=
  ∀ k ∈ K, f k = 0

def InvarOn (K H : Subgroup G) (f : G → Torus) :=
  AddOn K f ∧ ∀ h ∈ H, ∀ k ∈ K, f (h * k * h⁻¹) = f k

theorem AddOn.one (hf : AddOn H f) : f 1 = 0 := by
  have e := hf 1 H.one_mem 1 H.one_mem
  rw [one_mul] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

theorem AddOn.inv (hf : AddOn H f) (a : G) (ha : a ∈ H) :
    f a⁻¹ = - f a := by
  have e := hf a ha a⁻¹ (H.inv_mem ha)
  rw [mul_inv_cancel,hf.one] at e
  exact eq_neg_of_add_eq_zero_right e.symm

theorem AddOn.invar (hf : AddOn H f) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    f (a * b * a⁻¹) = f b := by
  rw [hf _ (H.mul_mem ha hb) _ (H.inv_mem ha),hf _ ha _ hb,hf.inv _ ha]
  abel

theorem AddOn.sub (hf : AddOn H f) (hg : AddOn H g) :
    AddOn H (f-g) := by
  intro a ha b hb
  simp only [Pi.sub_apply,hf a ha b hb,hg a ha b hb]
  abel

theorem AddOn.pow (hf : AddOn H f) {a : G} (ha : a ∈ H) (n : ℕ) :
    f (a^n) = n • f a := by
  induction n with
  | zero => simp [hf.one]
  | succ n ih => rw [pow_succ, hf _ (H.pow_mem ha n) a ha,ih,succ_nsmul]

theorem Kills.mono (hf : Kills H f) (h : K ≤ H) : Kills K f :=
  fun a ha => hf a (h ha)

theorem Kills.sub (hf : Kills H f) (hg : Kills H g) : Kills H (f-g) :=
  fun a ha => by rw [Pi.sub_apply,hf _ ha,hg _ ha,sub_self]

theorem finite_extension_codes (K H : Subgroup G) [K.Normal] [K.FiniteIndex] (h : K ≤ H) :
    ∃ (P : Type) (_ : Finite P)
      (code : {χ : G → Torus // InvarOn K H χ} → P),
      ∀ χ ψ, code χ = code ψ →
       ∃ ξ : G → Torus, AddOn H ξ ∧
         ∀ k ∈ K, ξ k = χ.val k - ψ.val k := by
  classical
  let p := (QuotientGroup.mk' K).comp H.subtype
  let q := p.rangeRestrict
  have hk (k : H) : q k = 1 ↔ (k:G) ∈ K := by
    change (⟨p k,_⟩ : p.range) = 1 ↔ _
    rw [Subtype.ext_iff]
    exact QuotientGroup.eq_one_iff (k:G)
  obtain ⟨P,hP,u,e⟩ := finite_codes q p.rangeRestrict_surjective
  let lift : {χ : G → Torus // InvarOn K H χ} → {f : H → Torus // Invariant q f} :=
    fun χ => ⟨fun a => χ.val a,⟨fun a b ha hb =>
      χ.property.1 _ ((hk a).mp ha) _ ((hk b).mp hb),fun a b hb =>
      χ.property.2 _ a.property _ ((hk b).mp hb)⟩⟩
  refine ⟨P,hP,fun χ => u (lift χ),?_⟩
  intro χ ψ eq
  obtain ⟨v,add,ext⟩ := e (lift χ) (lift ψ) eq
  let ξ := fun a : G => if ha : a ∈ H then v ⟨a,ha⟩ else 0
  refine ⟨ξ,?_,?_⟩
  · intro a ha b hb
    simp only [ξ, dite_eq_left ha,dite_eq_left hb,dite_eq_left (H.mul_mem ha hb)]
    exact add ⟨a,ha⟩ ⟨b,hb⟩
  · intro a ha
    simp only [ξ,dite_eq_left (h ha)]
    exact ext ⟨a,h ha⟩ ((hk _).mpr ha)

theorem finite_bound {I : Type*} [Finite I] (p : I → ℕ) :
    ∃ n, ∀ i, p i ≤ n := by
  classical
  let := Fintype.ofFinite I
  exact ⟨Finset.univ.sup p,fun i => Finset.le_sup (f := p) (Finset.mem_univ i)⟩

theorem finite_choices {I P : Type*} [Finite P] (code : I → P) (depth : I → ℕ) :
    ∃ n, ∀ i, ∃ j, code j = code i ∧ depth j ≤ n := by
  classical
  choose repr he using fun k : Set.range code => k.property
  obtain ⟨n,h⟩ := finite_bound (fun k => depth (repr k))
  exact ⟨n,fun i => ⟨repr ⟨code i,i,rfl⟩,he ⟨code i,i,rfl⟩,h _⟩⟩

end PatternCharacters
end

#print axioms PatternCharacters.AddOn.one
#print axioms PatternCharacters.AddOn.inv
#print axioms PatternCharacters.AddOn.invar
#print axioms PatternCharacters.AddOn.sub
#print axioms PatternCharacters.AddOn.pow
#print axioms PatternCharacters.Kills.mono
#print axioms PatternCharacters.Kills.sub
#print axioms PatternCharacters.finite_extension_codes
#print axioms PatternCharacters.finite_bound
#print axioms PatternCharacters.finite_choices
