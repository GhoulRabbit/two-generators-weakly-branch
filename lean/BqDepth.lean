import BqMarker
noncomputable section
open scoped Classical BigOperators
namespace PatternCharacters
namespace RegularTree
namespace Branch

variable {X : Type}

variable {n r c : ℕ} {z : Row X n} {g : Aut X} {K G : Sg X}

/-- Words z^p, going down the unused child block. -/
def path (z : List X) : ℕ → List X
  | 0 => []
  | n+1 => z ++ path z n

@[simp] theorem path_len (z : List X) (j : ℕ) : (path z j).length = z.length * j := by
  induction j with
  | zero => simp [path]
  | succ j ih =>
    rw [path,List.length_append,ih,Nat.mul_succ,add_comm]

theorem path_add (z : List X) (j k : ℕ) : path z (j+k) = path z j ++ path z k := by
  induction j with
  | zero => simp [path]
  | succ j ih =>
    rw [Nat.succ_add,path,ih,path,List.append_assoc]

theorem path_next (z : List X) (j : ℕ) : path z (j+1) = path z j ++ z := by
  rw [path_add]
  simp [path]

def query (b a : Aut X) := ⁅b,tilt a b⁆

@[simp] theorem query_id (b : Aut X) : query b 1 = 1 := by simp [query,commutatorElement_def]

theorem query_inside (v : List X) (b a : Aut X) :
    query (place v b) (place v a) = place v (query b a) := by
  rw [query,← place_turn,← place_commutator,query]

theorem query_idle {a b : Aut X} (q : Commute b a) : query b a = 1 := by
  have e : tilt a b = b := by rw [tilt,← q.eq,mul_inv_cancel_right]
  rw [query,e]
  simp [commutatorElement_def]

theorem query_deeper {b : Aut X} (x : Aut X) (h : act b z.val ≠ z.val) :
    query (place z.val x) b = 1 := by
  rw [query,turn_place]
  have e : z ≠ atRow b z := fun f => h (congrArg Subtype.val f.symm)
  have u := disjoint_commute (apart_row e) x (tilt (readSection b z.val) x)
  change Commute (place z.val x) (place (act b z.val) _) at u
  rw [commutatorElement_def,u.eq,mul_inv_cancel_right,mul_inv_cancel]

theorem query_shallow {b : Aut X} (x : Aut X)
    (h : act b z.val = z.val) (e : readSection b z.val = 1) :
    query b (place z.val x) = 1 := by
  apply query_idle
  have q : tilt b (place z.val x) = place z.val x := by rw [turn_place,h,e,one_tilt]
  exact mul_inv_eq_iff_eq_mul.mp q

variable [Finite X]

theorem depth_query (f : Fin r → K) (h : Long r g z)
    {i j : Fin r} (e : j < i) (p q : ℕ) (ne : p ≠ q) :
    query (place (path z.val p) (marker f g z))
      (place (path z.val q) (g ^ (tick i - tick j))) = 1 := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt lt)
    rw [path_add,path_next,List.append_assoc,place_append,place_append,query_inside]
    have u := layer_le (writes f g z)
    rw [query_shallow _ (show act (marker f g z) z.val = z.val from u _ z.property.le)
      (marker_zero f h),place_one]
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt gt)
    rw [path_add,path_next,List.append_assoc,place_append,place_append,query_inside]
    have m := move_small h (i := tick i - tick j) (Nat.sub_pos_of_lt (tick_mono e))
      (lt_of_le_of_lt (Nat.sub_le _ _) (tick_bound i))
    rw [query_deeper _ m,place_one]

theorem hit_query (f : Fin r → K) (h : Long r g z)
    {i j : Fin r} (e : j < i) (p : ℕ) :
    query (place (path z.val p) (marker f g z))
      (place (path z.val p) (g ^ (tick i - tick j))) =
    tilt (place (path z.val p) (g ^ tick i))
      (place (path z.val (p+1)) ⁅(f i).val,(f j).val⁆) := by
  rw [query_inside,query,marker_read f h e,place_turn,path_next,place_append]

variable {I : Type} {s : I → List X}

theorem patch_query (h : Antichain s) (b a : I → Aut X) :
    query (patch h b) (patch h a) = patch h (fun i => query (b i) (a i)) := by
  have e : (fun i => query (b i) (a i)) =
      b*(a*b*a⁻¹)*b⁻¹*(a*b*a⁻¹)⁻¹ := rfl
  rw [e,query,tilt,commutatorElement_def,map_mul,map_inv,map_mul,map_mul,map_inv,
      map_mul,map_mul,map_inv]

theorem row_query (w : Row X n) (b a : Aut X) :
    query (layer (fun _ : Row X n => b)) (place w.val a) = place w.val (query b a) := by
  rw [← patch_single Antichain.row w a,← patch_single Antichain.row w (query b a)]
  rw [show layer (fun _ : Row X n => b) = patch Antichain.row (fun _ => b) from rfl,
    patch_query]
  congr 1
  funext v
  dsimp only
  split <;> simp

end Branch
end RegularTree
end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.Branch.path_len
#print axioms PatternCharacters.RegularTree.Branch.path_add
#print axioms PatternCharacters.RegularTree.Branch.path_next
#print axioms PatternCharacters.RegularTree.Branch.query_id
#print axioms PatternCharacters.RegularTree.Branch.query_inside
#print axioms PatternCharacters.RegularTree.Branch.query_idle
#print axioms PatternCharacters.RegularTree.Branch.query_deeper
#print axioms PatternCharacters.RegularTree.Branch.query_shallow
#print axioms PatternCharacters.RegularTree.Branch.depth_query
#print axioms PatternCharacters.RegularTree.Branch.hit_query
#print axioms PatternCharacters.RegularTree.Branch.patch_query
#print axioms PatternCharacters.RegularTree.Branch.row_query
