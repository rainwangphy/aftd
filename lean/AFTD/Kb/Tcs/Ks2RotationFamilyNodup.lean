import AFTD.Prelude
import AFTD.Kb.Tcs.Ks2InstanceOuter
import AFTD.Kb.Tcs.Ks2InstanceVector
import AFTD.Kb.Tcs.Ks2LiftDistinctOuters
import AFTD.Kb.Tcs.Ks2TightDiagonalContraction

/-!
# ks2_rotation_family_nodup

Topic: np_completeness   Node: 3e140e9d3375

Provenance: helper lemma. Original two-copy rotation reduction for OP-2182, arXiv:2611.27740, Section 4. The proof uses the precise scaled-rational frame encoding.

For nonzero scaled Gaussian-rational vectors with coordinate lists of the common input dimension, the explicit integer-indexed rational rotation algorithm produces a list with no repeated outer product and no repeated vector. The index offsets begin at any integer K at least 3.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
def ks2_rotation_entry (k : ℕ) (b : Bool) (p : ℚ × List (ℚ × ℚ)) : ℚ × List (ℚ × ℚ) :=
  let scale := fun (r : ℚ) => p.2.map (fun z => (r*z.1,r*z.2))
  (p.1, scale (ks2_rotation_x k b) ++ scale (ks2_rotation_y k b))

def ks2_rotation_family {n : ℕ} (K : ℕ) (v : Fin n → ℚ × List (ℚ × ℚ)) :
    Fin (n+n) → ℚ × List (ℚ × ℚ) :=
  (Sum.elim (fun i : Fin n => ks2_rotation_entry (K+i.val) false (v i))
            (fun i : Fin n => ks2_rotation_entry (K+i.val) true (v i))) ∘ finSumFinEquiv.symm

theorem ks2_rotation_entry_correct (d k : ℕ) (b : Bool) (p : ℚ × List (ℚ × ℚ))
    (hp : p.2.length = d) (j : Fin d ⊕ Fin d) :
    ks2_instance_vector (d+d) (ks2_rotation_entry k b p) (finSumFinEquiv j) =
      ks2_rotated k b (ks2_instance_vector d p) j := by
  have hL (r : ℚ) : (p.2.map (fun z => (r*z.1,r*z.2))).length = d := by simpa using hp
  cases j with
  | inl j =>
    have hj : j.val < p.2.length := hp.symm ▸ j.isLt
    simp [ks2_instance_vector, ks2_rotation_entry, ks2_rotated, ks2_lift_coords,
      List.getElem?_append, List.getElem?_map, hp, j.isLt, hj]
    ring
  | inr j =>
    have hj : j.val < p.2.length := hp.symm ▸ j.isLt
    simp [ks2_instance_vector, ks2_rotation_entry, ks2_rotated, ks2_lift_coords,
      List.getElem?_append, List.getElem?_map, hp, j.isLt, hj, show ¬ d+j.val < d by omega]
    ring

def ks2_rotation_key {n : ℕ} (i : Fin (n+n)) : Fin n × Bool :=
  Sum.elim (fun j => (j,false)) (fun j => (j,true)) (finSumFinEquiv.symm i)

theorem ks2_rotation_family_correct {n d : ℕ} (K : ℕ) (p : Fin n → ℚ × List (ℚ × ℚ))
    (hp : ∀ i, (p i).2.length = d) (i : Fin (n+n)) (j : Fin d ⊕ Fin d) :
    ks2_instance_vector (d+d) (ks2_rotation_family K p i) (finSumFinEquiv j) =
      ks2_rotated (K+(ks2_rotation_key i).1.val) (ks2_rotation_key i).2
        (ks2_instance_vector d (p (ks2_rotation_key i).1)) j := by
  obtain ⟨l,rfl⟩ := finSumFinEquiv.surjective i
  cases l with
  | inl l => simpa only [ks2_rotation_family, Function.comp_apply, ks2_rotation_key, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] using
      ks2_rotation_entry_correct d (K+l.val) false (p l) (hp l) j
  | inr l => simpa only [ks2_rotation_family, Function.comp_apply, ks2_rotation_key, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] using
      ks2_rotation_entry_correct d (K+l.val) true (p l) (hp l) j

theorem ks2_rotation_family_outer {n d : ℕ} (K : ℕ) (p : Fin n → ℚ × List (ℚ × ℚ))
    (hp : ∀ i, (p i).2.length = d) (i : Fin (n+n)) :
    (ks2_instance_outer (d+d) (ks2_rotation_family K p i)).submatrix
      (finSumFinEquiv (m := d) (n := d)) finSumFinEquiv =
      ks2_vouter (ks2_rotated (K+(ks2_rotation_key i).1.val) (ks2_rotation_key i).2
        (ks2_instance_vector d (p (ks2_rotation_key i).1))) := by
  ext j l
  simp [Matrix.submatrix_apply, ks2_instance_outer, ks2_vouter, Matrix.vecMulVec_apply,
    ks2_rotation_family_correct K p hp]

theorem ks2_rotation_key_injective {n : ℕ} : Function.Injective (ks2_rotation_key (n := n)) := by
  intro x y hh
  obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨y,rfl⟩ := finSumFinEquiv.surjective y
  simp only [ks2_rotation_key, Equiv.symm_apply_apply] at hh
  apply finSumFinEquiv.injective.eq_iff.mpr
  cases x <;> cases y <;> simp_all

theorem ks2_rotation_family_nodup {n d : ℕ} (K : ℕ) (hK : 3 ≤ K)
    (p : Fin n → ℚ × List (ℚ × ℚ)) (hp : ∀ i, (p i).2.length = d)
    (hn : ∀ i, ks2_instance_vector d (p i) ≠ 0) :
    ((List.ofFn (ks2_rotation_family K p)).map (ks2_instance_outer (d+d))).Nodup ∧
    ((List.ofFn (ks2_rotation_family K p)).map (ks2_instance_vector (d+d))).Nodup := by
  have inj : Function.Injective (fun i => ks2_instance_outer (d+d) (ks2_rotation_family K p i)) := by
    intro i j hij
    have hh := congrArg (fun M : Matrix (Fin (d+d)) (Fin (d+d)) ℂ =>
      M.submatrix (finSumFinEquiv (m := d) (n := d)) finSumFinEquiv) hij
    simp only [ks2_rotation_family_outer K p hp] at hh
    apply ks2_rotation_key_injective
    apply ks2_lift_distinct_outers (fun l : Fin n => K+l.val)
      (by intro x y h; apply Fin.ext; exact Nat.add_left_cancel h) (fun _ => by omega) (fun l => ks2_instance_vector d (p l)) hn
    exact hh
  simp only [List.map_ofFn, List.nodup_ofFn]
  refine ⟨inj, ?_⟩
  intro i j hij
  apply inj
  exact congrArg ks2_vouter hij
