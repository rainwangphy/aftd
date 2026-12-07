import AFTD.Prelude
import AFTD.Kb.Tcs.C

/-!
# op1056_carry_compression_preserves_separation

Topic: combinatorics   Node: 92f82ead901a

Provenance: helper lemma. OP-1056, well-covered powers of Cartesian products, https://arxiv.org/html/2611.03956 §5.2.

Let there be j information coordinates with alphabet sizes a(i)≤d for d>0, a checksum modulo m given by the sum of the information symbols, and s further checks f(k,x) taking natural-number values. Suppose no two distinct words agree in j or more of these j+s+1 positions. Replace the checksum modulus m by d, and append to every check k the quotient of the digit sum by d reduced modulo k+2, with k indexed from zero. No two distinct encoded words then agree in j or more positions.
-/

namespace WCPCarry
private theorem short (m u v : ℕ) (hm : 0 < m) (eq : u%m=v%m) (L : v < u+m) (U : u < v+m) : u=v := by
  obtain ⟨k,hk⟩ := Nat.modEq_iff_dvd.mp (show v ≡ u [MOD m] from eq.symm)
  have pos : (0:ℤ) < m := by exact_mod_cast hm
  have Lz : (v:ℤ) < u+m := by exact_mod_cast L
  have Uz : (u:ℤ) < v+m := by exact_mod_cast U
  have l : -1 < k := (mul_lt_mul_iff_right₀ pos).mp (by push_cast at *; linarith)
  have r : k < 1 := (mul_lt_mul_iff_right₀ pos).mp (by push_cast at *; linarith)
  have z : k=0 := by omega
  rw [z,mul_zero] at hk; omega

private theorem near {j : ℕ} (d K : ℕ) (x y : Fin j → ℕ)
    (hd : 0 < d) (hK : 0 < K) (h : hammingDist x y ≤ K) (hx : ∀ i,x i < d) :
    (∑ i,x i) < (∑ i,y i) + d*K := by
  classical
  let D := Finset.univ.filter (fun i => x i ≠ y i)
  have H : D.card ≤ K := h
  have out : ∑ i∈Dᶜ,x i = ∑ i∈Dᶜ,y i := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    simpa [D] using hi
  have B : ∑ i∈D,x i ≤ D.card*(d-1) := by
    calc ∑ i∈D,x i ≤ ∑ _i∈D,(d-1) := Finset.sum_le_sum (fun i _ => by have := hx i; omega)
         _ = D.card*(d-1) := by simp
  have a := Finset.sum_add_sum_compl D x
  have b := Finset.sum_add_sum_compl D y
  have w := Nat.mul_le_mul_right (d-1) H
  have z : K*(d-1) < d*K := by
    rw [Nat.mul_comm d K]; exact Nat.mul_lt_mul_of_pos_left (by omega) hK
  omega
end WCPCarry

private theorem op1056_carry_tags_recover_checksum {j s : ℕ} (d : ℕ) (hd : 0 < d)
    (x y : Fin j → ℕ) (hx : ∀ i,x i < d) (hy : ∀ i,y i < d) (T : Finset (Fin s))
    (h : hammingDist x y ≤ T.card+1)
    (first : (∑ i,x i)%d=(∑ i,y i)%d)
    (tags : ∀ k∈T,((∑ i,x i)/d)%(k.val+2)=((∑ i,y i)/d)%(k.val+2)) :
    ∑ i,x i=∑ i,y i := by
  classical
  let X := ∑ i,x i
  let Y := ∑ i,y i
  have choose : ∃ K : ℕ, T.card+1 ≤ K ∧ (X/d)%K=(Y/d)%K := by
    by_cases ne : T.Nonempty
    · let m := T.max' ne
      have small : T.card ≤ m.val+1 := by
        have sub : T ⊆ Finset.Iic m := by
          intro i hi; exact Finset.mem_Iic.mpr (Finset.le_max' _ _ hi)
        simpa using Finset.card_le_card sub
      exact ⟨m.val+2,by omega,tags m (Finset.max'_mem _ _)⟩
    · exact ⟨1,by simp [Finset.not_nonempty_iff_eq_empty.mp ne],(Nat.mod_one _).trans (Nat.mod_one _).symm⟩
  obtain ⟨K,hK,t⟩ := choose
  have l : X < Y+d*K := WCPCarry.near d K x y hd (by omega) (h.trans hK) hx
  have u : Y < X+d*K := WCPCarry.near d K y x hd (by omega) (by rw [hammingDist_comm]; exact h.trans hK) hy
  change X%d=Y%d at first
  have a := Nat.mod_add_div X d
  have b := Nat.mod_add_div Y d
  have L : X/d < Y/d+K := by
    by_contra! bad
    have c := Nat.mul_le_mul_left d bad
    rw [Nat.mul_add] at c; omega
  have U : Y/d < X/d+K := by
    by_contra! bad
    have c := Nat.mul_le_mul_left d bad
    rw [Nat.mul_add] at c; omega
  have e := WCPCarry.short K (X/d) (Y/d) (by omega) t U L
  rw [e] at a
  change X=Y; omega

theorem op1056_carry_compression_preserves_separation {j s : ℕ} (d m : ℕ) (hd : 0 < d)
    (a : Fin j → ℕ) (ha : ∀ i,a i ≤ d) (f : Fin s → ((i : Fin j) → Fin (a i)) → ℕ)
    (template : ∀ x y, x ≠ y →
      (Finset.univ.filter (fun i => x i=y i)).card +
      (Finset.univ.filter (fun k => f k x=f k y)).card +
      (if (∑ i,(x i).val)%m=(∑ i,(y i).val)%m then 1 else 0) < j) :
    ∀ x y, x ≠ y →
      (Finset.univ.filter (fun i => x i=y i)).card +
      (Finset.univ.filter (fun k => f k x=f k y ∧
        ((∑ i,(x i).val)/d)%(k.val+2)=((∑ i,(y i).val)/d)%(k.val+2))).card +
      (if (∑ i,(x i).val)%d=(∑ i,(y i).val)%d then 1 else 0) < j := by
  classical
  intro x y ne
  have H := template x y ne
  let T := Finset.univ.filter (fun k => f k x=f k y ∧
    ((∑ i,(x i).val)/d)%(k.val+2)=((∑ i,(y i).val)/d)%(k.val+2))
  have sub : T.card ≤ (Finset.univ.filter (fun k => f k x=f k y)).card :=
    Finset.card_le_card (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2.1⟩)
  change _ + T.card + _ < j
  by_cases first : (∑ i,(x i).val)%d=(∑ i,(y i).val)%d
  · rw [if_pos first]
    by_contra! high
    have count := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin j))) (fun i => x i=y i)
    simp only [Finset.card_univ,Fintype.card_fin] at count
    have dist : hammingDist (fun i => (x i).val) (fun i => (y i).val) ≤ T.card+1 := by
      have eq : hammingDist (fun i => (x i).val) (fun i => (y i).val) =
          (Finset.univ.filter (fun i => ¬x i=y i)).card := by simp [hammingDist,Fin.ext_iff]
      rw [eq]; omega
    have sums := op1056_carry_tags_recover_checksum d hd (fun i => (x i).val) (fun i => (y i).val)
      (fun i => (x i).isLt.trans_le (ha i)) (fun i => (y i).isLt.trans_le (ha i)) T dist first
      (fun k hk => (Finset.mem_filter.mp hk).2.2)
    rw [if_pos (congrArg (fun z : ℕ => z%m) sums)] at H
    omega
  · rw [if_neg first]
    split at H <;> omega
