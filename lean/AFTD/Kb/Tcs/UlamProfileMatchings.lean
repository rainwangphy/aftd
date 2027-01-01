import AFTD.Prelude
import AFTD.Kb.Tcs.UlamProfileRedistribution
import AFTD.Kb.Tcs.MatroidHiddenDenseBipartitePerfectMatching

/-!
# ulam_profile_matchings

Topic: combinatorics   Node: 988322e0c3b5

Provenance: helper lemma. IN-3890, OP-4544. Uniform sparse implication for ulam_growing_anticode. See state/campaigns/ulam_anticode_conjecture/redistribution.md and arXiv:2403.02276 Conjecture 1.

Suppose the input and output colorings of N cells each have at most m cells of any one natural color, m is positive and 3(12+K)m≤N. Given four permutations of the input there are K bijections to the output. For each cell their output colors are distinct and differ by more than one from all four permuted input colors. Within each output color each bijection is decreasing.
-/

set_option maxHeartbeats 1200000
namespace USolid
open Finset

private lemma hall_band {N m k : ℕ} (b : ℕ)
    (Z : Fin N → ℕ) (cap : ∀ c, (univ.filter fun i => Z i = c).card ≤ m)
    (P : Fin k → Equiv.Perm (Fin N)) (h : Fin k → ℕ) :
    (univ.biUnion fun a => univ.filter fun i =>
      Z (P a i) ≤ h a + b ∧ h a ≤ Z (P a i) + b).card ≤ k*((2*b+1)*m) := by
  let W := fun a => univ.filter fun i =>
    Z (P a i) ≤ h a + b ∧ h a ≤ Z (P a i) + b
  have one (a : Fin k) : (W a).card ≤ (2*b+1)*m := by
    let T := fun d : ℕ => univ.filter fun i => Z (P a i) = h a + d - b
    have small (d : ℕ) : (T d).card ≤ m :=
      le_trans (card_equiv (P a) (s := T d) (t := univ.filter fun i => Z i = h a + d - b)
        (fun _ => by simp only [T,mem_filter,mem_univ])).le (cap _)
    have sub : W a ⊆ (range (2*b+1)).biUnion T := by
      intro i hi
      obtain ⟨_,l,r⟩ := mem_filter.mp hi
      exact mem_biUnion.mpr ⟨Z (P a i)+b-h a,mem_range.mpr (by omega),
        mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
    calc
      _ ≤ ∑ d ∈ range (2*b+1), (T d).card := (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ _d ∈ range (2*b+1), m := sum_le_sum fun d _ => small d
      _ = _ := by rw [sum_const,card_range,smul_eq_mul]
  calc
    _ ≤ ∑ a, (W a).card := card_biUnion_le
    _ ≤ ∑ _a : Fin k, (2*b+1)*m := sum_le_sum fun a _ => one a
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

private lemma hall_room {N m K : ℕ}
    (X Y : Fin N → ℕ) (capX : ∀ c, (univ.filter fun i => X i = c).card ≤ m)
    (capY : ∀ c, (univ.filter fun i => Y i = c).card ≤ m)
    (P : Fin 4 → Equiv.Perm (Fin N)) (h : Fin 4 → ℕ)
    (Q : Fin K → Equiv.Perm (Fin N)) (w : Fin K → ℕ)
    (R : Fin N → Prop) [DecidablePred R]
    (ok : ∀ i, (∀ a, h a + 1 < X (P a i) ∨ X (P a i) + 1 < h a) →
      (∀ j, w j ≠ Y (Q j i)) → R i) :
    N - (12+K)*m ≤ (univ.filter R).card := by
  let bad := univ.biUnion fun a => univ.filter fun i =>
    X (P a i) ≤ h a + 1 ∧ h a ≤ X (P a i) + 1
  let old := univ.biUnion fun j => univ.filter fun i =>
    Y (Q j i) ≤ w j + 0 ∧ w j ≤ Y (Q j i) + 0
  have cost : (bad ∪ old).card ≤ (12+K)*m := calc
    _ ≤ bad.card + old.card := card_union_le _ _
    _ ≤ 4*((2*1+1)*m) + K*((2*0+1)*m) :=
      Nat.add_le_add (hall_band 1 X capX P h) (hall_band 0 Y capY Q w)
    _ = _ := by ring
  have sub : univ \ (bad ∪ old) ⊆ univ.filter R := by
    intro i hi
    have no := (mem_sdiff.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _,ok i ?_ ?_⟩
    · intro a
      by_contra! near
      exact no (mem_union_left _ (mem_biUnion.mpr
        ⟨a,mem_univ _,mem_filter.mpr ⟨mem_univ _,near⟩⟩))
    · intro j eq
      exact no (mem_union_right _ (mem_biUnion.mpr
        ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,eq.ge,eq.le⟩⟩))
  have le := card_le_card sub
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at le
  omega

end USolid

open Finset USolid

theorem ulam_profile_matchings {N m K : ℕ} (mp : 0 < m) (size : 3*(12+K)*m ≤ N)
    (X Y : Fin N → ℕ) (capX : ∀ c, (univ.filter fun i => X i = c).card ≤ m)
    (capY : ∀ c, (univ.filter fun i => Y i = c).card ≤ m)
    (A : Fin 4 → Equiv.Perm (Fin N)) :
    ∃ g : Fin K → Equiv.Perm (Fin N),
      (∀ j i a, X (A a i) + 1 < Y (g j i) ∨ Y (g j i) + 1 < X (A a i)) ∧
      (∀ i, Function.Injective fun j => Y (g j i)) ∧
      (∀ j i i', i < i' → Y (g j i) = Y (g j i') → g j i' < g j i) := by
  classical
  induction K with
  | zero =>
    exact ⟨Fin.elim0, fun j => Fin.elim0 j, fun _ j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | succ K ih =>
    have prev : 3*(12+K)*m ≤ N :=
      le_trans (Nat.mul_le_mul_right m (by omega : 3*(12+K) ≤ 3*(12+(K+1)))) size
    obtain ⟨g,far,diff,rev⟩ := ih prev
    let R := fun i y : Fin N =>
      (∀ a, X (A a i) + 1 < Y y ∨ Y y + 1 < X (A a i)) ∧
      (∀ j, Y (g j i) ≠ Y y)
    have rows (i : Fin N) : N - (12+K)*m ≤ (univ.filter (R i)).card :=
      USolid.hall_room Y Y capY capY (fun _ => Equiv.refl _) (fun a => X (A a i))
        (fun _ => Equiv.refl _) (fun j => Y (g j i)) (R i) (fun _ a b => ⟨a,b⟩)
    have cols (y : Fin N) : N - (12+K)*m ≤ (univ.filter fun i => R i y).card :=
      USolid.hall_room X Y capX capY A (fun _ => Y y) g (fun _ => Y y) (fun i => R i y)
        (fun _ a b => ⟨fun z => (a z).symm, fun j => (b j).symm⟩)
    have small : 2*((12+K)*m) ≤ N := by
      rw [Nat.mul_assoc] at prev
      omega
    obtain ⟨q,hq⟩ := matroid_hidden_dense_bipartite_perfect_matching N _ small R rows cols
    obtain ⟨p,hp,order⟩ := reverse_parts (fun i => Y (q i)) Y
      (fun _ => card_equiv q (fun i => by simp only [mem_filter,mem_univ]))
    have fresh (i : Fin N) : R i (p i) := by
      unfold R
      rw [hp i]
      exact hq i
    let G : Fin (K+1) → Equiv.Perm (Fin N) := Fin.cons p g
    have gz : G 0 = p := by simp [G]
    have gs (j : Fin K) : G j.succ = g j := by simp [G]
    refine ⟨G,?_,?_,?_⟩
    · intro j i
      cases j using Fin.cases with
      | zero => rw [gz]; exact (fresh i).1
      | succ j => rw [gs]; exact far j i
    · intro i j k e
      change Y (G j i) = Y (G k i) at e
      cases j using Fin.cases <;> cases k using Fin.cases
      · rfl
      · rw [gz,gs] at e
        exact ((fresh i).2 _ e.symm).elim
      · rw [gs,gz] at e
        exact ((fresh i).2 _ e).elim
      · rw [gs,gs] at e
        exact congrArg Fin.succ (diff i e)
    intro j i i' hi
    cases j using Fin.cases with
    | zero =>
      rw [gz,hp i,hp i']
      exact order i i' hi
    | succ j =>
      rw [gs]
      exact rev j i i' hi
