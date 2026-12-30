import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.EjrTwoHitFullCore

/-!
# ejr_overlapping_cover_pair

Topic: social_choice   Node: 3efc2e647750

Provenance: original. Related work: IN-3440, OP-22. Approval rankings, arXiv:2007.01795 §7.1 Q2. Compare arXiv:2302.01989 Propositions 7–8, arXiv:2612.35194 pages 2–3, ejr_two_level_block_pair and ejr_ranking_four_sizes. A different sufficient condition permitting intersecting supports and arbitrary early demands. Even triangles of pairs of voter types admit this cover when no disjoint family partitions them, as in 92793 and 92820.

Consider an approval profile with n positive voters and m candidates, and integers 0<a≤b≤m and s with b<sa≤2b. Suppose a list H of k voter sets, with repetitions allowed, consists of s-cohesive groups at b. Every voter belongs to at most s−2 entries. For each positive r with ra>b and each r-cohesive group G at b, require r≤s and every voter of G to belong to exactly s−2 entries of H. Then there is an EJR committee of size a contained in an EJR committee of size b.
-/

open Finset
namespace EJRMultiCover
variable {n m a b s : ℕ}
private lemma degrees {k : ℕ} (H : Fin k → Finset (Fin n)) :
    (∑ i : Fin n, (univ.filter fun j => i ∈ H j).card) = ∑ j, (H j).card := by
  have e (i : Fin n) : (univ.filter fun j => i ∈ H j).card =
      ∑ j, if i ∈ H j then 1 else 0 := by rw [← sum_filter]; simp
  simp_rw [e]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_filter]
  simp

private lemma account {k : ℕ} (H : Fin k → Finset (Fin n)) (d : Fin n → ℕ)
    (good : ∀ j, s*n ≤ (H j).card*b)
    (counts : ∀ i, d i = (univ.filter fun j => i ∈ H j).card)
    (upper : ∀ i, d i ≤ s) :
    k*n*s + (∑ i, (s - d i)*b) ≤ (univ : Finset (Fin n)).card*b*s := by
  have price : k*n*s ≤ ∑ i, d i*b := by
    have lower := sum_le_sum (s := univ) (fun j _ => good j)
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← sum_mul] at lower
    rw [← sum_mul]
    simp_rw [counts]
    rw [degrees]
    apply le_trans _ lower
    exact le_of_eq (by ring)
  refine le_trans (Nat.add_le_add_right price _) ?_
  rw [← sum_add_distrib]
  have e (i : Fin n) : d i*b + (s-d i)*b = s*b := by
    rw [← add_mul, Nat.add_sub_of_le (upper i)]
  simp_rw [e]
  rw [sum_const,smul_eq_mul]
  exact le_of_eq (by ring)

end EJRMultiCover

theorem ejr_overlapping_cover_pair {n m a b s k : ℕ} (A : Fin n → Finset (Fin m))
    (hn : 0 < n) (ha : 0 < a) (ab : a ≤ b) (bm : b ≤ m)
    (big : b < s*a) (small : s*a ≤ 2*b)
    (H : Fin k → Finset (Fin n))
    (good : ∀ j, is_ejr_cohesive_group A b s (H j))
    (upper : ∀ i, (univ.filter fun j => i ∈ H j).card + 2 ≤ s)
    (cover : ∀ r, b < r*a → ∀ G, is_ejr_cohesive_group A b r G →
      r ≤ s ∧ ∀ i ∈ G, (univ.filter fun j => i ∈ H j).card + 2 = s) :
    ∃ U V : Finset (Fin m), U ⊆ V ∧ is_ejr_committee A a U ∧ is_ejr_committee A b V := by
  classical
  let d (i : Fin n) := (univ.filter fun j => i ∈ H j).card
  let p (i : Fin n) := (s-d i)*b
  have count (i : Fin n) : d i + 2 ≤ s := upper i
  have pos : 0 < s := Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le b) big)
  have bill : ∀ i ∈ (univ : Finset (Fin n)), a*s ≤ p i ∧ b*s ≤ p i + d i*a*s := by
    intro i _
    have up := count i
    constructor
    · have z := Nat.mul_le_mul_right b (show 2 ≤ s - d i by omega)
      rw [mul_comm a]
      exact small.trans z
    unfold p
    have h := Nat.mul_le_mul_left (d i) big.le
    rw [mul_comm s a,← mul_assoc] at h
    rw [Nat.sub_mul,mul_comm b s]
    omega
  have budget := EJRMultiCover.account H d (fun j => (good j).1) (fun _ => rfl)
    (fun i => by have := count i; omega)
  have condition : ∀ r, b < r*a → ∀ G ⊆ (univ : Finset (Fin n)), is_ejr_cohesive_group A b r G →
      (∃ i ∈ G, r ≤ d i) ∨
      (∃ T ⊆ G, n ≤ T.card*a ∧ ∀ i ∈ T, r ≤ d i + 1) ∨
      (∃ T ⊆ G, n ≤ T.card*a ∧ 2*n*s ≤ ∑ i ∈ T, p i ∧ ∀ i ∈ T, r ≤ d i + 2) := by
    intro r hr G _ cg
    have mass : n ≤ G.card*a := by
      have h := Nat.mul_le_mul_right a cg.1
      have z := Nat.mul_le_mul_left n hr.le
      apply Nat.le_of_mul_le_mul_right _ (ha.trans_le ab)
      calc
        n*b ≤ n*(r*a) := z
        _ = r*n*a := by ring
        _ ≤ G.card*b*a := h
        _ = G.card*a*b := by ring
    obtain ⟨rs,all⟩ := cover r hr G cg
    have reg (i) (hi : i ∈ G) : d i + 2 = s := all i hi
    right
    rcases lt_or_eq_of_le rs with h|rfl
    · exact Or.inl ⟨G,Subset.rfl,mass,fun i hi => by have := reg i hi; omega⟩
    right
    refine ⟨G,Subset.rfl,mass,?_,fun i hi => (reg i hi).ge⟩
    have each (i) (hi : i ∈ G) : 2*b ≤ p i := by
      apply Nat.mul_le_mul_right
      have := reg i hi
      omega
    refine le_trans ?_ (sum_le_sum each)
    rw [sum_const,smul_eq_mul]
    calc
      _ = 2*(r*n) := by ring
      _ ≤ 2*(G.card*b) := Nat.mul_le_mul_left 2 cg.1
      _ = _ := by ring
  obtain ⟨E,F,ef,early,late,one,two⟩ := ejr_two_hit_full_core A hn ha ab pos univ H d p
    (fun _ _ => le_rfl) (fun j i _ _ => (count i).trans (good j).2)
    bill budget condition
  simp only [card_univ,Fintype.card_fin] at early late
  rw [mul_comm n a] at early
  rw [mul_comm n b] at late
  obtain ⟨V,fv,_,vc⟩ := exists_subsuperset_card_eq (subset_univ F)
    (Nat.le_of_mul_le_mul_right late hn) (by simpa using bm)
  obtain ⟨U,eu,uv,uc⟩ := exists_subsuperset_card_eq (ef.trans fv)
    (Nat.le_of_mul_le_mul_right early hn) (by omega)
  refine ⟨U,V,uv,⟨uc,?_⟩,⟨vc,?_⟩⟩
  · intro r hr G cg
    obtain ⟨i,h,ok⟩ := one r hr G (subset_univ G) cg
    exact ⟨i,h,ok.trans (card_le_card (inter_subset_inter_left eu))⟩
  · intro r hr G cg
    obtain ⟨i,h,ok⟩ := two r hr G (subset_univ G) cg
    exact ⟨i,h,ok.trans (card_le_card (inter_subset_inter_left fv))⟩
