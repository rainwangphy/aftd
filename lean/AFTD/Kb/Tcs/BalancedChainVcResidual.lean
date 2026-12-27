import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainVcPartition

/-!
# balanced_chain_vc_residual

Topic: combinatorics   Node: de1a0570bc38

Provenance: helper lemma. OP-4444, bounded VC dimension route toward balanced_chain_quadratic. See the campaign blueprint and the interval construction in Theorem 12 of https://doi.org/10.4230/LIPIcs.CCC.2026.22.

For fixed VC dimension and all large n, every even-sized subset R admits a balanced signing with discrepancy at most n/h on all traces of the family, for any fixed positive h. For h zero only balance on R is required.
-/

open Finset

namespace ChainVCResidual

variable {n : ℕ}

lemma cell (A T W S : Finset (Fin n)) (ht : T ⊆ A) (hw : W ⊆ T)
    (half : W.card = T.card / 2) :
    (S ∩ T).card ≤ 2*(S ∩ W).card + 2*min (A ∩ S).card (A \ S).card + 1 ∧
    2*(S ∩ W).card ≤ (S ∩ T).card + 2*min (A ∩ S).card (A \ S).card := by
  have htS : (S ∩ T).card ≤ (A ∩ S).card := by
    rw [inter_comm A S]
    exact card_le_card (inter_subset_inter_left ht)
  have hwS : (S ∩ W).card ≤ (S ∩ T).card := card_le_card (inter_subset_inter_left hw)
  have smallT : (T \ S).card ≤ (A \ S).card := card_le_card (sdiff_subset_sdiff_left S ht)
  have smallW : (W \ S).card ≤ (A \ S).card :=
    card_le_card (sdiff_subset_sdiff_left S (hw.trans ht))
  have eT := card_inter_add_card_sdiff T S
  have eW := card_inter_add_card_sdiff W S
  rw [inter_comm T S] at eT
  rw [inter_comm W S] at eW
  rcases le_total (A ∩ S).card (A \ S).card with ha | ha
  · rw [min_eq_left ha]
    omega
  · rw [min_eq_right ha]
    omega

lemma totals (P : Finset (Finset (Fin n)))
    (sep : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (T : Finset (Fin n) → Finset (Fin n)) (sub : ∀ A, T A ⊆ A) :
    (∑ A ∈ P, (T A).card) = (P.biUnion T).card ∧
    ∀ S : Finset (Fin n), (∑ A ∈ P, (S ∩ T A).card) = (S ∩ P.biUnion T).card := by
  have hd : (P : Set (Finset (Fin n))).PairwiseDisjoint T := by
    intro A ha B hb ne
    exact (sep A ha B hb ne).mono (sub A) (sub B)
  refine ⟨(card_biUnion hd).symm, ?_⟩
  intro S
  have hi : (P : Set (Finset (Fin n))).PairwiseDisjoint (fun A => S ∩ T A) := by
    intro A ha B hb ne
    exact (sep A ha B hb ne).mono (inter_subset_right.trans (sub A))
      (inter_subset_right.trans (sub B))
  rw [inter_biUnion]
  exact (card_biUnion hi).symm

lemma extend_half (B R : Finset (Fin n)) (c : ℕ) (incl : B ⊆ R)
    (evenR : Even R.card) (lo : 2*B.card ≤ R.card) (hi : R.card ≤ 2*B.card + c) :
    ∃ Z ⊆ R, 2*Z.card = R.card ∧ ∀ S : Finset (Fin n),
      2*(S ∩ B).card ≤ 2*(S ∩ Z).card ∧ 2*(S ∩ Z).card ≤ 2*(S ∩ B).card + c := by
  obtain ⟨t, ht⟩ := evenR
  obtain ⟨Z, hz, zr, zc⟩ := exists_subsuperset_card_eq (n := t) incl (by omega) (by omega)
  refine ⟨Z, zr, by omega, ?_⟩
  intro S
  have hle : (S ∩ B).card ≤ (S ∩ Z).card := card_le_card (inter_subset_inter_left hz)
  have hd : ((S ∩ Z) \ (S ∩ B)).card ≤ (Z \ B).card := by
    apply card_le_card
    intro x hx
    obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
    obtain ⟨hs, hx⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨hx, fun hb => hn (mem_inter.mpr ⟨hs,hb⟩)⟩
  have eq := card_sdiff_add_card_eq_card (show S ∩ B ⊆ S ∩ Z from inter_subset_inter_left hz)
  have eq' := card_sdiff_add_card_eq_card hz
  omega

end ChainVCResidual

theorem balanced_chain_vc_residual (r h : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ F : Finset (Finset (Fin n)), F.vcDim ≤ r →
      ∀ R : Finset (Fin n), Even R.card → ∃ Z ⊆ R, 2*Z.card = R.card ∧ ∀ S ∈ F,
        h*(S ∩ R).card ≤ h*(2*(S ∩ Z).card)+n ∧
        h*(2*(S ∩ Z).card) ≤ h*(S ∩ R).card+n := by
  classical
  obtain ⟨M, _, part⟩ := balanced_chain_vc_partition r (4*h)
  refine ⟨2*h*M, ?_⟩
  intro n hn F hr R he
  obtain ⟨P, size, cover, sep, cost⟩ := part n F hr
  let T := fun A : Finset (Fin n) => A ∩ R
  have ts : ∀ A, T A ⊆ A := fun _ => inter_subset_left
  have unionT : P.biUnion T = R := by
    change P.biUnion (fun A => id A ∩ R) = R
    rw [← biUnion_inter, cover, univ_inter]
  have pick : ∀ A : Finset (Fin n), ∃ W ⊆ T A, W.card = (T A).card / 2 := by
    intro A
    exact exists_subset_card_eq (Nat.div_le_self _ _)
  choose W ws wc using pick
  let B := P.biUnion W
  have incl : B ⊆ R := by
    intro x hx
    obtain ⟨A, _, hx⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp (ws A hx)).2
  obtain ⟨tsum, ttrace⟩ := ChainVCResidual.totals P sep T ts
  obtain ⟨bsum, btrace⟩ := ChainVCResidual.totals P sep W (fun A => (ws A).trans (ts A))
  rw [unionT] at tsum
  change (∑ A ∈ P, (W A).card) = B.card at bsum
  have lo : 2*B.card ≤ R.card := by
    rw [← bsum, ← tsum, mul_sum]
    refine sum_le_sum ?_
    intro A _
    have := wc A
    omega
  have hi : R.card ≤ 2*B.card + P.card := by
    calc
      _ = ∑ A ∈ P, (T A).card := tsum.symm
      _ ≤ ∑ A ∈ P, (2*(W A).card + 1) := by
        refine sum_le_sum ?_
        intro A _
        have := wc A
        omega
      _ = _ := by rw [sum_add_distrib, ← mul_sum, bsum, sum_const, nsmul_eq_mul,
        Nat.cast_id, mul_one]
  obtain ⟨Z, zr, zc, amend⟩ := ChainVCResidual.extend_half B R P.card incl he lo hi
  refine ⟨Z, zr, zc, ?_⟩
  intro S hS
  let d := ∑ A ∈ P, min (A ∩ S).card (A \ S).card
  have terr := ttrace S
  rw [unionT] at terr
  have berr : (∑ A ∈ P, (S ∩ W A).card) = (S ∩ B).card := btrace S
  have pt := fun A => ChainVCResidual.cell A (T A) (W A) S (ts A) (ws A) (wc A)
  have lower : (S ∩ R).card ≤ 2*(S ∩ B).card + 2*d + P.card := by
    calc
      _ = ∑ A ∈ P, (S ∩ T A).card := terr.symm
      _ ≤ ∑ A ∈ P, (2*(S ∩ W A).card + 2*min (A ∩ S).card (A \ S).card + 1) :=
        sum_le_sum (fun A _ => (pt A).1)
      _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, berr, sum_const,
          nsmul_eq_mul, Nat.cast_id, mul_one]
  have upper : 2*(S ∩ B).card ≤ (S ∩ R).card + 2*d := by
    calc
      _ = ∑ A ∈ P, 2*(S ∩ W A).card := by rw [← mul_sum, berr]
      _ ≤ ∑ A ∈ P, ((S ∩ T A).card + 2*min (A ∩ S).card (A \ S).card) :=
        sum_le_sum (fun A _ => (pt A).2)
      _ = _ := by rw [sum_add_distrib, ← mul_sum, terr]
  have pay : h*(2*d + P.card) ≤ n := by
    have e : 4*h*d ≤ n := cost S hS
    have b := (Nat.mul_le_mul_left (2*h) size).trans hn
    have iden : 2*(h*(2*d + P.card)) = 4*h*d + 2*h*P.card := by ring
    omega
  obtain ⟨az, za⟩ := amend S
  constructor
  · have l : (S ∩ R).card ≤ 2*(S ∩ Z).card + (2*d + P.card) := by omega
    exact (Nat.mul_le_mul_left h l).trans (by rw [mul_add]; exact Nat.add_le_add_left pay _)
  · have u : 2*(S ∩ Z).card ≤ (S ∩ R).card + (2*d + P.card) := by omega
    exact (Nat.mul_le_mul_left h u).trans (by rw [mul_add]; exact Nat.add_le_add_left pay _)
