import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive

/-!
# ejr_grid_no_promo

Topic: social_choice   Node: 1281cdb6539d

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Q2. Limit of surplus induction for the prepaid test, experiment 94871. This does not refute unrestricted feasibility.

No nonempty promotion set is affordable if every demand is a union of a row of fewer than a quota of voters and a column contained in the seeds.
-/

open Finset EJRPrepaid

theorem ejr_grid_no_promo {n a : ℕ} {S D : Finset (Fin n)}
    {X Y F P : Finset (Finset (Fin n))}
    (small : ∀ B ∈ X, a * B.card < n)
    (seeds : ∀ C ∈ Y, C ⊆ D)
    (splitF : ∀ G ∈ F, ∃ B ∈ X, ∃ C ∈ Y, G = B ∪ C)
    (sub : P ⊆ F) (ok : afford S D a P) : P = ∅ := by
  by_contra bad
  have low (G) (g : G ∈ P) : (G \ D).card * a < n := by
    obtain ⟨B, bx, C, cy, rfl⟩ := splitF G (sub g)
    have cover : (B ∪ C) \ D ⊆ B := by
      intro i hi
      obtain ⟨iu, idm⟩ := mem_sdiff.mp hi
      exact (mem_union.mp iu).resolve_right (fun ic => idm (seeds C cy ic))
    exact (Nat.mul_le_mul_right a (card_le_card cover)).trans_lt
      (by rw [mul_comm]; exact small B bx)
  have cover : (S \ D) ∩ P.biUnion id ⊆ P.biUnion (fun G => G \ D) := by
    intro i hi
    obtain ⟨isf, iu⟩ := mem_inter.mp hi
    obtain ⟨G, g, ig⟩ := mem_biUnion.mp iu
    exact mem_biUnion.mpr ⟨G, g, mem_sdiff.mpr ⟨ig, (mem_sdiff.mp isf).2⟩⟩
  have short : ((S \ D) ∩ P.biUnion id).card * a < P.card * n := by
    calc
      _ ≤ (P.biUnion (fun G => G \ D)).card * a :=
        Nat.mul_le_mul_right a (card_le_card cover)
      _ ≤ (∑ G ∈ P, (G \ D).card) * a := by
        apply Nat.mul_le_mul_right
        apply card_biUnion_le
      _ = ∑ G ∈ P, (G \ D).card * a := by rw [sum_mul]
      _ < ∑ _G ∈ P, n := by
        obtain ⟨G, g⟩ := nonempty_iff_ne_empty.mpr bad
        exact sum_lt_sum (fun H h => (low H h).le) ⟨G, g, low G g⟩
      _ = P.card * n := by rw [sum_const, smul_eq_mul]
  unfold afford rest at ok
  rw [← card_sdiff_add_card_inter (S \ D) (P.biUnion id), add_mul] at ok
  omega
