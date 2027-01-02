import AFTD.Prelude
import AFTD.Kb.Tcs.UlamPeelExpansion
import AFTD.Kb.Tcs.UlamProjectedExpansion
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamPeelColors
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamRelabelingAnticode

/-!
# ulam_omitted_gap_replacement

Topic: combinatorics   Node: 7f50862c9a79

Provenance: original. Related work: IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Use the gap matching of ulam_anchor_gap_coupling and the count of ulam_projected_expansion. See state/campaigns/ulam_anticode_conjecture/peel-4048.md

Let F be a family of permutations with common subsequences of length t≥3 in pairs, C a set of c≥t labels, X a disjoint set of at least 2c!(c+1) labels and w an order. For each order of C in F sharing fewer than t labels with w there, suppose some gap is unoccupied by X in every row with that order. Then filling the entire cylinder of w on C and deleting exactly the old rows sharing fewer than t labels with w on C preserves the pairwise requirement, and adds at least twice as many rows as it deletes.
-/

set_option maxHeartbeats 1400000
open Finset UBound UPeel

-- IN-4048, OP-4544. See state/campaigns/ulam_anticode_conjecture/peel-4048.md.

theorem ulam_omitted_gap_replacement {n t : ℕ} (ht : 3 ≤ t) (w : Word n)
    (C X : Pool n) (tc : t ≤ C.card) (dis : Disjoint C X)
    (many : 2 * C.card.factorial * (C.card+1) ≤ X.card)
    (F : Fam n) (ha : Anti F (n-t))
    (sparse : ∀ p ∈ F, ¬ meet p w C t → ∃ i ≤ C.card,
      ∀ a ∈ F, ¬ meet a w C t → Same a p C → ∀ x ∈ X, rk a C x ≠ i) :
    ∃ H : Fam n, Anti H (n-t) ∧ cylinder w (univ \ C) ⊆ H ∧
      H \ F = cylinder w (univ \ C) \ F ∧ 2 * (F \ H).card ≤ (H \ F).card ∧
      ∀ a ∈ F, (a ∈ H ↔ meet a w C t) := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, t = d+1 := ⟨t-1, by omega⟩
  let P := cylinder w (univ \ C)
  let H := (F.filter (fun a => meet a w C (d+1))) ∪ P
  have pure (a : Word n) : a ∈ P ↔ Same a w C := by
    unfold P
    rw [mem_cylinder, Finset.sdiff_sdiff_eq_self (subset_univ C)]
  have ph : P ⊆ H := subset_union_right
  have retain (a : Word n) (af : a ∈ F) (m : meet a w C (d+1)) : a ∈ H :=
    mem_union_left _ (mem_filter.mpr ⟨af, m⟩)
  have accept (a : Word n) (ah : a ∈ H) : meet a w C (d+1) := by
    rcases mem_union.mp ah with h | h
    · exact (mem_filter.mp h).2
    · exact ⟨C, Subset.refl C, tc, (pure a).mp h⟩
  have old (a : Word n) (ah : a ∈ H) (ap : a ∉ P) : a ∈ F :=
    (mem_filter.mp ((mem_union.mp ah).resolve_right ap)).1
  have add : H \ F = P \ F := by
    ext a
    rw [mem_sdiff, mem_sdiff]
    exact ⟨fun h => ⟨Classical.byContradiction fun ap => h.2 (old a h.1 ap), h.2⟩,
      fun h => ⟨ph h.1, h.2⟩⟩
  have long {a b : Word n} {S : Pool n} (sz : d+1 ≤ S.card) (same : Same a b S) :
      n - (n - (d+1)) ≤ ulam_lcs n a b := by
    have cnt : S.card ≤ ulam_lcs n a b := by
      unfold ulam_lcs
      exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ _, same⟩)
    omega
  have anti : Anti H (n-(d+1)) := by
    intro a ah b bh
    by_cases ap : a ∈ P
    · obtain ⟨S, sub, sz, agree⟩ := accept b bh
      exact long sz ((((pure a).mp ap).mono sub).trans agree.symm)
    by_cases bp : b ∈ P
    · obtain ⟨S, sub, sz, agree⟩ := accept a ah
      exact long sz (agree.trans (((pure b).mp bp).mono sub).symm)
    exact ha a (old a ah ap) b (old b bh bp)
  -- Restrict the comparison family to the old pure rows and the rows being removed.
  let V := (F ∩ P) ∪ (F \ H)
  have vf : V ⊆ F := union_subset inter_subset_left sdiff_subset
  have rem : V \ P = F \ H := by
    ext a
    rw [mem_sdiff]
    constructor
    · rintro ⟨av, ap⟩
      exact (mem_union.mp av).resolve_left (fun h => ap (mem_inter.mp h).2)
    · intro ar
      exact ⟨mem_union_right _ ar, fun ap => (mem_sdiff.mp ar).2 (ph ap)⟩
  have missing : P \ V = P \ F := by
    ext a
    rw [mem_sdiff, mem_sdiff]
    exact ⟨fun h => ⟨h.1, fun af => h.2 (mem_union_left _ (mem_inter.mpr ⟨af, h.1⟩))⟩,
      fun h => ⟨h.1, fun av => h.2 (vf av)⟩⟩
  have va : Anti V (n-(d+1)) := fun a av b bv => ha a (vf av) b (vf bv)
  have closed : ∀ b ∈ P, ∀ c : Word n, Same c b (C ∪ X) → c ∈ P := by
    intro b bp c cb
    exact (pure c).mpr ((cb.mono subset_union_left).trans ((pure b).mp bp))
  have tq : d+1 ≤ (C ∪ X).card := tc.trans (card_le_card subset_union_left)
  have pay : 2 * (V \ P).card ≤ 1 * (P \ V).card := by
    apply ulam_projected_expansion (A := 2) (B := 1) ht (C ∪ X) tq V P va closed
    intro G sub
    rw [rem] at sub
    have gf (a : Word n) (ag : a ∈ G) : a ∈ F := (mem_sdiff.mp (sub ag)).1
    have outside (a : Word n) (ag : a ∈ G) : ¬ meet a w C (d+1) :=
      fun m => (mem_sdiff.mp (sub ag)).2 (retain a (gf a ag) m)
    have avoid (p) (hp : p ∈ G) :
        ∃ i ≤ C.card, ∀ a ∈ G, Same a p C → ∀ x ∈ X, rk a C x ≠ i := by
      obtain ⟨i,hi,yes⟩ := sparse p (gf p hp) (outside p hp)
      exact ⟨i,hi,fun a ag => yes a (gf a ag) (outside a ag)⟩
    obtain ⟨Y, yp, bad, count⟩ := ulam_peel_expansion (d := d) (by omega) w C X
      dis many G outside avoid
    exact ⟨Y, yp, bad, by rw [one_mul]; exact count⟩
  rw [rem, missing, one_mul, ← add] at pay
  exact ⟨H, anti, ph, add, pay, fun a af => ⟨accept a, retain a af⟩⟩
