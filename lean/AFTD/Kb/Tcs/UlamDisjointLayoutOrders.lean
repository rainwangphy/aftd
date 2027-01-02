import AFTD.Prelude
import AFTD.Kb.Tcs.UlamProjectLayoutLink
import AFTD.Kb.Tcs.UlamTraceIsoperimetry
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamTraceBias

/-!
# ulam_disjoint_layout_orders

Topic: combinatorics   Node: 4b18d12d6227

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/powers-3959.md

For r injections of n labels into N labels with pairwise disjoint images, the fraction of permutations w of the N letters for which all r induced orders belong to H is the r-th power of the density of H in permutations on n letters. The fraction is expressed as the uniform mean of the indicator UFans.mark, and induced orders as UGapRestrict.proj.
-/

open Finset UBound UFans
open scoped BigOperators Classical

namespace UGapBlocks

-- Relabel the specified blocks simultaneously. The unused labels can be
-- sent anywhere in the complement, since none enters the tests.
private lemma relabel_blocks {r n N : ℕ} (e : Fin r → Fin n ↪ Fin N)
    (disj : ∀ i j, i ≠ j → ∀ x y, e i x ≠ e j y) (σ : Fin r → Word n) :
    ∃ ρ : Word N, ∀ i x, ρ.symm (e i x) = e i ((σ i).symm x) := by
  let src (p : Fin r × Fin n) := e p.1 p.2
  let dst (p : Fin r × Fin n) := e p.1 ((σ p.1).symm p.2)
  have hs : Function.Injective src := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    change e i x = e j y at h
    have eq : i = j := by
      by_contra ne
      exact disj i j ne x y h
    subst j
    rw [(e i).injective h]
  have hd : Function.Injective dst := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    change e i ((σ i).symm x) = e j ((σ j).symm y) at h
    have eq : i = j := by
      by_contra ne
      exact disj i j ne _ _ h
    subst j
    rw [(σ i).symm.injective ((e i).injective h)]
  obtain ⟨u,hu⟩ := Equiv.Perm.exists_extending_pair src dst hs hd
  exact ⟨u.symm,fun i x => hu (i,x)⟩

-- Average first over the relabelings, then over the ambient order.
lemma block_av {r n N : ℕ} (e : Fin r → Fin n ↪ Fin N)
    (disj : ∀ i j, i ≠ j → ∀ x y, e i x ≠ e j y) (f : Word n → ℝ) :
    (𝔼 w : Word N, ∏ j : Fin r, f (UGapRestrict.proj (e j) w)) = (𝔼 v, f v)^r := by
  choose ρ action using relabel_blocks e disj
  have sub_action (w : Word N) (σ : Fin r → Word n) (j : Fin r) :
      UGapRestrict.proj (e j) (w.trans (ρ σ)) =
        (UGapRestrict.proj (e j) w).trans (σ j) := by
    refine UBound.fill _ _ ∅ ?_ (by simp)
    intro i _ l _
    rw [UGapRestrict.proj_lt]
    simp only [pos,Equiv.symm_trans_apply,action]
    exact (UGapRestrict.proj_lt (e j) w ((σ j).symm i) ((σ j).symm l)).symm
  let test (w : Word N) := ∏ j : Fin r, f (UGapRestrict.proj (e j) w)
  have same (σ : Fin r → Word n) :
      (𝔼 w : Word N, test (w.trans (ρ σ))) = 𝔼 w, test w :=
    Fintype.expect_equiv (UVote.actR (ρ σ)) _ _ fun _ => rfl
  have at_w (w : Word N) :
      (𝔼 σ : Fin r → Word n, test (w.trans (ρ σ))) = (𝔼 v, f v)^r := by
    simp only [test,sub_action]
    rw [UVote.avg_prod (fun j u => f ((UGapRestrict.proj (e j) w).trans u))]
    have eq (j : Fin r) :
        (𝔼 u : Word n, f ((UGapRestrict.proj (e j) w).trans u)) = 𝔼 v, f v :=
      Fintype.expect_equiv (UVote.actL (UGapRestrict.proj (e j) w)) _ _ fun _ => rfl
    simp only [eq,prod_const,card_univ,Fintype.card_fin]
  have h := expect_comm univ univ
    (fun (w : Word N) (σ : Fin r → Word n) => test (w.trans (ρ σ)))
  simp only [at_w,same,Fintype.expect_const] at h
  exact h.symm

lemma one {n N : ℕ} (e : Fin n ↪ Fin N) (H : Fam n) :
    (𝔼 w : Word N, UFans.mark (UGapRestrict.proj e w ∈ H)) = UVote.density H := by
  have h := block_av (fun _ : Fin 1 => e)
    (fun i j ne => (ne (Subsingleton.elim i j)).elim) (fun v => UFans.mark (v ∈ H))
  simpa only [prod_const,card_univ,Fintype.card_fin,pow_one,UVote.average_mem] using h

end UGapBlocks

theorem ulam_disjoint_layout_orders {r n N : ℕ} (e : Fin r → Fin n ↪ Fin N)
    (disj : ∀ i j, i ≠ j → ∀ x y, e i x ≠ e j y) (H : Fam n) :
    (𝔼 w : Word N, UFans.mark (∀ i, UGapRestrict.proj (e i) w ∈ H)) =
      (UVote.density H)^r := by
  rw [← UVote.average_mem,← UGapBlocks.block_av e disj]
  refine expect_congr rfl fun w _ => ?_
  by_cases h : ∀ j, UGapRestrict.proj (e j) w ∈ H
  · simp [UFans.mark,h]
  obtain ⟨j,hj⟩ := not_forall.mp h
  rw [show UFans.mark (∀ i, UGapRestrict.proj (e i) w ∈ H) = 0 by simp [UFans.mark,h]]
  exact (prod_eq_zero (mem_univ j) (by simp [UFans.mark,hj])).symm
