import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle

/-!
# epistemic_isolated_items

Topic: fair_division   Node: ae18cb6dd47c

Provenance: helper lemma. IN-3936, OP-4721. Joint epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. Compare arXiv:2604.18216 Section 5. See state/campaigns/monotone_goods_eefx_and_reefx/levels-3936.md

For a valuation given by nonnegative integer item weights u, let S be a forward epistemic EFX bundle with n agents. If at least n−1 goods B outside S are each worth more than S, then every good outside S belongs to B.
-/

namespace EpistemicLock
open Finset
variable {n m : ℕ}
abbrev Bag (m : ℕ) := Finset (Fin m)
noncomputable def v (w : Fin m → ℕ) (S : Bag m) : ℝ := ((∑ x ∈ S, w x : ℕ) : ℝ)

lemma covered {u : Fin m → ℕ} {S B : Bag m} (dis : Disjoint S B)
    (f : is_alpha_eefx_bundle (v u) n 1 S)
    (cut : ∀ x y, x ∈ B → y ∈ B → x ≠ y → v u S < u x ∨ v u S < u y) :
    B.card ≤ n-1 := by
  obtain ⟨Y,_,cover,ok⟩ := f
  let Z (i : Fin (n-1)) := Y i ∩ B
  have small (i) : (Z i).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨a,b⟩ := mem_inter.mp hx
    obtain ⟨c,d⟩ := mem_inter.mp hy
    by_contra ne
    have le (g h : Fin m) (hg : g ∈ Y i) (hh : h ∈ Y i) (neq : g ≠ h) : (u g : ℝ) ≤ v u S := by
      have k := ok i h hh
      rw [one_mul] at k
      refine le_trans ?_ k
      unfold v
      exact_mod_cast (single_le_sum (f:=u) (fun t _ => Nat.zero_le _) (mem_erase.mpr ⟨neq,hg⟩))
    exact (cut x y b d ne).elim ((le x y a c ne).not_gt) ((le y x c a (Ne.symm ne)).not_gt)
  have sub : B ⊆ univ.biUnion Z := by
    intro g hg
    have t : g ∈ univ.biUnion Y := by
      rw [cover]
      exact mem_sdiff.mpr ⟨mem_univ _,fun z => disjoint_left.mp dis z hg⟩
    obtain ⟨i,h,u⟩ := mem_biUnion.mp t
    exact mem_biUnion.mpr ⟨i,h,mem_inter.mpr ⟨u,hg⟩⟩
  have t := (card_le_card sub).trans (card_biUnion_le.trans
    (sum_le_sum (s:=univ) fun i _ => small i))
  simpa using t

end EpistemicLock

open EpistemicLock Finset

theorem epistemic_isolated_items {n m : ℕ} {u : Fin m → ℕ} (S B : Bag m)
    (f : is_alpha_eefx_bundle (v u) n 1 S) (dis : Disjoint S B)
    (big : n-1 ≤ B.card) (expensive : ∀ x ∈ B, v u S < u x) :
    ∀ y : Fin m, y ∉ S → y ∈ B := by
  intro y hy
  by_contra bad
  have dd : Disjoint S (insert y B) :=
    disjoint_left.mpr fun x hx h => (mem_insert.mp h).elim (fun e => hy (e ▸ hx))
      (disjoint_left.mp dis hx)
  have bound := covered dd f (by
    intro x z hx hz ne
    rcases mem_insert.mp hx with rfl|u
    · exact .inr (expensive z ((mem_insert.mp hz).resolve_left (Ne.symm ne)))
    exact .inl (expensive x u))
  rw [card_insert_of_notMem bad] at bound
  omega
