import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440CycleLengthByGaps
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.TwoDisjointPathsOfAvoidsOne

/-!
# op3440_rooted_gap_sum

Topic: graphs   Node: 4212c8600bdd

Provenance: helper lemma. Campaign on OP-3440, arXiv:2612.14683, Conjecture 1. Refine op3440_cycle_length_by_gaps by using both incident sites and charging a free end once.

Let P from u to v be a longest simple path meeting a cycle C. Give vertices nonnegative integers U and R, and let d be nonnegative. For distinct cycle vertices x,y, every simple x to y path on vertices of P meeting C only at its ends has length at most R(x)+U(y)+1. Every simple path from a cycle vertex x to v on vertices of P meeting C only at x has length at most R(x)+d. Then the length of C is at most d plus the sum of U(x)+R(x)+1 over common vertices x.
-/

open OP3440 OP3440.Rect OP3440.Fans SimpleGraph.Walk Finset in
theorem op3440_rooted_gap_sum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {u v w : V} (P : G.Walk u v) (hP : P.IsPath)
    (hPmax : ∀ (x y : V) (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (C : G.Walk w w) (hC : C.IsCycle) (hi : ∃ x ∈ P.support, x ∈ C.support)
    (U R : V → ℕ) (d : ℕ)
    (hw : ∀ x ∈ C.support, ∀ y ∈ C.support, x ≠ y → ∀ Q : G.Walk x y,
      Q.IsPath → Q.support ⊆ P.support →
      (∀ z ∈ Q.support, z ∈ C.support → z = x ∨ z = y) → Q.length ≤ R x + U y + 1)
    (ht : ∀ x ∈ C.support, ∀ Q : G.Walk x v, Q.IsPath → Q.support ⊆ P.support →
      (∀ z ∈ Q.support, z ∈ C.support → z = x) → Q.length ≤ R x + d) :
    C.length ≤ (∑ x ∈ P.support.toFinset ∩ C.support.toFinset, (U x + R x + 1)) + d := by
  classical
  let S := P.support.toFinset ∩ C.support.toFinset
  have hS : ∀ x, x ∈ S ↔ x ∈ P.support ∧ x ∈ C.support := by simp [S]
  obtain ⟨x,hx,q,r,e,hq⟩ := prefix_hit (p := P) {x | x ∈ C.support} hi
  change x ∈ C.support at hx
  have hp := hP
  rw [e] at hp
  have hm : x ∈ S := (hS _).mpr ⟨by rw [e]; exact support_subset_support_append_left _ _ q.end_mem_support,hx⟩
  have he : pos P x = q.length := by rw [e,pos_prefix _ _ hp.of_append_left]
  let D := C.rotate x hx
  have hd : D.IsCycle := hC.rotate hx
  have hq' := join hp.of_append_left hd.isPath_dropLast (by
    intro z hz hz'
    exact hq _ hz ((mem_support_rotate_iff _ _ _).mp ((mem_dl hd _).mp hz')))
  have h1 := hPmax _ _ _ hq'
  rw [length_append] at h1
  have h2 := length_dropLast_add_one hd.not_nil
  have h3 : D.length = C.length := length_rotate C x hx
  let F (z : V) := Icc (pos P z - U z) (pos P z + R z)
  have hcover : Ico q.length (P.length+1-d) ⊆ S.biUnion F := by
    intro i hi
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hi
    obtain ⟨a,ha,hbest⟩ := exists_max_image (S.filter fun z => pos P z ≤ i) (pos P)
      ⟨x,mem_filter.mpr ⟨hm,by omega⟩⟩
    obtain ⟨ha,hpos⟩ := mem_filter.mp ha
    obtain ⟨hap,hac⟩ := (hS a).mp ha
    by_cases hle : i ≤ pos P a + R a
    · exact mem_biUnion.mpr ⟨a,ha,mem_Icc.mpr ⟨by omega,hle⟩⟩
    by_cases hb : (S.filter fun z => i < pos P z).Nonempty
    · obtain ⟨b,hb,hmin⟩ := exists_min_image _ (pos P) hb
      obtain ⟨hb,hpos'⟩ := mem_filter.mp hb
      obtain ⟨hbp,hbc⟩ := (hS b).mp hb
      obtain ⟨Q,hpath,hlen,hpart⟩ := slice hP hap hbp (by omega)
      have hl := hw _ hac _ hbc (fun h => hpos'.not_ge (h ▸ hpos)) Q hpath
        (fun _ h => (hpart _ h).1) (by
          intro z hz hz'
          obtain ⟨hzp,haz,hzb⟩ := hpart _ hz
          have hzs := (hS _).mpr ⟨hzp,hz'⟩
          rcases le_or_gt (pos P z) i with h|h
          · exact Or.inl (idx hzp hap (le_antisymm (hbest z (mem_filter.mpr ⟨hzs,h⟩)) haz))
          · exact Or.inr (idx hzp hbp (le_antisymm hzb (hmin z (mem_filter.mpr ⟨hzs,h⟩)))))
      exact mem_biUnion.mpr ⟨b,hb,mem_Icc.mpr ⟨by omega,by omega⟩⟩
    have hpv := pos_last hP
    obtain ⟨Q,hpath,hlen,hpart⟩ := slice hP hap P.end_mem_support (by omega)
    have hl := ht _ hac Q hpath (fun _ h => (hpart _ h).1) (by
      intro z hz hz'
      obtain ⟨hzp,haz,_⟩ := hpart _ hz
      have hzs := (hS _).mpr ⟨hzp,hz'⟩
      have hzle : pos P z ≤ i := le_of_not_gt fun h => hb ⟨z,mem_filter.mpr ⟨hzs,h⟩⟩
      exact idx hzp hap (le_antisymm (hbest z (mem_filter.mpr ⟨hzs,hzle⟩)) haz))
    omega
  have h4 := (card_le_card hcover).trans card_biUnion_le
  rw [Nat.card_Ico] at h4
  apply le_trans (show C.length ≤ (P.length+1-d-q.length)+d by omega)
  apply Nat.add_le_add_right
  apply h4.trans
  apply sum_le_sum
  intro z _
  unfold F
  rw [Nat.card_Icc]
  omega
