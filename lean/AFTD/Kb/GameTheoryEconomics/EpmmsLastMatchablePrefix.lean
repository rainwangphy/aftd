import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall

/-!
# epmms_last_matchable_prefix

Topic: fair_division   Node: 5ca45946d317

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515, Section 6. Compare arXiv:2612.28336, Sections 2–4.

In a finite Hall-deficient family with nonempty voter sets and real-valued scores, there exists a matchable lower segment containing a nonempty tight family. Ties in scores may be split across the segment boundary.
-/

set_option maxHeartbeats 2000000
open E3130 Finset

theorem epmms_last_matchable_prefix {I B : Type} [DecidableEq I] [DecidableEq B]
    (d : B → Finset I) (v : B → ℝ) (P : Finset B)
    (ha : ∀ b ∈ P, (d b).Nonempty) (fail : ¬ halls d P) :
    ∃ F ⊆ P, halls d F ∧ (∀ a ∈ F, ∀ b ∈ P, b ∉ F → v a ≤ v b) ∧
      ∃ T ⊆ F, T.Nonempty ∧ (nb d T).card = T.card := by
  classical
  let W := P.powerset.filter fun F => halls d F ∧
    ∀ a ∈ F, ∀ b ∈ P, b ∉ F → v a ≤ v b
  have hw : W.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_,by simp⟩⟩
    intro X hx
    simp [subset_empty.mp hx]
  obtain ⟨F,hf,mx⟩ := exists_max_image W Finset.card hw
  obtain ⟨fp,hall,low⟩ := mem_filter.mp hf
  have sub := mem_powerset.mp fp
  have ne : (P \ F).Nonempty := by
    by_contra no
    have e := not_nonempty_iff_eq_empty.mp no
    exact fail ((Subset.antisymm sub (sdiff_eq_empty_iff_subset.mp e)) ▸ hall)
  obtain ⟨z,hz,small⟩ := exists_min_image (P \ F) v ne
  obtain ⟨zp,zf⟩ := mem_sdiff.mp hz
  have bad : ¬ halls d (insert z F) := by
    intro good
    have h : insert z F ∈ W := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset zp sub),good,?_⟩
      intro a ha b bp bn
      have bf : b ∉ F := fun h => bn (mem_insert_of_mem h)
      rcases mem_insert.mp ha with rfl | aF
      · exact small b (mem_sdiff.mpr ⟨bp,bf⟩)
      exact low _ aF _ bp bf
    have w := mx _ h
    rw [card_insert_of_notMem zf] at w
    omega
  unfold halls at bad
  push Not at bad
  obtain ⟨U,hu,lt⟩ := bad
  have zu : z ∈ U := by
    by_contra nz
    exact lt.not_ge (hall _ (fun b hb => (mem_insert.mp (hu hb)).resolve_left
      (fun e => nz (e ▸ hb))))
  have tf : U.erase z ⊆ F := by
    intro b hb
    exact (mem_insert.mp (hu (mem_erase.mp hb).2)).resolve_left (mem_erase.mp hb).1
  have le := hall _ tf
  have use := card_le_card (E3130.mono d (erase_subset z U))
  have e := card_erase_add_one zu
  have pos := card_pos.mpr ((ha _ zp).mono (incl (d:=d) zu))
  exact ⟨F,sub,hall,low,_,tf,card_pos.mp (by omega),by omega⟩
