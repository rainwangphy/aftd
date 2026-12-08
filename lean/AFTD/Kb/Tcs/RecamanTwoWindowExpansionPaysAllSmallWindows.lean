import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanFreeWindowHasTwo
import AFTD.Kb.Tcs.RecamanTwoDeepWindowExpansionProperty
import AFTD.Kb.Tcs.RecamanShallowAreaPartialMatching
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.RecamanDeepFreeWindowDescents
import AFTD.Kb.Tcs.RecamanShallowAreaAssignment
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.RecamanLevelArea
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.RecamanExactAreaCharge
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalk

/-!
# recaman_two_window_expansion_pays_all_small_windows

Topic: combinatorics   Node: 488170169ebe

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1 §§5, 7 and 9.

Assuming every pair of deep windows contains at least three unreserved descents in its union, any walk for which each individual deep window has at most two unreserved descents satisfies the witness–descent inequality. The inequality is strict if there is a deep target.
-/

theorem recaman_two_window_expansion_pays_all_small_windows (h : recaman_two_deep_window_expansion_property)
    {N : ℕ} (u : Fin (N+1) → ℤ) (hu : finite_walk N u)
    (small : ∀ t∈finite_walk_witnessed_up_steps u \ recaman_shallow_witness_targets u,
      (recaman_deep_free_window_descents u t).card≤ 2) :
    (finite_walk_witnessed_up_steps u).card≤ (finite_walk_down_steps u).card ∧
    ((finite_walk_witnessed_up_steps u \ recaman_shallow_witness_targets u).Nonempty →
      (finite_walk_witnessed_up_steps u).card< (finite_walk_down_steps u).card) := by
  classical
  let S := recaman_shallow_witness_targets u
  let W := finite_walk_witnessed_up_steps u
  let D := finite_walk_down_steps u
  let I := S.image (recaman_shallow_area_assignment u)
  let F := D \ I
  let A := recaman_deep_free_window_descents u
  let T := W \ S
  have two (t : Fin N) (ht : t∈T) : 2≤ (A t).card :=
    recaman_free_window_has_two u hu t (Finset.mem_sdiff.mp ht).1 (Finset.mem_sdiff.mp ht).2
  have non (t : Fin N) (ht : t∈T) : (A t).Nonempty := Finset.card_pos.mp ((by decide : 0< 2).trans_le (two t ht))
  let f (t : Fin N) := if ht : t∈T then (A t).min' (non t ht) else t
  have mem (t : Fin N) (ht : t∈T) : f t∈A t := by simp only [f,dif_pos ht]; exact Finset.min'_mem _ _
  have least (t : Fin N) (ht : t∈T) (d : Fin N) (hd : d∈A t) : f t≤ d := by
    simp only [f,dif_pos ht]; exact Finset.min'_le _ _ hd
  have distinct (a b : Fin N) (ha : a∈T) (hb : b∈T) (ab : a< b) : f a ≠ f b := by
    intro eq
    have fb := (Finset.mem_filter.mp (mem b hb)).2.2
    have sub : A a⊆A b := by
      intro d hd
      obtain ⟨fd,da,_⟩ := Finset.mem_filter.mp hd
      have le : f b≤ d := eq ▸ least a ha d hd
      exact Finset.mem_filter.mpr ⟨fd,da.trans ab,fun s sw => (fb s sw).trans le⟩
    obtain ⟨ah,ad⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨bh,bd⟩ := Finset.mem_sdiff.mp hb
    have three := h N u hu a b ab.ne ah bh ad bd
    change 3≤ (A a∪A b).card at three
    rw [Finset.union_eq_right.mpr sub] at three
    have smallB : (A b).card ≤ 2 := small b hb
    omega
  have inj : Set.InjOn f (T : Set (Fin N)) := by
    intro a ha b hb eq
    rcases lt_trichotomy a b with ab|same|ba
    · exact (distinct a b ha hb ab eq).elim
    · exact same
    · exact (distinct b a hb ha ba eq.symm).elim
  let J := T.image f
  have jf : J⊆F := by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hd
    exact (Finset.mem_filter.mp (mem t ht)).1
  have size : J.card=T.card := Finset.card_image_of_injOn inj
  have strict (hne : T.Nonempty) : T.card< F.card := by
    obtain ⟨t,ht⟩ := hne
    have nf : F.Nonempty := ⟨f t,(Finset.mem_filter.mp (mem t ht)).1⟩
    have miss : F.max' nf∉J := by
      intro bad
      obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp bad
      have sub : A a⊆{f a} := by
        intro d hd
        apply Finset.mem_singleton.mpr
        exact le_antisymm (eq ▸ Finset.le_max' F d (Finset.mem_filter.mp hd).1) (least a ha d hd)
      have card := Finset.card_le_card sub
      have low := two a ha
      simp only [Finset.card_singleton] at card
      omega
    have proper : J⊂F := Finset.ssubset_iff_subset_ne.mpr ⟨jf,fun eq => miss (by rw [eq]; exact Finset.max'_mem F nf)⟩
    rw [←size]; exact Finset.card_lt_card proper
  obtain ⟨injS,edge⟩ := recaman_shallow_area_partial_matching u hu
  have si : I.card=S.card := Finset.card_image_of_injOn injS
  have isub : I⊆D := by
    intro d hd
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hd
    exact (edge a ha).1
  have sw : S⊆W := Finset.filter_subset _ _
  have dt := Finset.card_sdiff_add_card_eq_card isub
  have wt := Finset.card_sdiff_add_card_eq_card sw
  change F.card+I.card=D.card at dt
  change T.card+S.card=W.card at wt
  have weak := Finset.card_le_card jf
  change W.card≤ D.card ∧ (T.Nonempty → W.card< D.card)
  exact ⟨by omega,fun ne => by have := strict ne; omega⟩
