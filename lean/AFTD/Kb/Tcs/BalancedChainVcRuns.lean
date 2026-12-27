import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# balanced_chain_vc_runs

Topic: combinatorics   Node: f9c6bcbc04cc

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, on the size question in Section 7 of arXiv:2612.39219.

A binary word of length b avoiding one specified length-k binary subsequence has its set of ones covered exactly by at most k half-open intervals with natural endpoints.
-/

open Finset in
theorem balanced_chain_vc_runs {b k : ℕ} (V : Finset ℕ) (hv : V ⊆ range b)
    (w : Fin k → Bool)
    (h : ¬ ∃ g : Fin k → ℕ, StrictMono g ∧ ∀ i, g i < b ∧ (g i ∈ V ↔ w i = true)) :
    ∃ W : Finset (ℕ × ℕ), W.card ≤ k ∧ ∀ i, i ∈ V ↔ ∃ p ∈ W, p.1 ≤ i ∧ i < p.2 := by
  classical
  have aux (n l : ℕ) (u : Fin n → Bool)
      (avoid : ¬ ∃ g : Fin n → ℕ, StrictMono g ∧
        ∀ i, l ≤ g i ∧ g i < b ∧ (g i ∈ V ↔ u i = true)) :
      ∃ W : Finset (ℕ × ℕ), W.card ≤ n ∧
        ∀ i, (l ≤ i ∧ i ∈ V) ↔ ∃ p ∈ W, p.1 ≤ i ∧ i < p.2 := by
    induction n generalizing l with
    | zero =>
      exfalso
      exact avoid ⟨fun _ => 0, by intro i; exact Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ n ih =>
      -- Up to and including the first match, the ones form at most one interval.
      by_cases hit : ∃ t, l ≤ t ∧ t < b ∧ (t ∈ V ↔ u 0 = true)
      · let t := Nat.find hit
        have ht : l ≤ t ∧ t < b ∧ (t ∈ V ↔ u 0 = true) := Nat.find_spec hit
        have early (i : ℕ) (li : l ≤ i) (it : i < t) : ¬ (i ∈ V ↔ u 0 = true) :=
          fun e => Nat.find_min hit it ⟨li, lt_trans it ht.2.1, e⟩
        have piece : ∃ p : ℕ × ℕ, ∀ i, (p.1 ≤ i ∧ i < p.2) ↔
            (l ≤ i ∧ i ∈ V ∧ i ≤ t) := by
          by_cases e : u 0 = true
          · refine ⟨(t,t+1), ?_⟩
            intro i
            change (t ≤ i ∧ i < t+1) ↔ _
            constructor
            · rintro ⟨a,c⟩
              have eq : i = t := by omega
              rw [eq]
              exact ⟨ht.1, ht.2.2.mpr e, le_rfl⟩
            · rintro ⟨li,iv,it⟩
              have ne : ¬ i < t := fun a => early i li a ⟨fun _ => e, fun _ => iv⟩
              omega
          · refine ⟨(l,t), ?_⟩
            intro i
            change (l ≤ i ∧ i < t) ↔ _
            constructor
            · rintro ⟨li,it⟩
              refine ⟨li,?_,it.le⟩
              by_contra no
              exact early i li it ⟨fun iv => (no iv).elim, fun a => (e a).elim⟩
            · rintro ⟨li,iv,it⟩
              exact ⟨li, lt_of_le_of_ne it (fun a => e (ht.2.2.mp (a ▸ iv)))⟩
        obtain ⟨p,hp⟩ := piece
        have tail : ¬ ∃ g : Fin n → ℕ, StrictMono g ∧
            ∀ i, t+1 ≤ g i ∧ g i < b ∧ (g i ∈ V ↔ u i.succ = true) := by
          rintro ⟨g,mono,hg⟩
          apply avoid
          refine ⟨Fin.cons t g, Fin.strictMono_cons.mpr ⟨fun i => (hg i).1, mono⟩, ?_⟩
          intro i
          cases i using Fin.cases with
          | zero => simpa only [Fin.cons_zero] using ht
          | succ j =>
            have a : l ≤ g j := ht.1.trans ((Nat.le_succ t).trans (hg j).1)
            simpa only [Fin.cons_succ] using And.intro a (hg j).2
        obtain ⟨W,hW,cov⟩ := ih (t+1) (fun i => u i.succ) tail
        refine ⟨insert p W, (card_insert_le _ _).trans (Nat.add_le_add_right hW 1), ?_⟩
        intro i
        constructor
        · rintro ⟨li,iv⟩
          by_cases it : i ≤ t
          · exact ⟨p, mem_insert_self _ _, (hp i).mpr ⟨li,iv,it⟩⟩
          · obtain ⟨q,hq,hi⟩ := (cov i).mp ⟨by omega,iv⟩
            exact ⟨q,mem_insert_of_mem hq,hi⟩
        · rintro ⟨q,hq,hi⟩
          rcases mem_insert.mp hq with eq | mem
          · subst q
            have a := (hp i).mp hi
            exact ⟨a.1,a.2.1⟩
          · have a := (cov i).mpr ⟨q,mem,hi⟩
            exact ⟨ht.1.trans ((Nat.le_succ t).trans a.1),a.2⟩
      · by_cases e : u 0 = true
        · refine ⟨∅, by simp, ?_⟩
          intro i
          constructor
          · rintro ⟨li,iv⟩
            exact (hit ⟨i,li,mem_range.mp (hv iv),⟨fun _ => e,fun _ => iv⟩⟩).elim
          · simp
        · refine ⟨{(l,b)}, by simp, ?_⟩
          intro i
          simp only [mem_singleton, exists_eq_left]
          constructor
          · exact fun a => ⟨a.1,mem_range.mp (hv a.2)⟩
          · rintro ⟨li,ib⟩
            refine ⟨li,?_⟩
            by_contra no
            exact hit ⟨i,li,ib,⟨fun iv => (no iv).elim,fun a => (e a).elim⟩⟩
  obtain ⟨W,hW,cov⟩ := aux k 0 w (by
    rintro ⟨g,mono,hg⟩
    exact h ⟨g,mono,fun i => (hg i).2⟩)
  exact ⟨W,hW,fun i => ⟨fun iv => (cov i).mp ⟨Nat.zero_le _,iv⟩,
    fun e => ((cov i).mpr e).2⟩⟩
