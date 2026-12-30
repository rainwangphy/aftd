import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteFreeLinkTile
import AFTD.Kb.Tcs.BipartiteFreeHexagonSlide
import AFTD.Kb.Tcs.BipartiteSixLinkRepairOfTwelveCells

/-!
# bipartite_install_balanced_link

Topic: graphs   Node: ba5ab68b13b2

Provenance: helper lemma. OP-3897, IN-3425. Counting and alternating horizontal paths on partial tilings in the session 5 walk note. Original auxiliary reduction for arXiv:2612.27174 section 6.

A packing is a collection of cell-disjoint alternating rectangles in a Boolean matrix. The free cells are the uncovered ones. Free cells are balanced when every row and every column has equally many free true and free false entries. Suppose free cells are balanced and there are at most four free true cells. Take a column with opposite free cells in rows a,b and mark a packed tile involving either both rows or neither. There is a finite sequence installing a tile on rows a,b in that column. Every step keeps the mark and all current tiles using both or neither of a,b. It deletes any other tiles and optionally inserts one disjoint from those retained with all positions except possibly its first row and first column intersection already free before the step. There are at most six free true cells after each step.
-/

namespace LinkSquare.Paving.Slide
open DistantSwitch Finset
variable {m n : ℕ} {A : Fin m → Fin n → Bool} {a b x : Fin m} {p q y : Fin n}
  {L G : Layout m n} {Z : Pane m n} {g : Bool}

open scoped Classical in
noncomputable def dotCount (A : Fin m → Fin n → Bool) (L : Layout m n) (g : Bool)
    (a : Fin m) (p : Fin n) : ℕ := if A a p = g ∧ FreeSite L a p then 1 else 0

def EvenFree (A : Fin m → Fin n → Bool) (L : Layout m n) : Prop :=
  (∀ i, (∑ t, dotCount A L true i t) = ∑ t, dotCount A L false i t) ∧
  (∀ t, (∑ i, dotCount A L true i t) = ∑ i, dotCount A L false i t)

lemma rowFlip (bal : EvenFree A L) (a : Fin m) (g : Bool) :
    (∑ t, dotCount A L g a t) = ∑ t, dotCount A L (!g) a t := by
  cases g
  · exact (bal.1 a).symm
  · exact bal.1 a

lemma dot_total (bal : EvenFree A L) (g : Bool) :
    (∑ i, ∑ t, dotCount A L g i t) = uncovered A L := by
  cases g
  · exact sum_congr (s₂ := (univ : Finset (Fin m))) rfl (fun i _ => (bal.1 i).symm)
  · rfl

lemma two_at {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℕ) {i j : ι} (ne : i ≠ j) :
    f i + f j ≤ ∑ t, f t := by
  have le : (∑ t ∈ ({i,j} : Finset ι), f t) ≤ ∑ t, f t :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  simpa [ne] using le

lemma unique_side (bal : EvenFree A L) (lim : uncovered A L ≤ 4)
    (ap : A a p = g) (bp : A b p = (!g)) (fa : FreeSite L a p) (fb : FreeSite L b p)
    (no : ∀ t, A a t = (!g) → FreeSite L a t → A b t = g → FreeSite L b t → False) :
    ∀ t, t ≠ p → A a t = g → ¬ FreeSite L a t := by
  classical
  have ab : a ≠ b := by grind
  have byCol (t : Fin n) :
      dotCount A L g a t + dotCount A L g b t + dotCount A L (!g) a t ≤
        ∑ i, dotCount A L g i t := by
    by_cases e : A a t = (!g) ∧ FreeSite L a t
    · have bg : ¬ (A b t = g ∧ FreeSite L b t) := fun f => no _ e.1 e.2 f.1 f.2
      have ag : ¬ (A a t = g ∧ FreeSite L a t) := by grind
      have eq : (∑ i, dotCount A L g i t) = ∑ i, dotCount A L (!g) i t := by
        cases g
        · exact (bal.2 t).symm
        · exact bal.2 t
      have le := single_le_sum (f := fun i => dotCount A L (!g) i t)
        (fun _ _ => Nat.zero_le _) (mem_univ a)
      rw [eq]
      simpa only [dotCount,if_neg ag,if_neg bg,zero_add] using le
    · have z : dotCount A L (!g) a t = 0 := by simp [dotCount,e]
      rw [z,add_zero]
      exact two_at (fun i => dotCount A L g i t) ab
  have all := sum_le_sum (s := univ) (fun t _ => byCol t)
  rw [sum_add_distrib,sum_add_distrib,← rowFlip bal a g,sum_comm (s := univ) (t := univ)
    (f := fun t i => dotCount A L g i t),dot_total bal g] at all
  have lb := single_le_sum (f := fun t => dotCount A L (!g) b t) (fun _ _ => Nat.zero_le _) (mem_univ p)
  have one : dotCount A L (!g) b p = 1 := by simp [dotCount,bp,fb]
  rw [one,← rowFlip bal b g] at lb
  intro t ne e h
  have le := two_at (fun u => dotCount A L g a u) ne
  have ep : dotCount A L g a p = 1 := by simp [dotCount,ap,fa]
  have et : dotCount A L g a t = 1 := by simp [dotCount,e,h]
  rw [ep,et] at le
  omega

end LinkSquare.Paving.Slide

open LinkSquare.Paving LinkSquare.Paving.Slide in
theorem bipartite_install_balanced_link {m n : ℕ} {A : Fin m → Fin n → Bool}
    {L : Layout m n} {Z : Pane m n} {a b : Fin m} {p : Fin n}
    (ok : Lawful A L) (bal : EvenFree A L) (lim : uncovered A L ≤ 4) (pin : Z ∈ L)
    (pz : Both Z a b) (op : A a p ≠ A b p) (fa : FreeSite L a p) (fb : FreeSite L b p) :
    ∃ G, Chain A Z a b L G ∧ ∃ u, (a,b,u,p) ∈ G ∨ (b,a,u,p) ∈ G := by
  let g := A a p
  have ap : A a p = g := rfl
  have bp : A b p = (!g) := Bool.eq_not_iff.mpr op.symm
  by_cases ex : ∃ t, A a t = (!g) ∧ FreeSite L a t ∧ A b t = g ∧ FreeSite L b t
  · obtain ⟨q,u,_,v,f⟩ := ex
    simpa only [LinkSquare.Paving.Slide.Out,false_and,or_false] using LinkSquare.Paving.Slide.direct (relax := False) ok (lim.trans (by decide))
      pin pz ap bp v fa fb f (by grind)
  have first := unique_side bal lim ap bp fa fb (fun t e f h k => ex ⟨t,e,f,h,k⟩)
  have inv : A a p = (!(!g)) := by simp [ap]
  have second := unique_side bal lim bp inv fb fa (by
    intro t e f h k
    exact ex ⟨t,h,k,by simpa using e,f⟩)
  have tight : Tight A L a b p g ∅ := fun t ne _ => ⟨first t ne,second t ne⟩
  have pos : ∃ q, A b q = g ∧ FreeSite L b q := by
    by_contra! hn
    have eq := rowFlip bal b g
    have zero : (∑ t, dotCount A L g b t) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      have na : ¬(A b t = g ∧ FreeSite L b t) := fun e => hn t e.1 e.2
      simp [dotCount,na]
    have le := Finset.single_le_sum (f := fun t => dotCount A L (!g) b t)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
    have one : dotCount A L (!g) b p = 1 := by simp [dotCount,bp,fb]
    rw [← eq,zero,one] at le
    omega
  obtain ⟨q,e,h⟩ := pos
  exact bipartite_free_link_tile ok lim pin pz tight ap bp e fa fb h
