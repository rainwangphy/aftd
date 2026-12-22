import AFTD.Prelude

/-!
# condorcet_local_root_separate

Topic: social_choice   Node: 8e34ee87aae1

Provenance: helper lemma. OP-4157, IN-2563 local scoring approach, 2026-12-22. A fresh reduction using a uniform truncation radius and a high-girth common predecessor graph. Related lower bounds https://hexagonmath.org/pdf/2611.00898v1 and upper bound https://arxiv.org/abs/2506.22133 .

If every nonempty subset of the tags in a four-branch tree through depth r+1 has a source, the root tag never occurs on a nonempty path of length at most r+1.
-/

open Finset
set_option maxHeartbeats 1800000

theorem condorcet_local_root_separate
    {X : Type} (r : ℕ) (c : List (Fin 4) → X)
    (dag : ∀ W : Finset X, W.Nonempty → (∀ x ∈ W, ∃ p : List (Fin 4), p.length ≤ r+1 ∧ c p = x) →
      ∃ x ∈ W, ∀ p : List (Fin 4), p.length ≤ r → c p ∈ W → ∀ i, c (p ++ [i]) ≠ x) :
    ∀ (i : Fin 4) (p : List (Fin 4)), p.length ≤ r → c (i::p) ≠ c [] := by
  classical
  have aux (p : List (Fin 4)) (hp : p.length ≤ r+1) :
      ∃ W : Finset X, c [] ∈ W ∧ c p ∈ W ∧
        (∀ y ∈ W, ∃ w : List (Fin 4), w.length ≤ r+1 ∧ c w = y) ∧
        ∀ y ∈ W, y = c [] ∨ ∃ w : List (Fin 4), w.length ≤ r ∧ c w ∈ W ∧
          ∃ j, c (w ++ [j]) = y := by
    induction p using List.reverseRecOn with
    | nil =>
      refine ⟨{c []},by simp,by simp,?_,?_⟩
      · intro y hy
        exact ⟨[],by simp,(mem_singleton.mp hy).symm⟩
      · intro y hy
        exact Or.inl (mem_singleton.mp hy)
    | append_singleton p i ih =>
      simp at hp
      obtain ⟨W,h0,hw,sub,pr⟩ := ih (by omega)
      refine ⟨insert (c (p ++ [i])) W,mem_insert_of_mem h0,mem_insert_self ..,?_,?_⟩
      · intro y hy
        rcases mem_insert.mp hy with rfl|h
        · exact ⟨_,by simp [hp],rfl⟩
        · exact sub y h
      · intro y hy
        rcases mem_insert.mp hy with rfl|h
        · exact Or.inr ⟨p,hp,mem_insert_of_mem hw,i,rfl⟩
        rcases pr y h with e|⟨w,hw',hc,j,he⟩
        · exact Or.inl e
        exact Or.inr ⟨w,hw',mem_insert_of_mem hc,j,he⟩
  intro i p hp eq
  obtain ⟨w,j,h⟩ := List.eq_nil_or_concat (i::p) |>.resolve_left (by simp)
  rw [h,List.concat_eq_append] at eq
  have hw : w.length ≤ r := by
    have he := congrArg List.length h
    simp at he
    omega
  obtain ⟨W,h0,hc,sub,pr⟩ := aux w (by omega)
  obtain ⟨x,hx,none⟩ := dag W ⟨_,h0⟩ sub
  rcases pr x hx with e|⟨z,hz,hcz,l,he⟩
  · exact none w hw hc j (eq.trans e.symm)
  exact none z hz hcz l he
