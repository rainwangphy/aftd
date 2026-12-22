import AFTD.Prelude

/-!
# condorcet_fold_acyclic_columns

Topic: social_choice   Node: c9f51082a529

Provenance: helper lemma. OP-4157, IN-2581. Local fold certificate for shallow vertex cuts, 2026-12-22. AFTD local rule approach to the four-seat question from https://hexagonmath.org/pdf/2611.00898v1 . This covers only diagrams with a cut of at most three labels, not a bound for all elections.

A consistent acyclic labelled four-child diagram admits a topological height and a full marked tree at each label. Above terminal nodes the marked trees obey the specified child equations and agree with the radius-r child scores. Resetting a mark leaves every nonempty path at a label of equal or lesser height unchanged.
-/

open Finset
set_option maxHeartbeats 4000000

theorem condorcet_fold_acyclic_columns
    {X : Type} [Fintype X] [DecidableEq X] {r N : ℕ} (hn : 0 < N)
    (f : (List (Fin 4) → Fin N) → ℕ)
    (loc : ∀ u v, (∀ p : List (Fin 4), p.length ≤ r → u p = v p) → f u = f v)
    (c : List (Fin 4) → X)
    (stable : ∀ p w : List (Fin 4), p.length ≤ r → w.length ≤ r → c p = c w →
      ∀ i, c (p ++ [i]) = c (w ++ [i]))
    (dag : ∀ W : Finset X, W.Nonempty → (∀ x ∈ W, ∃ p : List (Fin 4), p.length ≤ r+1 ∧ c p = x) →
      ∃ x ∈ W, ∀ p : List (Fin 4), p.length ≤ r → c p ∈ W → ∀ i, c (p ++ [i]) ≠ x) :
    ∃ (h : X → ℕ) (g : (X → Fin N) → X → List (Fin 4) → Fin N),
      (∀ u x, g u x [] = u x) ∧
      (∀ u x y, h y ≤ h x → ∀ i p, p ≠ [] ∨ y ≠ x → g (Function.update u x i) y p = g u y p) ∧
      (∀ u (p : List (Fin 4)), p.length ≤ r → ∀ i w, g u (c p) (i::w) = g u (c (p ++ [i])) w) ∧
      (∀ u i, f (g u (c [i])) = f (fun w => u (c (i::w)))) := by
  classical
  let U := univ.filter (fun x => ∃ p : List (Fin 4), p.length ≤ r+1 ∧ c p = x)
  have order (W : Finset X) (sub : W ⊆ U) :
      ∃ h : X → ℕ, ∀ p : List (Fin 4), p.length ≤ r → c p ∈ W →
        ∀ i, c (p ++ [i]) ∈ W → h (c (p ++ [i])) < h (c p) := by
    induction W using Finset.strongInductionOn with
    | _ W ih =>
    by_cases hw : W.Nonempty
    · obtain ⟨x,hx,free⟩ := dag W hw (fun y hy => (mem_filter.mp (sub hy)).2)
      have ss := erase_ssubset hx
      obtain ⟨h,hh⟩ := ih _ ss (ss.1.trans sub)
      refine ⟨Function.update h x (univ.sup h + 1),?_⟩
      intro p hp hw i hi
      rw [Function.update_of_ne (free p hp hw i)]
      by_cases eq : c p = x
      · rw [eq,Function.update_self]
        exact Nat.lt_succ_of_le (Finset.le_sup (f:=h) (mem_univ _))
      rw [Function.update_of_ne eq]
      exact hh p hp (mem_erase.mpr ⟨eq,hw⟩) i (mem_erase.mpr ⟨free p hp hw i,hi⟩)
    · exact ⟨fun _ => 0,fun _ _ h => False.elim (hw ⟨_,h⟩)⟩
  obtain ⟨h,hh⟩ := order U (Finset.Subset.refl _)
  let inner (x : X) := ∃ p : List (Fin 4), p.length ≤ r ∧ c p = x
  let next (x : X) (i : Fin 4) := if v : inner x then c (v.choose ++ [i]) else x
  have edge (p : List (Fin 4)) (hp : p.length ≤ r) (i : Fin 4) : next (c p) i = c (p ++ [i]) := by
    have v : inner (c p) := ⟨p,hp,rfl⟩
    unfold next
    rw [dif_pos v]
    exact stable _ _ v.choose_spec.1 hp v.choose_spec.2 i
  have fall (x) (v : inner x) (i) : h (next x i) < h x := by
    obtain ⟨p,hp,rfl⟩ := v
    rw [edge p hp]
    apply hh p hp
    · exact mem_filter.mpr ⟨mem_univ _,p,by omega,rfl⟩
    exact mem_filter.mpr ⟨mem_univ _,p ++ [i],by simpa using hp,rfl⟩
  let step (i : Fin 4) (a : X → Fin N) (x : X) := if inner x then a (next x i) else (⟨0,hn⟩ : Fin N)
  let g (u : X → Fin N) (x : X) (p : List (Fin 4)) := p.foldr step u x
  have cons (u x i p) : g u x (i::p) = if inner x then g u (next x i) p else (⟨0,hn⟩ : Fin N) := rfl
  have links (u) (p : List (Fin 4)) (hp : p.length ≤ r) (i w) :
      g u (c p) (i::w) = g u (c (p ++ [i])) w := by
    rw [cons,if_pos (show inner (c p) from ⟨p,hp,rfl⟩),edge p hp]
  refine ⟨h,g,fun _ _ => rfl,?_,links,?_⟩
  · intro u x y hle i p
    induction p generalizing y with
    | nil =>
      intro hor
      exact Function.update_of_ne (hor.resolve_left (by simp)) _ _
    | cons j w ih =>
      intro _
      rw [cons,cons]
      by_cases v : inner y
      · have lt := lt_of_lt_of_le (fall y v j) hle
        rw [if_pos v,if_pos v]
        exact ih _ lt.le (Or.inr (fun eq => (ne_of_lt lt) (congrArg h eq)))
      rw [if_neg v,if_neg v]
  · intro u i
    have ev (p w : List (Fin 4)) (hp : p.length + w.length ≤ r+1) :
        g u (c p) w = u (c (p ++ w)) := by
      induction w generalizing p with
      | nil => simp [g]
      | cons j w ih =>
        rw [List.length_cons] at hp
        rw [links u p (by omega),ih (p ++ [j]) (by simp; omega)]
        simp
    apply loc
    intro w hw
    exact ev [i] w (by simp; omega)
