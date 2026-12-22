import AFTD.Prelude

/-!
# condorcet_fold_path_cut

Topic: social_choice   Node: bc560884f6df

Provenance: helper lemma. OP-4157, IN-2581. Local fold certificate for shallow vertex cuts, 2026-12-22. AFTD local rule approach to the four-seat question from https://hexagonmath.org/pdf/2611.00898v1 . This covers only diagrams with a cut of at most three labels, not a bound for all elections.

If each nonempty path of length L+1 meets a label set A after leaving the root, and each parent score is at most the largest child score plus 9b, the largest root-child score is at most the largest score in A plus 9bL.
-/

open Finset
set_option maxHeartbeats 2600000

theorem condorcet_fold_path_cut
    {X : Type} {r L b : ℕ} (hle : L ≤ r)
    (c : List (Fin 4) → X) (s : X → ℕ)
    (grow : ∀ p : List (Fin 4), p.length ≤ r →
        s (c p) ≤ (univ.sup fun i => s (c (p ++ [i]))) + 9*b)
    (A : Finset X)
    (hit : ∀ p : List (Fin 4), p.length = L+1 → ∃ w v, w ≠ [] ∧ p = w ++ v ∧ c w ∈ A) :
    (univ.sup fun i => s (c [i])) ≤ A.sup s + 9*b*L := by
  classical
  let M := univ.sup (fun i => s (c [i]))
  have path (d : ℕ) (hd : d ≤ L) :
      ∃ p : List (Fin 4), p.length = d+1 ∧
        ∀ w v, w ≠ [] → p = w ++ v → M ≤ s (c w) + 9*b*d := by
    induction d with
    | zero =>
      obtain ⟨i,_,hi⟩ := univ.exists_mem_eq_sup univ_nonempty (fun i => s (c [i]))
      refine ⟨[i],rfl,?_⟩
      intro w v hw he
      have e := congrArg List.length he
      have h : w.length ≠ 0 := by simpa using hw
      simp only [List.length_append,List.length_cons,List.length_nil] at e
      have : v = [] := List.length_eq_zero_iff.mp (by omega)
      rw [this,List.append_nil] at he
      simp [M,hi,← he]
    | succ d ih =>
      obtain ⟨p,len,prev⟩ := ih (by omega)
      obtain ⟨i,_,hi⟩ := univ.exists_mem_eq_sup univ_nonempty (fun i => s (c (p ++ [i])))
      refine ⟨p ++ [i],by simp [len],?_⟩
      intro w v hw eq
      rcases List.eq_nil_or_concat v with emp|⟨u,j,hu⟩
      · rw [emp,List.append_nil] at eq
        have g := grow p (by omega)
        rw [hi] at g
        have p0 : p ≠ [] := by intro hp; simp [hp] at len
        have a := prev p [] p0 (by simp)
        rw [← eq,Nat.mul_succ]
        omega
      · rw [hu,List.concat_eq_append,← List.append_assoc] at eq
        have e : p = w ++ u := by simpa using congrArg List.dropLast eq
        have a := prev _ _ hw e
        rw [Nat.mul_succ]
        omega
  obtain ⟨p,len,good⟩ := path L le_rfl
  obtain ⟨w,v,hw,e,m⟩ := hit _ len
  exact (good w v hw e).trans (Nat.add_le_add_right (Finset.le_sup (f:=s) m) _)
