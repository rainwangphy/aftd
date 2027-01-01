import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BordaScore
import AFTD.Kb.GameTheoryEconomics.UnitBallotsOfOrderedIntervals
import AFTD.Kb.GameTheoryEconomics.UnitIntervalMatching
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# unit_ballots_of_mirror_deviations

Topic: social_choice   Node: 6f226f0cc217

Provenance: original. Related work: OP-3476, arXiv:2612.15764 §10, Conjecture 1, https://arxiv.org/pdf/2612.15764#page=17. Unsorted version of the paired deviations construction. The order of the scores is the reverse of the first ballot.

For a vector d of natural numbers on Fin n, write e(x) = d(x) − x using zero-based indices and integer differences. Assume every positive deviation precedes every negative deviation, every positive height greater than one occurring among the deviations has its predecessor occurring too, and a permutation mir satisfies e(mir(x)) = −e(x) for all x. Then there are three linear ballots given by permutations of the n candidates, with smaller rank preferred, such that for each ordered pair of distinct candidates some ballot prefers the first to the second, and the sum over ballots of the number ranked below x is n minus one plus d(x) for every x.
-/

theorem unit_ballots_of_mirror_deviations (n : ℕ) (d : Fin n → ℕ)
    (ho : ∀ x y : Fin n, x.val < d x → d y < y.val → x < y)
    (hgap : ∀ x : Fin n, x.val + 1 < d x → ∃ y, d y + x.val + 1 = d x + y.val)
    (mir : Equiv.Perm (Fin n)) (hm : ∀ x, d x + d (mir x) = x.val + (mir x).val) :
    ∃ P : Fin 3 → Equiv.Perm (Fin n),
      (∀ x y : Fin n, x ≠ y → ∃ v : Fin 3, P v x < P v y) ∧
      ∀ x : Fin n, borda_score 3 n P x = n - 1 + d x := by
  classical
  let S := Finset.univ.filter fun x : Fin n => x.val < d x
  let k := S.card
  let E : Fin k ↪o Fin n := S.orderEmbOfFin rfl
  let g (i : Fin k) := d (E i) - (E i).val
  let A : Fin k ↪ Fin n := (Tuple.sort g).toEmbedding.trans E.toEmbedding
  let h (i : Fin k) := d (A i) - (A i).val
  have nh : Monotone h := Tuple.monotone_sort g
  have pos (i) : (A i).val < d (A i) :=
    (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl (Tuple.sort g i))).2
  have allA (x : Fin n) (hx : x.val < d x) : x ∈ Set.range A := by
    have he : x ∈ Set.range E := by
      rw [show Set.range E = ↑S from S.range_orderEmbOfFin rfl]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    obtain ⟨j,rfl⟩ := he
    obtain ⟨i,rfl⟩ := (Tuple.sort g).surjective j
    exact ⟨i,rfl⟩
  have lip (i : Fin k) :
      h i ≤ i.val + 1 ∧ ∀ j : Fin k, j ≤ i → h i + j.val ≤ h j + i.val := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_cases hi : h i ≤ 1
      · refine ⟨by omega, fun j _ => ?_⟩
        have hj : 0 < h j := Nat.sub_pos_of_lt (pos j)
        omega
      obtain ⟨x,hx⟩ := hgap (A i) (by unfold h at hi; omega)
      obtain ⟨l,rfl⟩ := allA x (by unfold h at hi; omega)
      have hl : h l + 1 = h i := by unfold h at hi ⊢; omega
      have lt : l < i := lt_of_not_ge (fun h' => by have := nh h'; omega)
      obtain ⟨a,b⟩ := ih l lt
      refine ⟨by omega,fun j hj => ?_⟩
      rcases le_or_gt j l with jl|lj
      · have := b j jl
        omega
      · have := nh lj.le
        by_cases e : j = i
        · subst j; omega
        omega
  let s (i : Fin k) := i.val + 1 - h i
  have hs : Monotone s := by
    intro i j hij
    have := (lip j).2 i hij
    unfold s
    omega
  have sb (i) : s i ≤ i.val + 1 := Nat.sub_le _ _
  obtain ⟨p,hp⟩ := unit_interval_matching k s hs
  let B := (p.toEmbedding.trans A).trans mir.toEmbedding
  have ma (j) : d (B j) + h (p j) = (B j).val := by
    have := hm (A (p j))
    have := pos (p j)
    change d (mir (A (p j))) + (d (A (p j)) - (A (p j)).val) = (mir (A (p j))).val
    omega
  have ab (i j) : A i < B j := by
    have := ma j
    have : 0 < h (p j) := Nat.sub_pos_of_lt (pos _)
    exact ho _ _ (pos i) (by omega)
  apply unit_ballots_of_ordered_intervals n k k d A B (fun i j => (ab i j).ne) s
    (fun i => i.val+1) hs (fun _ _ ij => Nat.add_le_add_right ij 1) sb (fun i j _ _ => ab i j)
  · intro i
    have row : (Finset.univ.filter fun j : Fin k => s i ≤ j.val ∧ j.val < i.val+1).card =
        (Finset.Ico (s i) (i.val+1)).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2
      · intro _ _ _ _ e
        exact Fin.ext e
      · intro a ha
        obtain ⟨l,u⟩ := Finset.mem_Ico.mp ha
        exact ⟨⟨a,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,u⟩,rfl⟩
    rw [row,Nat.card_Ico]
    have hl := (lip i).1
    have := pos i
    unfold s h
    unfold h at hl
    omega
  · intro j
    rw [hp,show (p j).val + 1 - s (p j) = h (p j) by
        have := (lip (p j)).1
        unfold s
        omega]
    exact ma j
  · intro x a b
    apply le_antisymm (le_of_not_gt fun e => a (allA x e))
    apply le_of_not_gt
    intro gt
    obtain ⟨y,rfl⟩ := mir.surjective x
    have := hm y
    obtain ⟨i,rfl⟩ := allA y (by omega)
    obtain ⟨j,rfl⟩ := p.surjective i
    exact b ⟨j,rfl⟩
