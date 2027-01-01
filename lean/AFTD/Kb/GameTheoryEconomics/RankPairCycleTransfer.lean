import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RankPairCycleColors
import AFTD.Kb.GameTheoryEconomics.UnitRankColorPairs
import AFTD.Kb.GameTheoryEconomics.UnitRankAugmentSet

/-!
# rank_pair_cycle_transfer

Topic: social_choice   Node: 7dcd45b45bbc

Provenance: original. Related work: OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2, https://arxiv.org/pdf/2612.15764#page=17. Two-permutation analogue of the three-permutation transfer. The restriction to the same cycle concerns the relative permutation. It does not require distinct sums. See also the binary X-ray problem https://math.mit.edu/~apost/papers/xray.pdf#page=9 and the two-permutation sum problem in arXiv:1105.5667.

Let A,B be two permutations of zero through n−1. Suppose distinct rows x,y are in the same cycle of the permutation sending i to the row whose B rank equals A(i). There exist two permutations C,D whose sum at every row agrees with A+B except for a decrease of one at x and an increase of one at y. No inequality between the two sums is required.
-/

open Finset

theorem rank_pair_cycle_transfer (n : ℕ) (A B : Equiv.Perm (Fin n)) (x y : Fin n)
    (xy : x ≠ y) (path : ∃ k : ℕ, (fun i => B.symm (A i))^[k] y = x) :
    ∃ C D : Equiv.Perm (Fin n), ∀ i,
      (C i).val + (D i).val + (if i = x then 1 else 0) =
      (A i).val + (B i).val + (if i = y then 1 else 0) := by
  classical
  obtain ⟨R,L,orig,dif,inj,fresh,cover⟩ := rank_pair_cycle_colors n A B x y xy path
  let O := univ.filter fun i => i ≠ x ∧ i ≠ y
  have om (i) : i ∈ O ↔ i ≠ x ∧ i ≠ y := by simp [O]
  obtain ⟨s,t,V,src,vo,ps,pt,last,stop,keep,eq⟩ := unit_rank_augment_set n O R L
    (fun i hi j hj e => inj ((om i).mp hi) ((om j).mp hj) e)
    (A x).val (B x).val (fun h => dif (Fin.ext h))
    (fun i hi => fresh _ ((om i).mp hi).1 ((om i).mp hi).2)
  have tn : t < n := by
    rcases last with e|⟨i,_,e⟩
    · omega
    rcases orig i with h|h <;> omega
  have dst : t-1 = (A y).val ∨ t-1 = (B y).val := by
    rcases cover ⟨t-1,by omega⟩ with h|h|⟨i,ix,iy,h⟩
    · exact Or.inl (congrArg Fin.val h)
    · exact Or.inr (congrArg Fin.val h)
    · change L i = t-1 at h
      exact (stop i ((om i).mpr ⟨ix,iy⟩) (by omega)).elim
  let u := (A x).val+(B x).val-s
  let v := (A y).val+(B y).val-(t-1)
  have hs (f : ℕ → ℤ) : f s + f u = f (A x).val + f (B x).val := by
    rcases src with h|h <;> simp [u,h,add_comm]
  have ht (f : ℕ → ℤ) : f (t-1) + f v = f (A y).val + f (B y).val := by
    rcases dst with h|h <;> simp [v,h,add_comm]
  let T (i) : Fin 2 → ℕ := if i = x then ![s-1,u] else if i = y then ![t,v] else
    if i ∈ V then ![R i-1,L i+1] else ![R i,L i]
  have pool (f : ℕ → ℤ) : (∑ i, ∑ a, f (T i a)) = 2 * ∑ j : Fin n, f j.val := by
    let g (m : ℕ) := f (m-1) - f m
    have delta (i) : (∑ a, f (T i a)) - (f (A i).val + f (B i).val) =
        (if i = x then g s else 0) - (if i = y then g t else 0) +
        (if i ∈ V then g (R i) - g (L i+1) else 0) := by
      have no (hi : i ∈ V) := (om i).mp (vo hi)
      by_cases ix : i = x
      · subst i
        have vx : x ∉ V := fun h => (no h).1 rfl
        simp [T,xy,vx,Fin.sum_univ_two,g]
        <;> have := hs f <;> omega
      by_cases iy : i = y
      · subst i
        have vy : y ∉ V := fun h => (no h).2 rfl
        simp [T,ix,vy,Fin.sum_univ_two,g]
        <;> have := ht f <;> omega
      have hi : f (A i).val + f (B i).val = f (R i) + f (L i) := by
        rcases orig i with h|h <;> simp [h,add_comm]
      rw [hi]
      by_cases iv : i ∈ V <;> simp [T,ix,iy,iv,Fin.sum_univ_two,g] <;> ring
    have q := sum_congr (s₁:=univ) rfl (fun i _ => delta i)
    simp only [sum_sub_distrib,sum_add_distrib,sum_ite_eq',mem_univ,if_true,← sum_filter,
      filter_mem_eq_inter,univ_inter] at q
    have a : ∑ i, f (A i).val = ∑ j : Fin n, f j.val := Equiv.sum_comp A (fun j => f j.val)
    have b : ∑ i, f (B i).val = ∑ j : Fin n, f j.val := Equiv.sum_comp B (fun j => f j.val)
    rw [a,b] at q
    have r := eq g
    omega
  obtain ⟨C,P,dec⟩ := unit_rank_color_pairs n T pool
  refine ⟨P 0,P 1,fun i => ?_⟩
  have h : (P 0 i).val + (P 1 i).val = ∑ a, T i a := by
    rw [← Equiv.sum_comp (C i) (T i),Fin.sum_univ_two,dec,dec]
  rw [h]
  clear last path fresh cover hs ht pool eq inj stop dif h dec
  by_cases ix : i = x
  · subst i
    simp [T,xy,Fin.sum_univ_two,u]
    <;> omega
  by_cases iy : i = y
  · subst i
    simp [T,ix,Fin.sum_univ_two,v]
    <;> omega
  have same : R i + L i = (A i).val + (B i).val := by rcases orig i with h|h <;> omega
  by_cases iv : i ∈ V
  · have := (keep i iv).1
    simp [T,ix,iy,iv,Fin.sum_univ_two]
    <;> omega
  simp [T,ix,iy,iv,Fin.sum_univ_two,same]
