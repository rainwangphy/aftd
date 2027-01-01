import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.UnitRankColorPairs
import AFTD.Kb.GameTheoryEconomics.UnitRankAugmentSet
import AFTD.Kb.GameTheoryEconomics.RankPairCycleColors
import AFTD.Kb.GameTheoryEconomics.RankPairSingleAnchor

/-!
# rank_pair_cycle_anchor

Topic: social_choice   Node: 5a5840717904

Provenance: helper lemma. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2, https://arxiv.org/pdf/2612.15764#page=17. A transfer for the integral binary X-ray method.

If row x receives first rank zero in two rank permutations A,B and a distinct row y lies on its cycle under the inverse of B composed with A, the sum at y can receive a unit from any row w, preserving a realization by two permutations.
-/

open Finset

theorem rank_pair_cycle_anchor (n : ℕ) (A B : Equiv.Perm (Fin n)) (x y w : Fin n) (hx : (A x).val = 0)
    (xy : x ≠ y) (path : ∃ k : ℕ, (fun i => B.symm (A i))^[k] y = x) :
    ∃ C D : Equiv.Perm (Fin n), ∀ i,
      (C i).val + (D i).val + (if i = w then 1 else 0) =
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

  have tr (i) : (P 0 i).val + (P 1 i).val + (if i = x then 1 else 0) =
      (A i).val + (B i).val + (if i = y then 1 else 0) := by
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

  have ux : u = 0 := by rcases src with h|h <;> unfold u <;> omega
  let j := (C x).symm 1
  have z : (P j x).val = 0 := by
    rw [← dec,show C x j = 1 from (C x).apply_symm_apply _]
    simp [T,ux]
  have finish (U W : Equiv.Perm (Fin n)) (u0 : (U x).val = 0)
      (q : ∀ i, (U i).val + (W i).val = (P 0 i).val + (P 1 i).val) :
      ∃ E F : Equiv.Perm (Fin n), ∀ i,
        (E i).val + (F i).val + (if i = w then 1 else 0) =
        (A i).val + (B i).val + (if i = y then 1 else 0) := by
    obtain ⟨E,F,r⟩ := rank_pair_single_anchor n U W w x u0
    refine ⟨E,F,fun i => ?_⟩
    rw [r,q,tr]
  have e : j = 0 ∨ j = 1 := by omega
  rcases e with e|e
  · rw [e] at z
    exact finish (P 0) (P 1) z (fun _ => rfl)
  · rw [e] at z
    exact finish (P 1) (P 0) z (fun _ => Nat.add_comm _ _)
