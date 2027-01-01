import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RankPairCycleAnchor
import AFTD.Kb.GameTheoryEconomics.RankPairSingleAnchor

/-!
# rank_pair_prefix_pivot

Topic: social_choice   Node: 7be6154e69a0

Provenance: helper lemma. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2, https://arxiv.org/pdf/2612.15764#page=17. A transfer for the integral binary X-ray method.

In two permutations A and B of the zero-based ranks, suppose the ranks at most b occur on the same set of rows in each and some row z has A(z)=0 and B(z)=b. One may transfer a unit of the pair sum from any row x to any row y using ranks at most b, preserving realizability by two rank permutations. The donor may lie outside that set. For b the largest rank all recipients are allowed.
-/

set_option maxHeartbeats 1600000
open Finset

theorem rank_pair_prefix_pivot (n : ℕ) (A B : Equiv.Perm (Fin n)) (x y z : Fin n)
    (b : ℕ) (lo : (A z).val = 0) (hi : (B z).val = b)
    (sect : ∀ i, (A i).val ≤ b ↔ (B i).val ≤ b) (early : (A y).val ≤ b) :
    ∃ E F : Equiv.Perm (Fin n), ∀ i,
      (E i).val + (F i).val + (if i = x then 1 else 0) =
      (A i).val + (B i).val + (if i = y then 1 else 0) := by
  classical
  let can (k : ℕ) := ∃ U W : Equiv.Perm (Fin n),
    (U z).val = 0 ∧ (W z).val = b ∧
    (∀ i, (U i).val ≤ b ↔ (W i).val ≤ b) ∧
    (∀ i, (U i).val + (W i).val = (A i).val + (B i).val) ∧
    (U y).val ≤ b ∧ min (U y).val (W y).val = k
  have start : ∃ k, can k := ⟨_,A,B,lo,hi,sect,fun _ => rfl,early,rfl⟩
  let k := Nat.find start
  obtain ⟨U,W,l,h,se,s,u,e⟩ := (show can k from Nat.find_spec start)
  have done (q : ∃ E F : Equiv.Perm (Fin n), ∀ i,
      (E i).val + (F i).val + (if i = x then 1 else 0) =
      (U i).val + (W i).val + (if i = y then 1 else 0)) :
      ∃ E F : Equiv.Perm (Fin n), ∀ i,
      (E i).val + (F i).val + (if i = x then 1 else 0) =
      (A i).val + (B i).val + (if i = y then 1 else 0) := by
    obtain ⟨E,F,p⟩ := q
    exact ⟨E,F,fun i => by rw [p,s]⟩
  by_cases zy : z = y
  · subst y
    exact done (rank_pair_single_anchor n U W x z l)
  let v (i) := W.symm (U i)
  let R (i) := ∃ t : ℕ, v^[t] y = i
  by_cases hit : R z
  · exact done (rank_pair_cycle_anchor n U W z y x l zy hit)
  have ry : R y := ⟨0,rfl⟩
  have closed (i j) (eq : U i = W j) (r : R i) : R j := by
    obtain ⟨t,ht⟩ := r
    exact ⟨t+1,by rw [Function.iterate_succ_apply',ht]; simp [v,eq]⟩
  have inv (i j) (eq : U i = W j) : R i ↔ R j := by
    have inj : Function.Injective v := W.symm.injective.comp U.injective
    let g (p : {i // R i}) : {i // R i} :=
      ⟨v p.val,closed _ _ (W.apply_symm_apply (U p.val)).symm p.property⟩
    have bi := Finite.injective_iff_bijective.mp (show Function.Injective g from
      fun a b ab => Subtype.ext (inj (congrArg Subtype.val ab)))
    refine ⟨closed i j eq,fun r => ?_⟩
    obtain ⟨p,hp⟩ := bi.2 ⟨j,r⟩
    have vw : v p.val = j := congrArg Subtype.val hp
    have pi : p.val = i := inj (by rw [vw]; simp [v,eq])
    rw [← pi]; exact p.property
  let D i := R i ∧ (W y).val < (U y).val
  have coh (i j) (eq : U i = W j) : D i ↔ D j := by simp only [D,inv i j eq]
  let H i := if D i then W i else U i
  let G i := if D i then U i else W i
  have hiH : Function.Injective H := by
    intro i j hij
    unfold H at hij
    split_ifs at hij with a c c
    · exact W.injective hij
    · exact (c ((coh j i hij.symm).mpr a)).elim
    · exact (a ((coh i j hij).mpr c)).elim
    · exact U.injective hij
  have hiG : Function.Injective G := by
    intro i j hij
    unfold G at hij
    split_ifs at hij with a c c
    · exact U.injective hij
    · exact (c ((coh i j hij).mp a)).elim
    · exact (a ((coh j i hij.symm).mp c)).elim
    · exact W.injective hij
  have Hz : (H z).val = 0 := by simp [H,D,hit,l]
  have Gz : (G z).val = b := by simp [G,D,hit,h]
  have hy : (H y).val = k := by
    simp only [H,D,ry,true_and]
    split <;> omega
  have cut (i) : (H i).val ≤ b ↔ (G i).val ≤ b := by
    unfold H G
    split
    · exact (se i).symm
    · exact se i
  have tot (i) : (H i).val + (G i).val = (A i).val + (B i).val := by
    rw [← s]
    unfold H G
    split <;> omega
  have p (i) (ne : i ≠ z) : 0 < (H i).val := by have := hiH.ne ne; omega
  have q (i) (ne : i ≠ z) (le : (H i).val ≤ b) : (G i).val < b := by
    have := hiG.ne ne
    have := (cut i).mp le
    omega
  let J (i) := i ≠ z ∧ (H i).val ≤ b
  let c (i) := if J i then (G i).val+1 else (H i).val
  let d (i) := if J i then (H i).val-1 else (G i).val
  have good (i) (j : J i) : 0 < c i ∧ c i ≤ b ∧ d i < b := by
    have := q i j.1 j.2
    have := p i j.1
    have := j.2
    simp only [c,d,if_pos j]; omega
  have outer (i) (j : ¬ J i) : i = z ∨ b < (H i).val ∧ b < (G i).val := by
    by_cases t : i = z
    · exact Or.inl t
    have := cut i
    unfold J at j
    exact Or.inr (by omega)
  have bad (i) (j : ¬ J i) : (c i = 0 ∧ d i = b) ∨ b < c i ∧ b < d i := by
    simp only [c,d,if_neg j]
    rcases outer i j with rfl|w
    · exact Or.inl ⟨Hz,Gz⟩
    · exact Or.inr w
  have ci : Function.Injective c := by
    intro i j a
    by_cases v : J i <;> by_cases w : J j
    · simp only [c,if_pos v,if_pos w] at a
      exact hiG (Fin.ext (by omega))
    · have := good _ v; have := bad _ w; omega
    · have := bad _ v; have := good _ w; omega
    · simp only [c,if_neg v,if_neg w] at a
      exact hiH (Fin.ext a)
  have di : Function.Injective d := by
    intro i j a
    by_cases v : J i <;> by_cases w : J j
    · simp only [d,if_pos v,if_pos w] at a
      have := p i v.1
      have := p j w.1
      exact hiH (Fin.ext (by omega))
    · have := good _ v; have := bad _ w; omega
    · have := bad _ v; have := good _ w; omega
    · simp only [d,if_neg v,if_neg w] at a
      exact hiG (Fin.ext a)
  let M (i) : Fin n := ⟨c i,by
    have := (W z).isLt
    have := (H i).isLt
    by_cases v : J i
    · have := good _ v; omega
    · simp only [c,if_neg v]; omega⟩
  let N (i) : Fin n := ⟨d i,by have := (G i).isLt; have := (H i).isLt; unfold d; split <;> omega⟩
  have im : Function.Injective M := fun _ _ a => ci (congrArg Fin.val a)
  have inn : Function.Injective N := fun _ _ a => di (congrArg Fin.val a)
  have jy : J y := ⟨Ne.symm zy,by omega⟩
  have lt : min (c y) (d y) < k := by
    have := p y jy.1
    rw [show d y = (H y).val-1 by exact if_pos jy]
    omega
  exfalso
  refine Nat.find_min start lt ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp im),
      Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inn),?_,?_,?_,?_,(good _ jy).2.1,rfl⟩
  · change c z = 0; simp [c,J,Hz]
  · change d z = b; simp [d,J,Gz]
  · intro i
    change c i ≤ b ↔ d i ≤ b
    by_cases v : J i
    · have := good _ v; omega
    · have := bad _ v; omega
  · intro i
    change c i + d i = _
    rw [← tot]
    by_cases v : J i
    · have := p i v.1
      simp only [c,d,if_pos v]
      omega
    · simp only [c,d,if_neg v]
