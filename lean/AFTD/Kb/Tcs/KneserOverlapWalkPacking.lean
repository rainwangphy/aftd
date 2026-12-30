import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapCommonStep

/-!
# kneser_overlap_walk_packing

Topic: combinatorics   Node: d5059e040e8d

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Walk reduction for the case of one completely covered point. Tested the class bound in experiment 94490.

In a finite list of nonempty walk classes S(i), select subfamilies G(i). Each walk has nonnegative integer heights from time 0 through N, takes unit steps, and starts at zero and returns to zero at the left endpoint l(i). Suppose at any t with l(i) ≤ t and t+1 < r(i), for histories through t in classes i and j of equal current height, the fraction stepping up next for i is at most that for j, whenever j differs from i. Suppose any two selected walks from distinct classes have one strictly higher than the other at a time strictly inside its own interval. Then the sum of the selected fractions is at most one.
-/

open scoped Classical in
open Finset in
theorem kneser_overlap_walk_packing {ι Ω : Type*} [Fintype ι] {N : ℕ}
    (S G : ι → Finset Ω) (h : Ω → ℕ → ℕ) (l r : ι → ℕ)
    (nonempty : ∀ i, (S i).Nonempty) (sub : ∀ i, G i ⊆ S i)
    (start : ∀ i, ∀ w ∈ S i, h w 0 = 0 ∧ h w (l i) = 0)
    (step : ∀ i, ∀ w ∈ S i, ∀ t < N, h w (t+1) = h w t+1 ∨ h w t = h w (t+1)+1)
    (apart : ∀ i j, i ≠ j → ∀ u ∈ G i, ∀ v ∈ G j, ∃ t ≤ N,
      (l i < t ∧ t < r i ∧ h v t < h u t) ∨ (l j < t ∧ t < r j ∧ h u t < h v t)) :
    let C (i : ι) (t : ℕ) (w : Ω) :=
      (S i).filter fun v => ∀ k ∈ range (t+1), h v k = h w k
    let A (i : ι) (t : ℕ) (w : Ω) :=
      (C i t w).filter fun v => h v t < h v (t+1)
    (∀ i j, i ≠ j → ∀ t < N, l i ≤ t → t+1 < r i →
      ∀ u ∈ S i, ∀ v ∈ S j, h u t = h v t →
        (A i t u).card * (C j t v).card ≤ (A j t v).card * (C i t u).card) →
    (∑ i, ((G i).card : ℝ) / (S i).card) ≤ 1 := by
  classical
  intro C A order
  let g (i : ι) (w : Ω) : ℝ := if w ∈ G i then 1 else 0
  let avg (i : ι) (B : Finset Ω) := (∑ w ∈ B, g i w) / (B.card : ℝ)
  let cost := ∑ i, ((G i).card : ℝ) / (S i).card
  have mean (i : ι) : avg i (S i) = ((G i).card : ℝ) / (S i).card := by
    simp only [avg,g,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub i),
      sum_const,nsmul_eq_mul,mul_one]
  have mem (i t w v) : v ∈ C i t w ↔
      v ∈ S i ∧ ∀ k ≤ t, h v k = h w k := by
    simp [C]
  have self (i t w) (hw : w ∈ S i) : w ∈ C i t w :=
    (mem _ _ _ _).mpr ⟨hw,fun _ _ => rfl⟩
  have parity (i w) (hw : w ∈ S i) (t) (ht : t ≤ N) : h w t % 2 = t % 2 := by
    induction t with
    | zero => rw [(start i w hw).1]
    | succ t ih =>
      have := ih (by omega)
      rcases step i w hw t ht with e|e <;> omega
  have play (t : ℕ) (ht : t ≤ N) : ∃ p : ι → Ω, (∀ i, p i ∈ S i) ∧
      (∀ i j, i ≠ j → ∀ k ≤ t, l i < k → k < r i → h (p i) k ≤ h (p j) k) ∧
      cost ≤ ∑ i, avg i (C i t (p i)) := by
    induction t with
    | zero =>
      choose p hp using nonempty
      refine ⟨p,hp,fun i j _ k hk hl _ => by omega,?_⟩
      have c0 (i) : C i 0 (p i) = S i := by
        ext v
        rw [mem]
        exact ⟨And.left,fun hv => ⟨hv,fun k hk => by
          rw [show k = 0 by omega,(start i v hv).1,(start i (p i) (hp i)).1]⟩⟩
      simp only [cost,c0,mean,le_refl]
    | succ t ih =>
      obtain ⟨p,hp,below,paid⟩ := ih (by omega)
      let F (i) := C i t (p i)
      let B (i) := A i t (p i)
      obtain ⟨b,hb,mon,inc⟩ := kneser_overlap_common_step F B g
        (fun i => filter_subset _ _) (fun i => ⟨p i,self i t _ (hp i)⟩)
      let D (i) := if b i then B i else F i \ B i
      choose q hq using (show ∀ i, (D i).Nonempty from hb)
      have fork (i w) : w ∈ D i ↔
          w ∈ C i t (p i) ∧ (h w t < h w (t+1) ↔ b i = true) := by
        cases e : b i <;> simp [D,B,F,A,e] <;> tauto
      have same (i) := (mem i t (p i) (q i)).mp ((fork i (q i)).mp (hq i)).1
      have dir (i) := ((fork i (q i)).mp (hq i)).2
      have cont (i) : C i (t+1) (q i) = D i := by
        ext w
        rw [mem,fork,mem]
        constructor
        · rintro ⟨hw,he⟩
          refine ⟨⟨hw,fun k hk => (he k (by omega)).trans ((same i).2 k hk)⟩,?_⟩
          rw [he t (by omega),he (t+1) le_rfl]
          exact dir i
        rintro ⟨⟨hw,he⟩,hd⟩
        refine ⟨hw,fun k hk => ?_⟩
        by_cases le : k ≤ t
        · exact (he k le).trans ((same i).2 k le).symm
        rw [show k = t+1 by omega]
        have cmp := hd.trans (dir i).symm
        have e := (he t le_rfl).trans ((same i).2 t le_rfl).symm
        have s₁ := step i w hw t ht
        have s₂ := step i _ (same i).1 t ht
        omega
      refine ⟨q,fun i => (same i).1,?_,?_⟩
      · intro i j ne k hk hl hr
        by_cases prev : k ≤ t
        · rw [(same i).2 k prev,(same j).2 k prev]
          exact below i j ne k prev hl hr
        have eq : k = t+1 := by omega
        subst k
        have pre : h (p i) t ≤ h (p j) t := by
          by_cases z : l i = t
          · rw [← z,(start i _ (hp i)).2]
            exact Nat.zero_le _
          exact below i j ne t le_rfl (by omega) (by omega)
        have s₁ := step i _ (same i).1 t ht
        have s₂ := step j _ (same j).1 t ht
        have e₁ := (same i).2 t le_rfl
        have e₂ := (same j).2 t le_rfl
        have cmp : h (p i) t = h (p j) t →
            h (q i) t < h (q i) (t+1) → h (q j) t < h (q j) (t+1) :=
          fun e u => (dir j).mpr (mon i j
            (order i j ne t ht (by omega) hr _ (hp i) _ (hp j) e) ((dir i).mp u))
        have pi := parity i _ (hp i) t (by omega)
        have pj := parity j _ (hp j) t (by omega)
        omega
      · simp only [cont]
        exact paid.trans inc
  obtain ⟨p,hp,below,paid⟩ := play N le_rfl
  apply paid.trans
  have zero (i) (hz : ¬ ∃ w ∈ C i N (p i), w ∈ G i) : avg i (C i N (p i)) = 0 := by
    have h₀ : ∑ w ∈ C i N (p i), g i w = 0 :=
      sum_eq_zero fun w hw => if_neg fun h => hz ⟨w,hw,h⟩
    unfold avg
    rw [h₀,zero_div]
  by_cases hit : ∃ i, ∃ w ∈ C i N (p i), w ∈ G i
  · obtain ⟨i,u,hu,gu⟩ := hit
    have onlyi (j) (_ : j ∈ (univ : Finset ι)) (ne : j ≠ i) :
        avg j (C j N (p j)) = 0 := by
      apply zero
      rintro ⟨v,hv,gv⟩
      obtain ⟨k,hk,hk'⟩ := apart i j ne.symm u gu v gv
      rw [((mem _ _ _ _).mp hu).2 k hk,((mem _ _ _ _).mp hv).2 k hk] at hk'
      rcases hk' with ⟨hl,hr,lt⟩|⟨hl,hr,lt⟩
      · exact not_lt_of_ge (below i j ne.symm k hk hl hr) lt
      · exact not_lt_of_ge (below j i ne k hk hl hr) lt
    rw [sum_eq_single_of_mem i (mem_univ i) onlyi]
    have cp : 0 < ((C i N (p i)).card : ℝ) := by
      exact_mod_cast card_pos.mpr ⟨u,hu⟩
    apply (div_le_iff₀ cp).mpr
    rw [one_mul]
    calc
      _ ≤ ∑ _w ∈ C i N (p i), (1 : ℝ) := by
        refine sum_le_sum fun w _ => ?_
        simp only [g]
        split <;> norm_num
      _ = _ := by simp
  · rw [sum_eq_zero (fun i _ => zero i fun e => hit ⟨i,e⟩)]
    exact zero_le_one
