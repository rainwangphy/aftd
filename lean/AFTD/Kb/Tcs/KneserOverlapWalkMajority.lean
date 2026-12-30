import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapWalkPacking
import AFTD.Kb.Tcs.KneserOverlapIntervalBound

/-!
# kneser_overlap_walk_majority

Topic: combinatorics   Node: 7af5b470b1ae

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Walk reduction for the case of one completely covered point. Tested the class bound in experiment 94490.

Take finitely many nonempty classes of signed unit walks starting at zero with nonnegative class weights. Class i has a central interval from 2l(i) to 2r(i) within 0 to min(2k,N), returning to zero at the left end. All positive heights through N lie strictly inside. Reflection inside the interval, fixing all other heights, is realized by an involution on the class. For classes with disjoint interval interiors, at equal absolute heights and a step strictly into the first interval, assume the first class has no greater conditional probability of increasing absolute height given its own absolute history than the second given its history. If every pair of accepted walks, including identical ones, has positive sum at some time through N, then for positive k their total weight counting each class separately is at most the weight of walks positive at one common odd time from 1 to 2k−1.
-/

open scoped Classical in
open Finset in
theorem kneser_overlap_walk_majority {ι Ω : Type*} [Fintype ι] {N k : ℕ}
    (hk : 0 < k) (S : ι → Finset Ω) (H : Ω → ℕ → ℤ) (F : Ω → Prop) [DecidablePred F]
    (l r : ι → ℕ) (w : ι → ℝ) (flip : ι → Ω → Ω)
    (mass : ∀ i, 0 ≤ w i) (ne : ∀ i, (S i).Nonempty)
    (ends : ∀ i, l i ≤ r i ∧ r i ≤ k ∧ 2*r i ≤ N)
    (walk : ∀ i, ∀ x ∈ S i, H x 0 = 0 ∧ H x (2*l i) = 0 ∧
      (∀ t < N, H x (t+1) = H x t + 1 ∨ H x (t+1) = H x t - 1) ∧
      (∀ t ≤ N, 0 < H x t → 2*l i < t ∧ t < 2*r i))
    (sym : ∀ i, ∀ x ∈ S i, flip i x ∈ S i ∧ flip i (flip i x) = x ∧
      ∀ t ≤ N, H (flip i x) t =
        if 2*l i < t ∧ t < 2*r i then -H x t else H x t)
    (hit : ∀ i, ∀ x ∈ S i, F x → ∀ j, ∀ y ∈ S j, F y →
      ∃ t ≤ N, 0 < H x t + H y t) :
    let h (x : Ω) (t : ℕ) := (H x t).natAbs
    let C (i : ι) (t : ℕ) (x : Ω) :=
      (S i).filter fun y => ∀ u ∈ range (t+1), h y u = h x u
    let A (i : ι) (t : ℕ) (x : Ω) :=
      (C i t x).filter fun y => h y t < h y (t+1)
    (∀ i j, (r i ≤ l j ∨ r j ≤ l i) → ∀ t < N, 2*l i ≤ t → t+1 < 2*r i →
      ∀ x ∈ S i, ∀ y ∈ S j, h x t = h y t →
        (A i t x).card * (C j t y).card ≤ (A j t y).card * (C i t x).card) →
    ∃ t < k, (∑ i, w i * ((S i).filter F).card) ≤
      ∑ i, w i * ((S i).filter fun x => 0 < H x (2*t+1)).card := by
  classical
  intro h C A cmp
  let B (i) := (S i).filter F
  let G (i) := B i ∪ (B i).image (flip i)
  have bs (i) : B i ⊆ S i := filter_subset _ _
  have inside (i) : G i ⊆ S i := by
    intro v hv
    rcases mem_union.mp hv with h|h
    · exact bs i h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact (sym i x (bs i hx)).1
  have inj (i) : Set.InjOn (flip i) (S i) := by
    intro x hx y hy e
    exact (sym i x hx).2.1.symm.trans ((congrArg (flip i) e).trans (sym i y hy).2.1)
  have size (i) : (G i).card = 2 * (B i).card := by
    have dj : Disjoint (B i) ((B i).image (flip i)) := by
      rw [disjoint_left]
      intro y hy he
      obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      have xs := bs i hx
      obtain ⟨t,ht,lt⟩ := hit i x xs (mem_filter.mp hx).2 i _ (bs i hy) (mem_filter.mp hy).2
      rw [(sym i x xs).2.2 t ht] at lt
      split at lt
      · omega
      · have := (walk i x xs).2.2.2 t ht
        omega
    unfold G
    rw [card_union_of_disjoint dj,card_image_of_injOn ((inj i).mono (bs i)),two_mul]
  have orig (i v) (hv : v ∈ G i) :
      ∃ x ∈ S i, F x ∧ ∀ t ≤ N, h v t = h x t := by
    rcases mem_union.mp hv with hx|hy
    · exact ⟨v,bs i hx,(mem_filter.mp hx).2,fun _ _ => rfl⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    refine ⟨x,bs i hx,(mem_filter.mp hx).2,fun t ht => ?_⟩
    simp only [h,(sym i x (bs i hx)).2.2 t ht]
    split <;> simp
  let α (i) := ((G i).card : ℝ) / (S i).card
  let W (i) := w i * (S i).card / 2
  have empty (i) (e : r i < l i+1) : α i = 0 := by
    have e₀ : G i = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      obtain ⟨u,hu,fu,_⟩ := orig i x hx
      obtain ⟨t,ht,lt⟩ := hit i u hu fu i u hu fu
      have := (walk i u hu).2.2.2 t ht
      omega
    simp [α,e₀]
  have pack (D : Finset ι) (_ : ∀ i ∈ D, l i+1 ≤ r i)
      (disj : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → r i < l j+1 ∨ r j < l i+1) :
      (∑ i ∈ D, α i) ≤ 1 := by
    have ds (i j : ↥D) (e : i ≠ j) : r i ≤ l j ∨ r j ≤ l i := by
      have := disj _ i.property _ j.property (fun a => e (Subtype.ext a))
      omega
    have init (i : ↥D) (x) (hx : x ∈ S i) : h x 0 = 0 ∧ h x (2*l i) = 0 := by
      simp [h,(walk i x hx).1,(walk i x hx).2.1]
    have inc (i : ↥D) (x) (hx : x ∈ S i) (t) (ht : t < N) :
        h x (t+1) = h x t+1 ∨ h x t = h x (t+1)+1 := by
      have := (walk i x hx).2.2.1 t ht
      unfold h
      omega
    have apart (i j : ↥D) (e : i ≠ j) (x) (hx : x ∈ G i) (y) (hy : y ∈ G j) :
        ∃ t ≤ N, (2*l i < t ∧ t < 2*r i ∧ h y t < h x t) ∨
          (2*l j < t ∧ t < 2*r j ∧ h x t < h y t) := by
      obtain ⟨u,hu,fu,ux⟩ := orig i x hx
      obtain ⟨v,hv,fv,vy⟩ := orig j y hy
      obtain ⟨t,ht,lt⟩ := hit i u hu fu j v hv fv
      refine ⟨t,ht,?_⟩
      rw [ux t ht,vy t ht]
      have := ds i j e
      have a := (walk i u hu).2.2.2 t ht
      have b := (walk j v hv).2.2.2 t ht
      unfold h
      omega
    have result := kneser_overlap_walk_packing (N := N)
      (fun i : ↥D => S i) (fun i => G i) h (fun i => 2*l i) (fun i => 2*r i)
      (fun i => ne i) (fun i => inside i) init inc apart (fun i j e => cmp i j (ds i j e))
    change (∑ i : ↥D, α i) ≤ 1 at result
    simpa only [← attach_eq_univ, sum_attach] using result
  have lhs (i) : W i * α i = w i * (B i).card := by
    have hp : (0 : ℝ) < (S i).card := by exact_mod_cast card_pos.mpr (ne i)
    unfold W α
    rw [size]
    push_cast
    field_simp
  obtain ⟨j,hj,bound⟩ := kneser_overlap_interval_bound (n := k+1)
    (Nat.succ_pos _) (fun i => l i+1) r α W (fun i => Nat.lt_succ_of_le (ends i).2.1)
    empty (fun i => by unfold W; have := mass i; positivity) pack
  refine ⟨j-1,by omega,?_⟩
  simp only [lhs] at bound
  apply le_trans bound
  refine sum_le_sum fun i _ => ?_
  let u := 2*(j-1)+1
  let P := (S i).filter fun x => 0 < H x u
  let Q := (S i).filter fun x => H x u < 0
  have wi := mass i
  split
  · rename_i e
    have inside : 2*l i < u ∧ u < 2*r i := by unfold u; omega
    have un : u ≤ N := by have := ends i; omega
    have nz (x) (hx : x ∈ S i) : H x u ≠ 0 := by
      have parity (t : ℕ) (ht : t ≤ N) : H x t % 2 = (t : ℤ) % 2 := by
        induction t with
        | zero => simp [(walk i x hx).1]
        | succ t ih =>
          have := ih (by omega)
          have := (walk i x hx).2.2.1 t ht
          omega
      have e₁ := parity u un
      unfold u at *
      omega
    have le : Q.card ≤ P.card := by
      apply card_le_card_of_injOn (flip i) _ ((inj i).mono (filter_subset _ _))
      intro x hx
      obtain ⟨hx,lt⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(sym i x hx).1,by rw [(sym i x hx).2.2 u un,if_pos inside]; omega⟩
    have all : S i ⊆ P ∪ Q := by
      intro x hx
      have := nz x hx
      simp only [P,Q,mem_union,mem_filter,hx,true_and]
      omega
    have sc : (S i).card ≤ 2 * P.card := by
      have l₁ := card_le_card all
      have l₂ := card_union_le P Q
      omega
    have sc' : ((S i).card : ℝ) ≤ 2 * P.card := by exact_mod_cast sc
    change w i * (S i).card / 2 ≤ w i * P.card
    nlinarith [mul_le_mul_of_nonneg_left sc' wi]
  · exact mul_nonneg wi (Nat.cast_nonneg _)
