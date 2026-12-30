import AFTD.Prelude
import AFTD.Kb.Tcs.KneserWeightedWalkMajority

/-!
# kneser_overlap_fiber_majority

Topic: combinatorics   Node: 08cc298b906d

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Walk reduction for the case of one completely covered point. Tested the class bound in experiment 94490.

Consider a finite domain D with selected subset B. Each item determines a class and a walk, jointly identifying it. In each class the unit walks from zero through N end at a prescribed nonpositive height, and have prescribed zero times 2l≤2r≤2k≤N. Positive heights occur only strictly between those zeros. Every unit walk from zero preserving the two zeros, agreeing from N onward, and weakly decreasing exterior heights occurs in the same class. If the walks of every two selected items have positive sum at some time through N, then at some odd time from 1 to 2k−1 at least |B| items have positive height, for k positive.
-/

open Finset in
theorem kneser_overlap_fiber_majority {Ω ι : Type*} {N k : ℕ} (hk : 0 < k) (hN : 2*k ≤ N)
    (D B : Finset Ω) (sub : B ⊆ D) (T : Ω → ι) (P : Ω → ℕ → ℤ)
    (l r c : ι → ℕ)
    (inj : ∀ x ∈ D, ∀ y ∈ D, T x = T y → P x = P y → x = y)
    (walk : ∀ x ∈ D, l (T x) ≤ r (T x) ∧ r (T x) ≤ k ∧
      P x 0 = 0 ∧ P x (2*l (T x)) = 0 ∧ P x (2*r (T x)) = 0 ∧
      P x N = -(c (T x) : ℤ) ∧ (∀ t < N, P x (t+1) = P x t + 1 ∨ P x (t+1) = P x t - 1) ∧
      ∀ t ≤ N, 0 < P x t → 2*l (T x) < t ∧ t < 2*r (T x))
    (closed : ∀ x ∈ D, ∀ p : ℕ → ℤ,
      p 0 = 0 → p (2*l (T x)) = 0 → p (2*r (T x)) = 0 → (∀ t ≥ N, p t = P x t) →
      (∀ t < N, p (t+1) = p t + 1 ∨ p (t+1) = p t - 1) →
      (∀ t ≤ N, t ≤ 2*l (T x) ∨ 2*r (T x) ≤ t → p t ≤ P x t) →
      ∃ y ∈ D, T y = T x ∧ P y = p)
    (hit : ∀ x ∈ B, ∀ y ∈ B, ∃ t ≤ N, 0 < P x t + P y t) :
    ∃ t < k, B.card ≤ (D.filter fun x => 0 < P x (2*t+1)).card := by
  classical
  let I := D.image T
  let V (i : ↥I) := D.filter fun x => T x = i.val
  let S (i : ↥I) := (V i).image P
  let F (p : ℕ → ℤ) := p ∈ B.image P
  have lift (i : ↥I) : ∃ x ∈ D, T x = i.val := mem_image.mp i.property
  have sample (i : ↥I) (p) (hp : p ∈ S i) : ∃ x ∈ D, T x = i.val ∧ P x = p := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,rfl⟩
  have nonempty (i : ↥I) : (S i).Nonempty := by
    obtain ⟨x,hx,e⟩ := lift i
    exact ⟨P x,mem_image_of_mem _ (show x ∈ V i from mem_filter.mpr ⟨hx,e⟩)⟩
  have ends (i : ↥I) : l i ≤ r i ∧ r i ≤ k := by
    obtain ⟨x,hx,e⟩ := lift i
    rw [← e]
    exact ⟨(walk x hx).1,(walk x hx).2.1⟩
  have total (Q : (ℕ → ℤ) → Prop) [DecidablePred Q] :
      (∑ i : ↥I, (1 : ℝ) * ((S i).filter Q).card) =
      ((D.filter fun x => Q (P x)).card : ℝ) := by
    have im (i : ↥I) : (S i).filter Q = ((V i).filter fun x => Q (P x)).image P := by
      exact filter_image
    have size (i : ↥I) : ((S i).filter Q).card =
        ((D.filter fun x => Q (P x)).filter fun x => T x = i.val).card := by
      rw [im,card_image_of_injOn]
      · congr 1
        ext x
        simp [V,and_left_comm,and_comm]
      · intro x hx y hy hp
        obtain ⟨hx,ex⟩ := mem_filter.mp (mem_filter.mp hx).1
        obtain ⟨hy,ey⟩ := mem_filter.mp (mem_filter.mp hy).1
        exact inj x hx y hy (ex.trans ey.symm) hp
    have count := card_eq_sum_card_fiberwise (f := T)
      (s := D.filter fun x => Q (P x)) (t := I)
      (fun x hx => mem_image_of_mem T (mem_filter.mp hx).1)
    simp only [size,one_mul]
    rw [← Nat.cast_sum,← attach_eq_univ,sum_attach I (fun i => ((D.filter fun x => Q (P x)).filter fun a => T a = i).card),← count]
  have theorem' := kneser_weighted_walk_majority hk hN S
    (fun i => l i) (fun i => r i) (fun i => c i) (fun _ => 1) F
    (fun _ => zero_le_one) nonempty ends
    (by
      intro i p hp
      obtain ⟨x,hx,e,rfl⟩ := sample i p hp
      rw [← e]
      exact (walk x hx).2.2)
    (by
      intro i p hp v v0 vl vr eq step out
      obtain ⟨x,hx,e,rfl⟩ := sample i p hp
      rw [← e] at vl vr out
      obtain ⟨y,hy,ty,py⟩ := closed x hx v v0 vl vr eq step out
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,ty.trans e⟩,py⟩)
    (by
      intro i p hp fp j q hq fq
      obtain ⟨x,hx,rfl⟩ := mem_image.mp fp
      obtain ⟨y,hy,rfl⟩ := mem_image.mp fq
      exact hit x hx y hy)
  obtain ⟨t,ht,top⟩ := theorem'
  refine ⟨t,ht,?_⟩
  rw [total F,total (fun p => 0 < p (2*t+1))] at top
  refine le_trans (card_le_card (show B ⊆ D.filter (fun x => F (P x)) from ?_)) ?_
  · intro x hx
    exact mem_filter.mpr ⟨sub hx,mem_image_of_mem _ hx⟩
  · exact_mod_cast top
