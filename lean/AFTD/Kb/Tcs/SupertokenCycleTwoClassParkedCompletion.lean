import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.SupertokenCycleClockwiseCompletionWithParkedLabels
import AFTD.Kb.Tcs.SupertokenCycleCounterclockwiseCompletionWithParkedLabels
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting

/-!
# supertoken_cycle_two_class_parked_completion

Topic: graphs   Node: de09b57180bb

Provenance: helper lemma. A serial two-class routing step for Conjecture 4.5 of arXiv:2611.06275.

If each direction has at most one source per site, clockwise destinations are also distinct, and each label has progress zero or one, first finish the clockwise class while parking the counterclockwise class, then finish the counterclockwise class while parking the clockwise class. The total length is the sum of the remaining route lengths.
-/

open SimpleGraph Finset Fin.CommRing

theorem supertoken_cycle_two_class_parked_completion (n k m : ℕ) [NeZero n]
    (hn : 2 ≤ n) (hm : 1 ≤ m) (mn : m < n)
    (x y : {f : Fin k → Fin n // ∀ v, (univ.filter fun i => f i=v).card ≤ 2})
    (A : Finset (Fin k)) (r : Fin k → ℕ)
    (small : ∀ i, r i ≤ 1)
    (pos : ∀ i ∈ A, y.val i=x.val i+((m-r i:ℕ):Fin n))
    (neg : ∀ i ∉ A, y.val i=x.val i-((m-r i:ℕ):Fin n))
    (srcA : ∀ i∈A, ∀ j∈A, x.val i=x.val j → i=j)
    (srcB : ∀ i∉A, ∀ j∉A, x.val i=x.val j → i=j)
    (dstA : ∀ i∈A, ∀ j∈A, y.val i=y.val j → i=j)
    (hole : ∃ v, (univ.filter fun i => x.val i=v).card < 2) :
    ∃ p : (supertoken_graph (cycleGraph n) k 2).Walk x y,
      p.length=∑ i, (m-r i) := by
  classical
  let B := univ \ A
  let W (i : Fin k) := if i∈A then y.val i else x.val i
  have wa (i) (hi : i∈A) : W i=y.val i := if_pos hi
  have wb (i) (hi : i∉A) : W i=x.val i := if_neg hi
  have aW (v) : TokenCycleBalanced.pop A W v ≤ 1 := by
    apply card_le_one.mpr; intro i hi j hj
    obtain ⟨ia,vi⟩ := mem_filter.mp hi
    obtain ⟨ja,vj⟩ := mem_filter.mp hj
    exact dstA i ia j ja (by rw [←wa i ia,←wa j ja,vi,vj])
  have bX (v) : TokenCycleBalanced.pop B x.val v ≤ 1 := by
    apply card_le_one.mpr; intro i hi j hj
    obtain ⟨ib,vi⟩ := mem_filter.mp hi
    obtain ⟨jb,vj⟩ := mem_filter.mp hj
    exact srcB i (mem_sdiff.mp ib).2 j (mem_sdiff.mp jb).2 (vi.trans vj.symm)
  have bW (v) : TokenCycleBalanced.pop B W v=TokenCycleBalanced.pop B x.val v := by
    apply congrArg Finset.card; ext i; by_cases ia : i∈A <;> simp [B,ia,W]
  let w : TokenCycleBalanced.C n k 2 := ⟨W,fun v => by
    change TokenCycleBalanced.pop univ W v ≤ 2
    rw [←TokenCycleBalanced.splitPop univ A (subset_univ _)]
    change _ + TokenCycleBalanced.pop B W v≤2
    rw [bW]; have := bX v; have := aW v; omega⟩
  have room : ∃ v, TokenCycleBalanced.pop univ w.val v<2 := by
    obtain ⟨v,hv⟩ := hole
    have hk : (∑ v, TokenCycleBalanced.pop univ x.val v) < ∑ _ : Fin n, 2 :=
      sum_lt_sum (fun i _ => x.property i) ⟨v,mem_univ _,hv⟩
    rw [TokenCycleLayers.sumPop] at hk
    by_contra! none
    have bad := sum_le_sum (fun v (_ : v∈(univ : Finset (Fin n))) => none v)
    rw [TokenCycleLayers.sumPop] at bad
    omega
  have ord (i j : Fin k) (s t : Fin n) (ne : s≠t) : r j≤r i+(s-t).val := by
    have nz : (s-t).val ≠ 0 := fun h => ne (sub_eq_zero.mp (Fin.ext h))
    have := small j; omega
  obtain ⟨p,hp⟩ := supertoken_cycle_clockwise_completion_with_parked_labels n k 2 m hn mn x w A r
    (fun i _ => (small i).trans hm) (fun i _ j _ ne => ord i j _ _ ne.symm)
    (fun i hi => (wa i hi).trans (pos i hi)) (fun i hi => (wb i hi).symm)
    (by
      intro v
      have h := bX v
      have eq : (univ.filter fun i => i∉A ∧ x.val i=v)=B.filter (fun i => x.val i=v) := by ext i; simp [B]
      rw [eq]; exact Nat.lt_succ_of_le h) hole
  obtain ⟨q,hq⟩ := supertoken_cycle_counterclockwise_completion_with_parked_labels n k 2 m hn mn w y B r
    (fun i _ => (small i).trans hm) (fun i _ j _ ne => ord i j _ _ ne)
    (by intro i ib; have ia := (mem_sdiff.mp ib).2; change y.val i=W i-_; rw [wb i ia]; exact neg i ia)
    (by intro i ib; exact wa i (by simpa [B] using ib))
    (by
      intro v
      have eq : (univ.filter fun i => i∉B ∧ w.val i=v)=A.filter (fun i => W i=v) := by ext i; simp [B,w]
      rw [eq]; exact Nat.lt_succ_of_le (aW v)) room
  refine ⟨p.append q,?_⟩
  rw [Walk.length_append,hp,hq,add_comm]
  exact sum_sdiff (subset_univ A)
