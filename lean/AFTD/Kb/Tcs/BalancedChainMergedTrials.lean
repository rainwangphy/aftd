import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainMergedWindow
import AFTD.Kb.Tcs.BalancedChainReuseCount

/-!
# balanced_chain_merged_trials

Topic: combinatorics   Node: 910ebc42e643

Provenance: original. Related work: Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

For any natural C,N there is a positive d at least N such that no collection of at most Cd trials on 2d sites with at most Cd² distinct listed pairs can serve all half-sets. Each trial lists two families of subsets per time, charging every pair in their Cartesian product, with duplicates across trials counted once. A half-set is served by a single trial if each family supplies an increasing sequence of prefixes of the prescribed sizes from 0 to d, with disjoint prefixes and unions meeting that half-set in exactly the current time at every step.
-/

open Finset in
set_option maxHeartbeats 3300000 in
theorem balanced_chain_merged_trials (C N : ℕ) :
    ∃ d : ℕ, N ≤ d ∧ 0 < d ∧ ∀ {ι : Type} (I : Finset ι)
      (A B : ι → ℕ → Finset (Finset (Fin (2*d))))
      (E : Finset (Finset (Fin (2*d)) × Finset (Fin (2*d)))),
      I.card ≤ C*d → E.card ≤ C*d^2 →
      (∀ r ∈ I, ∀ i ≤ d, A r i ×ˢ B r i ⊆ E) →
      ∃ Y : Finset (Fin (2*d)), Y.card = d ∧
        ¬ ∃ r ∈ I, ∃ a b : ℕ → Finset (Fin (2*d)), Monotone a ∧ Monotone b ∧
          ∀ i ≤ d, a i ∈ A r i ∧ b i ∈ B r i ∧ (Y ∩ (a i ∪ b i)).card = i ∧
            (a i).card = i ∧ (b i).card = i ∧ Disjoint (a i) (b i) := by
  classical
  let K := 3072*C
  obtain ⟨L,M,lp,mp,block⟩ := balanced_chain_merged_window K
  obtain ⟨p,ge,prime⟩ := Nat.exists_infinite_primes (N+16*(3*M*L+2))
  letI : Fact p.Prime := ⟨prime⟩
  let h := p/16
  let t := 8*h
  let d := p+t
  have hp : 0 < h := by unfold h; omega
  have tp : p ≤ 3*t := by unfold t h; omega
  have short : 3*M*L ≤ h := by unfold h; omega
  have large : 16*h ≤ p := by unfold h; omega
  have small : d ≤ 32*h := by unfold d t; unfold t at tp; omega
  refine ⟨d,by unfold d; omega,by unfold d; omega,?_⟩
  intro ι I A B E num cost full
  by_contra! all
  let w := fun e : Finset (Fin (2*d)) × Finset (Fin (2*d)) => e.1.card
  let V := fun r j => E.filter (fun e => ∃ i : ℕ, w e = 11*h+r+(3*j+i)*L ∧ i ≤ 2)
  have enough : I.card ≤ K*h := by
    calc
      _ ≤ C*d := num
      _ ≤ C*(32*h) := Nat.mul_le_mul_left _ small
      _ ≤ C*(3072*h) := Nat.mul_le_mul_left _ (by omega)
      _ = K*h := by unfold K; ring
  have major (r : ℕ) (hr : r ∈ range h) :
      K*h*M < ∑ j ∈ range M, (V r j).card := by
    have lt := mem_range.mp hr
    let k := 11*h+r
    let q := fun c => k+c*L
    let A' := fun a c => (A a (q c)).filter (fun S => S.card = q c)
    let B' := fun a c => B a (q c)
    have top : k+3*M*L+3*h ≤ p := by unfold k; omega
    have low : t+3*h ≤ k := by unfold t k; omega
    have ok (c) (lc : c < 3*M) : q c ≤ d := by
      have := Nat.mul_le_mul_right L lc.le
      unfold q d
      omega
    apply block hp tp (by unfold t; omega : h ≤ t) (by omega) low top I A' B' (V r) enough
    · intro a ha j hj i hi e he
      obtain ⟨x,y⟩ := mem_product.mp he
      obtain ⟨u,eq⟩ := mem_filter.mp x
      exact mem_filter.mpr ⟨full a ha _ (ok _ (by omega : 3*j+i < 3*M))
        (mem_product.mpr ⟨u,y⟩),i,eq,hi⟩
    intro Y cy
    obtain ⟨a,ha,x,y,mx,my,good⟩ := all Y cy
    have mq : Monotone q := fun _ _ l => Nat.add_le_add_left (Nat.mul_le_mul_right L l) k
    refine ⟨a,ha,x ∘ q,y ∘ q,mx.comp mq,my.comp mq,?_⟩
    intro c hc
    obtain ⟨hx,hy,b,cx,cy',dis⟩ := good _ (ok c hc)
    exact ⟨mem_filter.mpr ⟨hx,cx⟩,hy,b,cx,cy',dis⟩
  have low := sum_lt_sum_of_nonempty (show (range h).Nonempty from ⟨0,mem_range.mpr hp⟩) major
  rw [sum_const,card_range,smul_eq_mul] at low
  have high : 3*E.card ≤ K*h*h := by
    calc
      _ ≤ 3*(C*d^2) := Nat.mul_le_mul_left _ cost
      _ ≤ 3*(C*(32*h)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left small 2))
      _ = _ := by unfold K; ring
  apply low.not_ge
  calc
    _ ≤ M*(3*E.card) := balanced_chain_reuse_count E w L M h (11*h)
    _ ≤ M*(K*h*h) := Nat.mul_le_mul_left _ high
    _ = _ := by ring
