import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsPathOfOrder
import AFTD.Kb.Tcs.PathAvoidanceBalancedPartition
import AFTD.Kb.Tcs.BinaryShiftGraphBounds
import AFTD.Kb.Tcs.BinaryShiftBoundary
import AFTD.Kb.Tcs.BinaryShiftCrossingCount
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# binary_shift_path_isolation_counterexamples

Topic: graphs   Node: 59d8411347ab

Provenance: original. Related work: OP-4818, Conjecture 1.2 and Problem 3.1 of arXiv:2612.48394, https://arxiv.org/pdf/2612.48394#page=4. Theorem 2.1 establishes the bound for paths on eight vertices. The proposed bound for all larger orders is a conjecture. Uses the binary shift graph and balanced depth-first search. The new step counts first entries using only three labels per center.

For every integer k at least 475 there exists a nonnegative integer i with 479 times 2 to the power i at most k+4 and k+4 strictly less than 958 times 2 to the power i, with the following properties. Set d = 18 + 2i. The simple undirected graph on length d binary words, with an edge between distinct words if one is obtained from the other by shifting left and appending a bit, is connected, has maximum degree at most four and is not isomorphic to the cycle on k+3 vertices. Writing m for its number of edges, no vertex set S with (k+4) times its size at most 2m has its closed neighborhoods meeting every path of order k. A path here is any injective sequence of k vertices with consecutive vertices adjacent. Chords are allowed.
-/

namespace BinaryShift
set_option maxHeartbeats 1200000

theorem below_pow (i : ℕ) : i < 2^i := by
  induction i with
  | zero => decide
  | succ i ih => rw [pow_succ]; omega

theorem interval (K : ℕ) (hk : 479 ≤ K) :
    ∃ i : ℕ, 479 * 2^i ≤ K ∧ K < 958 * 2^i := by
  have ex : ∃ i : ℕ, K < 958 * 2^i := by
    have h : K < 2^K := below_pow K
    exact ⟨K,by omega⟩
  let i := Nat.find ex
  refine ⟨i,?_,Nat.find_spec ex⟩
  by_cases h : i=0
  · simpa [h] using hk
  obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero h
  have lb := Nat.find_min ex (show j < i by omega)
  rw [e,pow_succ]
  omega

theorem dyadic (i : ℕ) :
    18+2*i-1 ≤ 17*2^i ∧ 2^(18+2*i) = 262144 * (2^i)^2 := by
  constructor
  · have h : i < 2^i := below_pow i
    omega
  rw [pow_add,show 2*i=i*2 by omega,pow_mul]
  rfl

theorem small {K q w : ℕ} (_pq : 0<q) (lo : 479*q ≤ K) (hi : K < 958*q)
    (cost : K*w ≤ 4*(262144*q^2)) :
    100000*(K+5*w) ≤ 4359*(262144*q) ∧
    100000*(K+3*w) ≤ 2688*(262144*q) := by
  have quad : K*K+479*q*(958*q) ≤ K*(958*q)+479*q*K := by
    zify at lo hi ⊢
    nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi.le)]
  have low := Nat.mul_le_mul_right q lo
  have pos : 0<K := by omega
  constructor
  · apply Nat.le_of_mul_le_mul_right _ pos
    nlinarith only [quad,low,cost,Nat.zero_le (q^2)]
  apply Nat.le_of_mul_le_mul_right _ pos
  nlinarith only [quad,low,cost,Nat.zero_le (q^2)]

theorem clash {K q n a w r d : ℕ}
    (pn : 0<n) (pq : 0<q) (en : n=262144*q^2) (dm : d-1 ≤ 17*q)
    (lo : 479*q ≤ K) (hi : K < 958*q) (cost : K*w ≤ 4*n)
    (large : n ≤ a+a+(K+5*w)) (smallr : r ≤ K+3*w)
    (cut : 2*(a*a) ≤ (d-1)*n*r) : False := by
  obtain ⟨s,t⟩ := small pq lo hi (w:=w) (by rwa [← en])
  have base : 262144*q*q = n := by rw [en]; ring
  have slim : 100000*(K+5*w) ≤ 4359*n := by
    rw [← base,← Nat.mul_assoc 4359]
    exact s.trans (Nat.le_mul_of_pos_right _ pq)
  have size : 95641*n ≤ 200000*a := by omega
  have rim : 100000*r*q ≤ 2688*n := by
    rw [← base,← Nat.mul_assoc 2688]
    exact Nat.mul_le_mul_right q ((Nat.mul_le_mul_left 100000 smallr).trans t)
  have bd := Nat.mul_le_mul_right (n*r) dm
  have cmp := Nat.mul_le_mul_left n rim
  have pow := Nat.pow_le_pow_left size 2
  have p : 0<n^2 := by positivity
  nlinarith only [pow,bd,cmp,p,cut]

end BinaryShift

set_option maxHeartbeats 1400000

theorem binary_shift_path_isolation_counterexamples (k : ℕ) (hk : 475 ≤ k) :
    ∃ i : ℕ, 479 * 2^i ≤ k+4 ∧ k+4 < 958 * 2^i ∧
      let d := 18+2*i
      (BinaryShift.graph d).Connected ∧
      (∀ x, (BinaryShift.graph d).degree x ≤ 4) ∧
      ¬ Nonempty (BinaryShift.graph d ≃g SimpleGraph.cycleGraph (k + 3)) ∧
      ¬ ∃ S : Finset (BinaryShift.Word d),
        (k + 4) * S.card ≤ 2 * (BinaryShift.graph d).edgeFinset.card ∧
        ∀ p : Fin k → BinaryShift.Word d,
          simple_graph_is_path_of_order (BinaryShift.graph d) k p →
            ∃ i : Fin k, ∃ v ∈ S, v = p i ∨ (BinaryShift.graph d).Adj v (p i) := by
  obtain ⟨i,lo,hi⟩ := BinaryShift.interval (k+4) (by omega)
  obtain ⟨dm,en⟩ := BinaryShift.dyadic i
  let d := 18+2*i
  have hd : 0<d := by unfold d; omega
  have pi : 0 < 2^i := by positivity
  obtain ⟨_,conn,deg,edges⟩ := binary_shift_graph_bounds d hd
  refine ⟨i,lo,hi,conn,deg,?_,?_⟩
  · rintro ⟨e⟩
    have cards := Fintype.card_congr e.toEquiv
    rw [BinaryShift.card_word,Fintype.card_fin] at cards
    have h : 2^i ≤ (2^i)^2 := by nlinarith
    change 2^d = 262144*(2^i)^2 at en
    change 2^d = k+3 at cards
    omega
  rintro ⟨S,cost,hp⟩
  obtain ⟨D,P,Q,sz,bnd,sub,entry⟩ := binary_shift_boundary d hd S
  obtain ⟨A,B,C,eq,short,tot,dis,off,da,db⟩ := path_avoidance_balanced_partition
    (BinaryShift.graph d) k (by omega) D (by
      intro p h
      obtain ⟨i,v,hv,e⟩ := hp p h
      exact ⟨i,sub v hv _ e⟩)
  have cut := binary_shift_crossing_count d A B D P Q dis off da db entry
  rw [BinaryShift.card_word] at tot
  rw [← eq] at cut
  have paid : (k+4) * S.card ≤ 4 * 2^d := by
    apply cost.trans
    change 2 * (BinaryShift.graph d).edgeFinset.card ≤ 4 * 2^d
    omega
  exact BinaryShift.clash (d:=d) (n:=2^d) (a:=A.card) (by positivity) pi en dm lo hi paid (by omega) (by omega) cut
