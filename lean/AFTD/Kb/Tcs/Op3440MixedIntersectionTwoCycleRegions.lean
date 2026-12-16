import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440TwoRegionTreeBudget
import AFTD.Kb.Tcs.Op3440MixedIntersectionConnectedCycleRemainder
import AFTD.Kb.Tcs.Op3440ExteriorCycleEdgeBudget
import AFTD.Kb.Tcs.Op3440ExteriorPathEdgeBudget
import AFTD.Kb.Tcs.Op3440SuccessiveTailAttachments
import AFTD.Kb.Tcs.Op3440KConnectedLongestCycleLengthGt
import AFTD.Kb.Tcs.Op3440LongestCycleLengthLeLongestPathLengthAddOne
import AFTD.Kb.Tcs.Op3440BinaryCutBudget
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.Bit
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Support

/-!
# op3440_mixed_intersection_two_cycle_regions

Topic: graphs   Node: 3c5de6176d8a

Provenance: original. Related work: OP-3440, arXiv:2612.14683, Conjecture 1 and Theorem 1. The paper proves the unrestricted statement through connectivity seven. Compare the one-component condition in op3440_mixed_intersection_connected_cycle_remainder and the individual exterior path comparison of arXiv:2611.07145, Lemma 7.

Let k be a natural number at least two, G a finite simple k-connected graph, P any simple path of maximum length over all endpoints, and C any simple cycle of maximum length over all base vertices. Suppose no edge traversed by C has both endpoints on P. Also suppose that among any three vertices of C outside P there are two joined by a walk in G with every vertex outside P. The three vertices need not be distinct, and a walk of length zero is allowed. Then at least k vertices belong to both P and C.
-/

set_option maxHeartbeats 3000000
set_option maxHeartbeats 3000000
namespace OP3440.Ports
open SimpleGraph SimpleGraph.Walk Finset Forest
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V} {P : G.Walk u v}
lemma trail_xor (h : P.IsTrail) (L : V → Bool) :
    (∑ e ∈ P.edges.toFinset, toll L e) % 2 = OP3440.Forest.bit (L u) (L v) := by
  induction P with
  | nil => simp [OP3440.Forest.bit]
  | @cons x y z a q ih =>
    have hn := h.edges_nodup
    rw [edges_cons,List.nodup_cons] at hn
    rw [edges_cons,List.toFinset_cons,sum_insert (by simpa using hn.1)]
    have hq := ih h.of_cons
    change (OP3440.Forest.bit (L x) (L y) + _) % 2 = _
    have he : ∀ d e f : Bool, (OP3440.Forest.bit d e + OP3440.Forest.bit e f) % 2 = OP3440.Forest.bit d f := by unfold OP3440.Forest.bit; decide
    rw [← he (L x) (L y) (L z)]
    omega

lemma outside_parity {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u : V} (P : G.Walk u u) (h : P.IsTrail) (X : Set V)
    (Y : Finset V) (ho : ∀ x ∈ Y, x ∉ X)
    (hb : ∀ x y, P.toSubgraph.Adj x y → x ∉ X → y ∈ X → x ∈ Y)
    (N : V → Finset V) (hn : ∀ x ∈ Y, ∀ z, z ∈ N x ↔ P.toSubgraph.Adj x z ∧ z ∈ X)
    (E : Finset (Sym2 V)) (he : ∀ x y, s(x,y) ∈ E ↔ P.toSubgraph.Adj x y ∧ x ∈ X ∧ y ∈ X)
    (L : V → Bool) (b : Bool) :
    ((∑ x ∈ Y, ∑ z ∈ N x, OP3440.Forest.bit (L z) b) + ∑ e ∈ E, OP3440.Forest.toll L e) % 2 = 0 := by
  classical
  let M x := if x ∈ X then L x else b
  let F (e : Sym2 V) (x : V) (z : V) := if e = s(x,z) then OP3440.Forest.bit (L z) b else 0
  have hn' (x) (hx : x ∈ Y) (z) (hz : z ∈ N x) := And.intro (ho x hx) (((hn x hx z).mp hz).2)
  have h0 (x y) (hxy : x ∈ X ↔ y ∈ X) :
      (∑ a ∈ Y, ∑ z ∈ N a, F s(x,y) a z) = 0 := by
    apply sum_eq_zero
    intro a ha
    apply sum_eq_zero
    intro z hz
    have hh := hn' a ha z hz
    unfold F
    apply if_neg
    intro e
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
  have eq (e) (h' : e ∈ P.edges.toFinset) :
      OP3440.Forest.toll M e = (∑ x ∈ Y, ∑ z ∈ N x, F e x z) + if e ∈ E then OP3440.Forest.toll L e else 0 := by
    obtain ⟨x,y⟩ := e
    have ha : P.toSubgraph.Adj x y := adj_toSubgraph_iff_mem_edges.mpr (List.mem_toFinset.mp h')
    change OP3440.Forest.bit (M x) (M y) = _
    change OP3440.Forest.bit (M x) (M y) = (∑ a ∈ Y, ∑ z ∈ N a, F s(x,y) a z) +
      if s(x,y) ∈ E then OP3440.Forest.toll L s(x,y) else 0
    by_cases hx : x ∈ X
    · by_cases hy : y ∈ X
      · rw [h0 x y (by simp [hx,hy]),if_pos ((he _ _).mpr ⟨ha,hx,hy⟩),zero_add]
        simp only [M,if_pos hx,if_pos hy]
        rfl
      have hyy := hb y x ha.symm hy hx
      rw [if_neg (fun h => hy ((he _ _).mp h).2.2),add_zero,Sym2.eq_swap]
      simpa only [M,if_pos hx,if_neg hy,F] using
        (toll_single L b X Y N hn' hyy ((hn y hyy x).mpr ⟨ha.symm,hx⟩)).symm
    by_cases hy : y ∈ X
    · have hxx := hb x y ha hx hy
      rw [if_neg (fun h => hx ((he _ _).mp h).2.1),add_zero]
      simp only [M,if_neg hx,if_pos hy]
      rw [show OP3440.Forest.bit b (L y) = OP3440.Forest.bit (L y) b by simp only [OP3440.Forest.bit,eq_comm]]
      exact (toll_single L b X Y N hn' hxx ((hn x hxx y).mpr ⟨ha,hy⟩)).symm
    rw [h0 x y (by simp [hx,hy])]
    rw [if_neg (fun h => hx ((he _ _).mp h).2.1)]
    simp [M,hx,hy,OP3440.Forest.bit]
  have ht := trail_xor h M
  rw [sum_congr rfl eq,sum_add_distrib,← sum_filter] at ht
  have hs : (P.edges.toFinset.filter fun e => e ∈ E) = E := by
    ext e
    obtain ⟨x,y⟩ := e
    rw [mem_filter]
    exact and_iff_right_of_imp (fun he' =>
      List.mem_toFinset.mpr (adj_toSubgraph_iff_mem_edges.mp (((he x y).mp he').1)))
  rw [hs,sum_comm] at ht
  have ht' (x) (hx : x ∈ Y) :
      (∑ e ∈ P.edges.toFinset, ∑ z ∈ N x, F e x z) = ∑ z ∈ N x, OP3440.Forest.bit (L z) b := by
    rw [sum_comm]
    apply sum_congr rfl
    intro z hz
    have hm : s(x,z) ∈ P.edges.toFinset :=
      List.mem_toFinset.mpr (adj_toSubgraph_iff_mem_edges.mp (((hn x hx z).mp hz).1))
    unfold F
    rw [sum_ite_eq',if_pos hm]
  rw [sum_congr rfl ht'] at ht
  simpa [Forest.bit] using ht

end OP3440.Ports

namespace OP3440.Ports
open SimpleGraph SimpleGraph.Walk Finset Forest
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {u v w : V}
    {P : G.Walk u v} {C : G.Walk w w} {E : Finset (Sym2 V)} {S : Finset V}

lemma markParity (hC : C.IsCycle)
    (hs : ∀ x, x ∈ S ↔ x ∈ P.support ∧ x ∈ C.support)
    (hE : ∀ x y, s(x,y) ∈ E ↔ C.toSubgraph.Adj x y ∧ x ∉ P.support ∧ y ∉ P.support)
    {A B : V → V} (hp : ∀ x ∈ S, A x ≠ B x ∧
      ∀ z, C.toSubgraph.Adj x z ↔ z = A x ∨ z = B x)
    (hout : ∀ x ∈ S, ∀ z, C.toSubgraph.Adj x z → z ∉ P.support)
    (L : V → Bool) :
    ((∑ x ∈ S, (Forest.bit (L (A x)) false + Forest.bit (L (B x)) false)) +
      ∑ i ∈ E, toll L i) % 2 = 0 := by
  classical
  let X := {x | x ∉ P.support}
  let N (x : V) : Finset V := {A x,B x}
  have hn (x) (hx : x ∈ S) (z) : z ∈ N x ↔ C.toSubgraph.Adj x z ∧ z ∈ X := by
    change z ∈ N x ↔ C.toSubgraph.Adj x z ∧ z ∉ P.support
    rw [and_iff_left_of_imp (hout _ hx _), (hp x hx).2]
    simp [N]
  have ht := outside_parity C hC.isTrail X S
    (fun x hx h => h ((hs _).mp hx).1)
    (fun x y ha hx _ => (hs x).mpr ⟨not_not.mp hx,mem_support_of_adj_toSubgraph ha⟩)
    N hn E hE L false
  have eq (x) (hx : x ∈ S) :
      ∑ z ∈ N x, Forest.bit (L z) false =
        Forest.bit (L (A x)) false + Forest.bit (L (B x)) false := by
    unfold N
    rw [sum_pair (hp x hx).1]
  rw [sum_congr rfl eq] at ht
  exact ht

lemma touchBoth (hC : C.IsCycle)
    (hs : ∀ x, x ∈ S ↔ x ∈ P.support ∧ x ∈ C.support)
    {A B : V → V} (hp : ∀ x ∈ S, A x ≠ B x ∧
      ∀ z, C.toSubgraph.Adj x z ↔ z = A x ∨ z = B x)
    (hout : ∀ x ∈ S, ∀ z, C.toSubgraph.Adj x z → z ∉ P.support)
    (col : V → Bool) (hc : ∀ x y, C.toSubgraph.Adj x y → x ∉ P.support → y ∉ P.support → col x = col y)
    {a b : V} (ha : a ∈ C.support) (ha' : a ∉ P.support)
    (hb : b ∈ C.support) (hb' : b ∉ P.support) (hne : col a ≠ col b) :
    0 < ∑ x ∈ S, Forest.bit (col (A x)) (col (B x)) := by
  by_contra! h
  let F (z) := if z ∈ P.support then col (A z) else col z
  have eq (x) (hx : x ∈ S) : col (A x) = col (B x) := by
    by_contra he
    have h1 := (single_le_sum (f := fun x => Forest.bit (col (A x)) (col (B x)))
      (fun _ _ => Nat.zero_le _) hx).trans h
    rw [Forest.bit,if_neg he] at h1
    omega
  have out (x y) (hx : x ∈ P.support) (hxy : (tour C).Adj x y) : F x = F y := by
    have hx' := (hs x).mpr ⟨hx,mem_support_of_adj_toSubgraph hxy⟩
    simp only [F,if_pos hx,if_neg (hout x hx' y hxy)]
    rcases (hp x hx').2 y |>.mp hxy with rfl|rfl
    · rfl
    exact eq x hx'
  have adj (x y) (hxy : (tour C).Adj x y) : F x = F y := by
    by_cases hx : x ∈ P.support
    · exact out x y hx hxy
    by_cases hy : y ∈ P.support
    · exact (out y x hy hxy.symm).symm
    simpa [F,hx,hy] using hc x y hxy hx hy
  obtain ⟨q⟩ := tour_conn ha hb
  have h1 := along (R := fun v => F a = F v) q rfl (fun x y h e => e.trans (adj x y h))
  exact hne (by simpa [F,ha',hb'] using h1)
end OP3440.Ports

open SimpleGraph SimpleGraph.Walk Finset OP3440.Forest OP3440.Ports

open SimpleGraph in
theorem op3440_mixed_intersection_two_cycle_regions {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    {u v w : V} (P : G.Walk u v) (hp : P.IsPath)
    (hP : ∀ x y : V, ∀ Q : G.Walk x y, Q.IsPath → Q.length ≤ P.length)
    (C : G.Walk w w) (hc : C.IsCycle)
    (hC : ∀ x : V, ∀ D : G.Walk x x, D.IsCycle → D.length ≤ C.length)
    (hgap : ∀ x y, C.toSubgraph.Adj x y → x ∈ P.support → y ∉ P.support)
    (htwo : let R := fun x y => ∃ q : G.Walk x y, ∀ z ∈ q.support, z ∉ P.support
      ∀ a ∈ C.support, a ∉ P.support → ∀ b ∈ C.support, b ∉ P.support →
      ∀ d ∈ C.support, d ∉ P.support → R a b ∨ R a d ∨ R b d) :
    k ≤ {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard := by
  classical
  let X : Set V := {v | v ∉ P.support}
  let K := keep G X
  let H := keep (tour C) X
  let S := P.support.toFinset ∩ C.support.toFinset
  have hs : ∀ x, x ∈ S ↔ x ∈ P.support ∧ x ∈ C.support := by simp [S]
  have hn : {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard = S.card := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext x
    simpa using (hs x).symm
  have out (x y : V) (hx : x ∈ X) (p : K.Reachable x y) : y ∈ X := by
    obtain ⟨q⟩ := p
    exact along (R := fun x => x ∈ X) q hx (fun a b h _ => h.2.2)
  have hK : K ≤ G := fun _ _ h => h.1
  by_cases h : ∀ a ∈ C.support, a ∈ X → ∀ b ∈ C.support, b ∈ X → K.Reachable a b
  · apply op3440_mixed_intersection_connected_cycle_remainder G k hk hG P hp hP C hc hC
    intro a ha ha' b hb hb'
    obtain ⟨q⟩ := h _ ha ha' _ hb hb'
    refine ⟨q.mapLe hK,?_⟩
    rw [support_mapLe_eq_support]
    intro z hz
    obtain ⟨l,_,_⟩ := mem_support_iff_exists_append.mp hz
    exact out a z ha' ⟨l⟩
  push Not at h
  obtain ⟨a,ha,ha',b,hb,hb',hab⟩ := h
  let col (z) := decide (K.Reachable a z)
  have same (x y) (h : K.Reachable x y) : col x = col y := by
    have he : K.Reachable a x ↔ K.Reachable a y :=
      ⟨fun u => u.trans h,fun u => u.trans h.symm⟩
    simp only [col,he]
  have diff : col a ≠ col b := by simp [col,hab]
  have either (z) (hz : z ∈ C.support) (hz' : z ∈ X) : K.Reachable a z ∨ K.Reachable b z := by
    rcases htwo a ha ha' b hb hb' z hz hz' with ⟨q,hq⟩|⟨q,hq⟩|⟨q,hq⟩
    · exact (hab (same_region q hq)).elim
    · exact .inl (same_region q hq)
    exact .inr (same_region q hq)
  rw [hn]
  by_contra! hlt
  have cap := op3440_longest_cycle_length_le_longest_path_length_add_one G P hP C hc
  have cl := op3440_k_connected_longest_cycle_length_gt G k hk hG C hc hC
  let D := {x | K.Reachable a x}
  let Z := P.support.toFinset.filter fun x => ∃ d ∈ D, G.Adj x d
  have hz (x) : x ∈ Z ↔ x ∈ P.support ∧ ∃ d ∈ D, G.Adj x d := by simp [Z]
  have large : k ≤ Z.card := by
    apply supply P hp hG (by omega) (show D.Nonempty from ⟨a,.rfl⟩)
      (fun x hx => out _ _ ha' hx) _ Z hz
    intro x hx y hy hy'
    by_contra hy0
    have hy1 : K.Adj x y := ⟨hy,out _ _ ha' hx,hy0⟩
    exact hy' (SimpleGraph.Reachable.trans hx hy1.reachable)
  obtain ⟨t,ht,ht'⟩ := exists_mem_notMem_of_card_lt_card (hlt.trans_le large)
  obtain ⟨htp,d,hd,htd⟩ := (hz t).mp ht
  have hd' : d ∈ X := out _ _ ha' hd
  let Y := insert t S
  have hy (x) (hx : x ∈ Y) : x ∈ P.support := by
    rcases mem_insert.mp hx with rfl|h
    · exact htp
    exact ((hs _).mp h).1
  have hout (x) (hx : x ∈ S) (z) (h : C.toSubgraph.Adj x z) : z ∈ X :=
    hgap _ _ h ((hs _).mp hx).1
  have chooseBoth (x) : ∃ a b, (x ∈ S → a ≠ b ∧ ∀ z, C.toSubgraph.Adj x z ↔ z = a ∨ z = b) ∧
      (x ∉ S → a = d ∧ b = d) := by
    by_cases hx : x ∈ S
    swap
    · exact ⟨d,d,fun h => (hx h).elim,fun _ => ⟨rfl,rfl⟩⟩
    obtain ⟨i,l,hne,he⟩ := Set.ncard_eq_two.mp (hc.ncard_neighborSet_toSubgraph_eq_two ((hs _).mp hx).2)
    refine ⟨i,l,fun _ => ⟨hne,fun z => ?_⟩,fun h => (h hx).elim⟩
    change z ∈ C.toSubgraph.neighborSet x ↔ _
    rw [he]; simp
  choose A B hAB using chooseBoth
  have hpair (x) (hx : x ∈ S) := (hAB x).1 hx
  obtain ⟨hat,hbt⟩ := (hAB t).2 ht'
  have apt (x) (hx : x ∈ Y) (z) (hz' : z = A x ∨ z = B x) :
      (G.Adj x z ∧ z ∈ X) ∧ (K.Reachable a z ∨ K.Reachable b z) := by
    rcases mem_insert.mp hx with rfl|hx
    · rw [hat,hbt,or_self] at hz'
      subst z
      exact ⟨⟨htd,hd'⟩,.inl hd⟩
    have h1 := (hpair x hx).2 z |>.mpr hz'
    exact ⟨⟨C.toSubgraph.adj_sub h1,hout _ hx _ h1⟩,either _ (mem_support_of_adj_toSubgraph h1.symm)
        (hout _ hx _ h1)⟩
  let E := H.edgeSet.toFinset
  have he (x y) : s(x,y) ∈ E ↔ C.toSubgraph.Adj x y ∧ x ∉ P.support ∧ y ∉ P.support := by
    rw [show E = H.edgeSet.toFinset from rfl,Set.mem_toFinset]
    rfl
  have alongCol (x y) (h : C.toSubgraph.Adj x y) (hx : x ∈ X) (hy' : y ∈ X) : col x = col y :=
    same _ _ (show K.Adj x y from ⟨C.toSubgraph.adj_sub h,hx,hy'⟩).reachable
  have hm := markParity hc hs he hpair hout
  have hspos := touchBoth hc hs hpair hout col alongCol ha ha' hb hb' diff
  have zero : (∑ i ∈ E, toll col i) = 0 := by
    apply sum_eq_zero
    rintro ⟨x,y⟩ h
    obtain ⟨h,hx,hy⟩ := (he x y).mp h
    change OP3440.Forest.bit (col x) (col y) = 0
    simp [OP3440.Forest.bit,alongCol _ _ h hx hy]
  have sev : (∑ x ∈ S, OP3440.Forest.bit (col (A x)) (col (B x))) % 2 = 0 := by
    have h := hm col
    rw [zero,add_zero] at h
    have pt : ∀ a b : Bool, OP3440.Forest.bit a b =
        (OP3440.Forest.bit a false + OP3440.Forest.bit b false) % 2 := by decide
    rw [Finset.sum_nat_mod] at h
    rw [← h]
    exact congrArg (fun n : ℕ => n % 2) (sum_congr rfl (fun x _ => pt (col (A x)) (col (B x))))
  have big : 3 ≤ Y.card := by
    have small := sum_le_sum (s := S) (fun x _ =>
      show OP3440.Forest.bit (col (A x)) (col (B x)) ≤ 1 by unfold OP3440.Forest.bit; split <;> omega)
    rw [sum_const,smul_eq_mul,mul_one] at small
    unfold Y
    rw [card_insert_of_notMem ht']
    omega
  have hi : ∃ x ∈ C.support, x ∉ X := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by
      have hh : Y.card = S.card+1 := card_insert_of_notMem ht'
      omega)
    exact ⟨x,((hs x).mp hx).2,fun h => h ((hs x).mp hx).1⟩
  have le : H ≤ K := fun _ _ h => ⟨C.toSubgraph.adj_sub h.1,h.2⟩
  obtain ⟨T,hT,hKT,htree,hreach⟩ := K.exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic
    le (private_acyclic hc hi)
  have comp (x) (hx : x ∈ Y) (y) (hy : y ∈ Y) (m n)
      (hx' : m = A x ∨ m = B x) (hy' : n = A y ∨ n = B y) (hcol : col m = col n) :
      T.Reachable m n := by
    rw [hreach]
    rcases (apt x hx _ hx').2 with hx|hx <;> rcases (apt y hy _ hy').2 with hy|hy
    · exact hx.symm.trans hy
    · exact (diff ((same _ _ hx).trans (hcol.trans (same _ _ hy).symm))).elim
    · exact (diff ((same _ _ hy).trans (hcol.symm.trans (same _ _ hx).symm))).elim
    exact hx.symm.trans hy
  have htc (x y) (h : T.Adj x y) : col x = col y := same _ _ (hKT h).reachable
  have htE (e) (h : e ∈ E) : e ∈ T.edgeSet := by
    obtain ⟨x,y⟩ := e
    exact hT ((he _ _).mp h)
  have hybit : (∑ x ∈ Y, OP3440.Forest.bit (col (A x)) (col (B x))) =
      ∑ x ∈ S, OP3440.Forest.bit (col (A x)) (col (B x)) := by
    unfold Y
    rw [sum_insert ht',hat,hbt]
    simp [OP3440.Forest.bit]
  have odd (L : V → Bool) (hl : (∑ i ∈ E, toll L i) = 1) :
      (∑ x ∈ Y, (OP3440.Forest.bit (L (A x)) false + OP3440.Forest.bit (L (B x)) false)) % 2 = 1 := by
    have h := hm L
    unfold Y
    rw [sum_insert ht',hat,hbt]
    omega
  have bound := op3440_two_region_tree_budget P hp (hP u v) C.length cap hC Y hy big T
    (hKT.trans hK) (fun _ _ h => (hKT h).2.1) htree col htc A B
    (fun x hx z h => (apt x hx z h).1) comp (by rw [hybit]; exact sev) (by rw [hybit]; exact hspos) E htE odd
  let F (x : V) := (C.toSubgraph.neighborSet x).toFinset.image (fun y => s(x,y))
  have hF (x) (hx : x ∈ S) : (F x).card ≤ 2 := by
    apply Finset.card_image_le.trans
    rw [← Set.ncard_eq_toFinset_card']
    exact (hc.ncard_neighborSet_toSubgraph_eq_two ((hs x).mp hx).2).le
  have inc : C.edges.toFinset ⊆ E ∪ S.biUnion F := by
    rintro ⟨i,j⟩ hij
    have adj : C.toSubgraph.Adj i j :=
      SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr (List.mem_toFinset.mp hij)
    have hi := SimpleGraph.Walk.mem_support_of_adj_toSubgraph adj
    have hj := SimpleGraph.Walk.mem_support_of_adj_toSubgraph adj.symm
    by_cases hi' : i ∈ P.support
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i,(hs i).mpr ⟨hi',hi⟩,Finset.mem_image.mpr ⟨j,Set.mem_toFinset.mpr adj,rfl⟩⟩)
    by_cases hj' : j ∈ P.support
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j,(hs j).mpr ⟨hj',hj⟩,Finset.mem_image.mpr ⟨i,Set.mem_toFinset.mpr adj.symm,Sym2.eq_swap⟩⟩)
    exact Finset.mem_union_left _ ((he i j).mpr ⟨adj,hi',hj'⟩)
  have h1 := (Finset.card_le_card inc).trans (Finset.card_union_le _ _)
  rw [List.toFinset_card_of_nodup hc.isTrail.edges_nodup,SimpleGraph.Walk.length_edges] at h1
  have h2 := (Finset.card_biUnion_le (s := S) (t := F)).trans (Finset.sum_le_sum hF)
  rw [Finset.sum_const,smul_eq_mul] at h2
  have h3 : Y.card = S.card+1 := card_insert_of_notMem ht'
  omega
