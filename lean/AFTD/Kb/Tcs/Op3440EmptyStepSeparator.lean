import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440PrivateCircuitReduction
import AFTD.Kb.Tcs.Op3440CommonTrackModel
import AFTD.Kb.Tcs.Op3440BlueTwinReduction
import AFTD.Kb.Tcs.Op3440ExactTrackCharge
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.Op3440ExteriorSetCircumference
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.TwoDisjointPathsOfAvoidsOne
import AFTD.Kb.Tcs.Op3440ExteriorTourBudget
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.Tcs.Support

/-!
# op3440_empty_step_separator

Topic: graphs   Node: 0f0b2911d443

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1 and Section 2. Clean links between tracks of complementary tours for op3440_detour_cummerbund_common_vertices.

In a finite k-connected graph take two simple paths each longest between its fixed ends, each on at least twice k vertices and each having at least as many vertices as any cycle. Let their common vertex set have size t with 2 ≤ t < k, with given successor maps in the two cyclic orders. Let a and b count successive pairs of common vertices at cyclic distance one, counting the step from last vertex to first as one. Then 2k + max(a,b) ≤ 2t + 2(t−a+1)(t−b+1).
-/

set_option maxHeartbeats 3000000
namespace OP3440.Trace
open SimpleGraph SimpleGraph.Walk Finset Rect Fans Fans.Strong Cover Net Shade Cord
variable {W : Type*} [DecidableEq W] {G : SimpleGraph W} {u v a b x y z : W}
    {P : G.Walk u v} {Q : G.Walk a b} {X : Finset W} {j g : W → W}

lemma not_later (hp : P.IsPath) (hx : x ∈ P.support)
    (hz : z ∈ marks P X x hx) (hc : z ∈ P.support) : pos P z ≤ pos P x := by
  by_contra! hn
  have hne : x ≠ z := fun h => hn.ne (congrArg _ h)
  obtain ⟨l,m,q,rfl⟩ := ordered hp hx hc hn.le
  exact notMem_erase z _ ((marks_order hp hne X hx hc).1 hz)

lemma limits (hp : P.IsPath) (r : Rim P X j) :
    ∃ U : Finset ℕ, U.card ≤ X.card - (blanks P X j).card + 1 ∧
      ∀ z ∈ P.support, z ∉ X → ∃ i ∈ U, z ∈ zone P X i := by
  let D := univ \ blanks P X j
  let f (i : ↥X) := (marks P X i (r.mem _ i.2)).card
  refine ⟨insert 0 (D.image f),?_,?_⟩
  · apply (card_insert_le ..).trans
    apply Nat.add_le_add_right
    have h : D.card = X.card - (blanks P X j).card := by
      unfold D
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_coe]
    exact card_image_le.trans_eq h
  intro z hz hn
  obtain ⟨x,hx,hs⟩ := contains r hz hn
  let i : ↥X := ⟨x,hx⟩
  have hd : i ∈ D := mem_sdiff.mpr ⟨mem_univ _,occupied_nonblank r i hs⟩
  refine ⟨(marks P X z hz).card,?_,rank_zone hz _⟩
  have h1 (y) (hy : y ∈ marks P X z hz) : pos P y ≤ pos P x ∧ pos P x < pos P z := by
    have hh := (mem_inter.mp hy).2
    have h2 := not_later hp hz hy (r.mem _ hh)
    have h3 := r.step x hx y hh
    have h4 := hs.2
    have h5 := pos_lt _ (r.mem _ hx)
    have h6 := pos_lt _ hz
    unfold span at h3 h4
    split_ifs at h3 h4 <;> omega
  by_cases non : (marks P X z hz).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp non,card_empty]
    exact mem_insert_self .. 
  obtain ⟨y,hy⟩ := non
  have he : marks P X z hz = marks P X x (r.mem _ hx) := by
    apply Subset.antisymm _ (Rect.mono hp (r.mem _ hx) hz (h1 _ hy).2.le _)
    intro v hv
    have hv' := (mem_inter.mp hv).2
    exact Rect.mono hp (r.mem _ hv') (r.mem _ hx) (h1 _ hv).1 _ (rank_mem _ hv')
  exact mem_insert_of_mem (mem_image.mpr ⟨i,hd,(congrArg card he).symm⟩)

variable [Fintype W] {k : ℕ}

lemma compact_cut (hp : Long P) (hq : Long Q)
    (sites : ∀ z, z ∈ X ↔ z ∈ P.support ∧ z ∈ Q.support)
    (r : Rim P X j) (t : Rim Q X g) :
    ∃ D : Finset W, D.card ≤
        (X.card - (blanks P X j).card + 1)*(X.card - (blanks Q X g).card + 1) ∧
      ∀ x ∈ P.support, ∀ y ∈ Q.support, ∀ q : G.Walk x y, Clean P Q q → x ≠ y →
        ∃ z ∈ D, z ∈ q.support := by
  classical
  obtain ⟨A,hA,ha⟩ := limits hp.1 r
  obtain ⟨B,hB,hb⟩ := limits hq.1 t
  choose f hf using op3440_zone_pair_blocker hp.1 hp.2 hq.1 hq.2
    (fun z h1 h2 => (sites z).mpr ⟨h1,h2⟩)
  refine ⟨(A ×ˢ B).image fun p => f p.1 p.2,card_image_le.trans ?_,?_⟩
  · rw [card_product]
    exact Nat.mul_le_mul hA hB
  intro x hx y hy q hq' hn
  obtain ⟨i,hi,hx'⟩ := ha x hx (fun he => hq'.left hn ((sites _).mp he).2)
  obtain ⟨j,hj,hy'⟩ := hb y hy (fun he => hq'.right hn ((sites _).mp he).1)
  exact ⟨f i j,mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩,
    hf i j x hx' y hy' q hq' hn⟩

end OP3440.Trace

namespace OP3440.Trace
open SimpleGraph SimpleGraph.Walk Finset Rect Fans Fans.Strong Cover Net Shade Cord
variable {W : Type*} [DecidableEq W] {G : SimpleGraph W} {u v a b x y z : W}
    {P : G.Walk u v} {Q : G.Walk a b} {X : Finset W} {j g : W → W}

lemma holes (t : Rim Q X g) (A : Finset ↥X)
    (h : ∀ i ∈ blanks Q X g, i ∈ A → perm t i ∉ A) :
    (blanks Q X g).card + 2 * A.card ≤ 2 * X.card := by
  classical
  have h1 : (blanks Q X g ∩ A).image (perm t) ⊆ univ \ A := by
    intro l hl
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
    exact mem_sdiff.mpr ⟨mem_univ _,h _ (mem_inter.mp hi).1 (mem_inter.mp hi).2⟩
  have h2 : blanks Q X g \ A ⊆ univ \ A := by
    exact fun i hi => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩
  have ha := card_le_card h1
  have hb := card_le_card h2
  have he : (univ \ A).card + A.card = X.card := by
    rw [card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_coe]
  rw [card_image_of_injective _ (perm_inj t)] at ha
  have := card_sdiff_add_card_inter (blanks Q X g) A
  omega

variable [Fintype W] {k : ℕ}

lemma saving (hG : simple_graph_is_k_connected G k)
    (hp : Long P) (hq : Long Q) (hl : 2*k ≤ P.length+1) (hq' : k ≤ Q.length+1)
    (hc : ∀ a, ∀ R : G.Walk a a, R.IsCycle → R.length ≤ Q.length+1)
    (sites : ∀ z, z ∈ X ↔ z ∈ P.support ∧ z ∈ Q.support)
    (hdef : X.card < k) (t : Rim Q X g)
    (D : Finset W) (block : ∀ x ∈ P.support, ∀ y ∈ Q.support, ∀ q : G.Walk x y,
      Clean P Q q → x ≠ y → ∃ z ∈ D, z ∈ q.support) :
    2*k + (blanks Q X g).card ≤ 2*X.card + 2*D.card := by
  classical
  have hsize : (blanks Q X g).card ≤ X.card := by
    simpa using (card_le_univ (blanks Q X g))
  by_cases hd : k ≤ D.card
  · omega
  obtain ⟨x,hx,hout⟩ := exists_mem_notMem_of_card_lt_card (s := X ∪ D)
    (t := P.support.toFinset) (by
      rw [List.toFinset_card_of_nodup hp.1.support_nodup,length_support]
      have := card_union_le X D
      omega)
  have hxp := List.mem_toFinset.mp hx
  have hxq : x ∉ Q.support := fun he => hout (mem_union_left _ ((sites _).mpr ⟨hxp,he⟩))
  let A := univ.filter (fun i : ↥X => i.val ∈ Gates {x} Q)
  have ha : (blanks Q X g).card + 2 * A.card ≤ 2 * X.card := by
    apply holes t
    intro i hi hi' hj
    have ht : ∀ v ∈ ({x} : Finset W), v ∉ Q.support := by simpa using hxq
    have linked : Linked G {x} 0 := by simp [Linked]
    have hj' : g i ∈ Gates {x} Q := (mem_filter.mp hj).2
    have h1 := short_jump ht linked (mem_filter.mp hi').2 hj' (t.ne _ i.2)
    have h2 := span_jump hq hc (t.mem _ i.2) (t.mem _ (t.into _ i.2)) (t.ne _ i.2) h1
    have h3 : span Q i (g i) = 1 := (mem_filter.mp hi).2
    omega
  let S := A.image Subtype.val ∪ D
  have hs : S.card ≤ A.card + D.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)
  suffices k ≤ S.card by omega
  by_contra! hn
  have h0 : x ∉ S := by
    intro he
    rcases mem_union.mp he with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact hout (mem_union_left _ i.2)
    exact hout (mem_union_right _ h)
  obtain ⟨y,hy,hy'⟩ := exists_mem_notMem_of_card_lt_card (s := S) (t := Q.support.toFinset)
    (by rw [List.toFinset_card_of_nodup hq.1.support_nodup,length_support]; omega)
  obtain ⟨q,hq''⟩ := traverses hG hn x y h0 hy'
  obtain ⟨v,hv,l,m,rfl,first⟩ := prefix_hit (p := q) {z | z ∈ Q.support}
    ⟨_,q.end_mem_support,List.mem_toFinset.mp hy⟩
  have skip (z) (hz : z ∈ l.support) := hq'' z (support_subset_support_append_left _ _ hz)
  have hv' : v ∉ X := by
    intro he
    have inGate : v ∈ Gates {x} Q := gate_iff.mpr ⟨hv,x,l,mem_singleton_self _,first⟩
    exact skip v l.end_mem_support (mem_union_left _
      (mem_image.mpr ⟨⟨v,he⟩,mem_filter.mpr ⟨mem_univ _,inGate⟩,rfl⟩))
  have no (z) (hz : z ∈ l.support) (hp : z ∈ P.support) (hq : z ∈ Q.support) : False :=
    hv' (first z hz hq ▸ (sites _).mpr ⟨hp,hq⟩)
  obtain ⟨w,hw,z,hz,p,hsub,hp',hne,h1,h2⟩ :=
    time_to_hit (A := {w | w ∈ P.support}) (B := {w | w ∈ Q.support}) (p := l) hxp hv no
  obtain ⟨u,hu,hu'⟩ := block w hw z hz p ⟨hp',h1,h2⟩ hne
  exact skip _ (hsub hu') (mem_union_right _ hu)

end OP3440.Trace

open SimpleGraph OP3440.Trace OP3440.Cover OP3440 in
theorem op3440_empty_step_separator {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} {k : ℕ} (hG : simple_graph_is_k_connected G k)
    {u v a b : W} {P : G.Walk u v} {Q : G.Walk a b}
    (hp : Long P) (hq : Long Q) (hl : 2*k ≤ P.length+1) (hq' : 2*k ≤ Q.length+1)
    (hc : ∀ x, ∀ R : G.Walk x x, R.IsCycle → R.length ≤ Q.length+1)
    (hm : ∀ x, ∀ R : G.Walk x x, R.IsCycle → R.length ≤ P.length+1)
    {X : Finset W} (sites : ∀ z, z ∈ X ↔ z ∈ P.support ∧ z ∈ Q.support)
    (hdef : X.card < k) {j g : W → W} (r : Rim P X j) (t : Rim Q X g) :
    let a := (blanks P X j).card
    let b := (blanks Q X g).card
    2*k + max a b ≤ 2*X.card + 2*((X.card-a+1)*(X.card-b+1)) := by
  classical
  obtain ⟨D,hd,h⟩ := compact_cut hp hq sites r t
  have h1 := saving hG hp hq hl (by omega) hc sites hdef t D h
  have h2 := saving hG hq hp hq' (by omega) hm
    (fun z => (sites z).trans and_comm) hdef r D (by
      intro x hx y hy q hq hn
      obtain ⟨z,hz,hz'⟩ := h y hy x hx q.reverse hq.rev (Ne.symm hn)
      exact ⟨z,hz,by simpa using hz'⟩)
  dsimp only
  omega
