import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrHighOfAdaptivePurchases
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists

/-!
# ejr_adaptive_ballot_core

Topic: social_choice   Node: 01e9d220a24d

Provenance: helper lemma. OP-22, IN-3649. Approval rankings, arXiv:2007.01795 Section 7.1 Question 2. Compare arXiv:2302.01989 Propositions 7–8 and arXiv:2612.35194 pages 2–3. Localize the list construction and private lemmas of ejr_high_of_adaptive_purchases to a single supplied seed and family. Transfer each witness along ballot inclusion. Retain the exact truncated late deficits for a second completion.

For an approval profile with n positive voters, consider voters S, sizes a and ta, an early set of candidates B and D in S. Require n times the size of B at most a times the size of D, at least two approvals in B per member of D, and all early EJR requirements inside S above level one met by B. Take a family F of voter sets with t+1 common choices each. For every late requirement above t on a group G in S still unsatisfied in B, require its level at most t+1 and some H in F such that each member of H has their ballot included in some member of G’s ballot. If F admits the affordable promotions and adaptive lists of ejr_prepaid_adaptive, there are nested sets U and V meeting every early requirement and every late requirement above t respectively on S. The early cost n times the size of U fits a times the size of S. The late cost n times the size of V plus the sum over S of max(0,ta−av) for v approvals in V fits ta times the size of S.
-/

namespace EJRDelegated
open Finset
variable {n m a b L : ℕ}

private def hit (A : Fin n → Finset (Fin m)) (W : Finset (Fin m)) (i : Fin n) :=
  (A i ∩ W).card
private def common (A : Fin n → Finset (Fin m)) (G : Finset (Fin n)) :=
  univ.filter fun c => ∀ i ∈ G, c ∈ A i

private lemma more {A : Fin n → Finset (Fin m)} {V W : Finset (Fin m)} (vw : V ⊆ W)
    (i : Fin n) : hit A V i ≤ hit A W i := card_le_card (inter_subset_inter_left vw)

private lemma ones (A : Fin n → Finset (Fin m)) (hn : 0 < n) (a : ℕ)
    (S : Finset (Fin n)) :
    ∃ (B : Finset (Fin m)) (Z : Finset (Fin n)), Z ⊆ S ∧
      B.card*n ≤ Z.card*a ∧ (∀ i ∈ Z, 1 ≤ hit A B i) ∧
      ∀ G ⊆ S, is_ejr_cohesive_group A a 1 G → ∃ i ∈ G, 1 ≤ hit A B i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∃ G ⊆ S, is_ejr_cohesive_group A a 1 G
    · obtain ⟨G,gs,co⟩ := h
      have fee : n ≤ G.card*a := by simpa using co.1
      obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_mul_pos_right (hn.trans_le fee))
      obtain ⟨c,cm⟩ := card_pos.mp co.2
      have strict : S \ G ⊂ S := ⟨sdiff_subset,fun g => (mem_sdiff.mp (g (gs hx))).2 hx⟩
      obtain ⟨B,Z,zs,cost,one,old⟩ := ih _ strict
      have good (i) (hi : i ∈ G) : 1 ≤ hit A (insert c B) i :=
        card_pos.mpr ⟨c,mem_inter.mpr ⟨(mem_filter.mp cm).2 i hi,mem_insert_self _ _⟩⟩
      refine ⟨insert c B,Z ∪ G,union_subset (zs.trans sdiff_subset) gs,?_,?_,?_⟩
      · have dis : Disjoint Z G := disjoint_left.mpr fun i h => (mem_sdiff.mp (zs h)).2
        rw [card_union_of_disjoint dis,add_mul]
        have h := Nat.mul_le_mul_right n (card_insert_le c B)
        rw [add_mul,one_mul] at h
        exact h.trans (Nat.add_le_add cost fee)
      · intro i hi
        rcases mem_union.mp hi with h|h
        · exact (one i h).trans (more (subset_insert _ _) i)
        exact good i h
      intro T ts valid
      by_cases touch : ∃ i ∈ T, i ∈ G
      · obtain ⟨i,it,mem⟩ := touch
        exact ⟨i,it,good i mem⟩
      obtain ⟨i,it,done⟩ := old T
        (fun i it => mem_sdiff.mpr ⟨ts it,fun e => touch ⟨i,it,e⟩⟩) valid
      exact ⟨i,it,done.trans (more (subset_insert _ _) i)⟩
    refine ⟨∅,∅,empty_subset _,by simp,by simp,?_⟩
    exact fun G gs co => (h ⟨G,gs,co⟩).elim

private lemma carry (A : Fin n → Finset (Fin m)) (W : Finset (Fin m)) (t : ℕ)
    (L : List (Finset (Fin n))) (room : ∀ G ∈ L, t+1 ≤ (common A G).card) :
    ∃ V : Finset (Fin m), W ⊆ V ∧ V.card ≤ W.card + L.length ∧
      (∀ G ∈ L, ∃ c ∈ V, ∀ i ∈ G, c ∈ A i) ∧
      ∀ i, min (t+1) (hit A W i + (L.filter fun G => decide (i ∈ G)).length) ≤ hit A V i := by
  induction L with
  | nil => exact ⟨W,Subset.rfl,by simp,by simp,fun i => by simp⟩
  | cons G L ih =>
    have enough := room G (by simp)
    obtain ⟨V,wv,cost,chosen,gain⟩ := ih (fun H h => room H (List.mem_cons_of_mem _ h))
    have pick : ∃ c ∈ common A G,
        ∀ i ∈ G, min (t+1) (hit A V i + 1) ≤ hit A (insert c V) i := by
      by_cases sub : common A G ⊆ V
      · obtain ⟨c,hc⟩ := card_pos.mp ((Nat.succ_pos _).trans_le enough)
        refine ⟨c,hc,fun i ig => le_trans (min_le_left _ _) (enough.trans (card_le_card ?_))⟩
        exact fun x hx => mem_inter.mpr ⟨(mem_filter.mp hx).2 i ig,mem_insert_of_mem (sub hx)⟩
      obtain ⟨c,hc,no⟩ := not_subset.mp sub
      refine ⟨c,hc,fun i ig => ?_⟩
      unfold hit
      rw [inter_insert_of_mem ((mem_filter.mp hc).2 i ig),
          card_insert_of_notMem (fun h => no (mem_inter.mp h).2)]
      exact min_le_right _ _
    obtain ⟨c,hc,go⟩ := pick
    have larger := subset_insert c V
    refine ⟨insert c V,wv.trans larger,by rw [List.length_cons]; have := card_insert_le c V; omega,?_,?_⟩
    · intro H h
      rcases List.mem_cons.mp h with rfl|old
      · exact ⟨c,mem_insert_self _ _,(mem_filter.mp hc).2⟩
      obtain ⟨x,hx,app⟩ := chosen H old
      exact ⟨x,larger hx,app⟩
    intro i
    have prev := gain i
    by_cases ig : i ∈ G
    · have up := go i ig
      simp only [List.filter_cons,ig,decide_true,if_true,List.length_cons]
      omega
    simpa [List.filter_cons,ig] using prev.trans (more (A := A) larger i)

private lemma select (A : Fin n → Finset (Fin m)) (V : Finset (Fin m))
    (P : Finset (Finset (Fin n))) (haveP : ∀ G ∈ P, ∃ c ∈ V, ∀ i ∈ G, c ∈ A i) :
    ∃ T ⊆ V, T.card ≤ P.card ∧ ∀ i ∈ P.biUnion id, 1 ≤ hit A T i := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,by simp,by simp⟩
  | @insert G P no ih =>
    obtain ⟨c,cv,all⟩ := haveP G (mem_insert_self _ _)
    obtain ⟨T,tv,cost,hitT⟩ := ih (fun h mem => haveP h (mem_insert_of_mem mem))
    refine ⟨insert c T,insert_subset cv tv,?_,?_⟩
    · rw [card_insert_of_notMem no]
      have := card_insert_le c T
      omega
    intro i hi
    obtain ⟨H,h,mem⟩ := mem_biUnion.mp hi
    rcases mem_insert.mp h with rfl|h
    · exact card_pos.mpr ⟨c,mem_inter.mpr ⟨all i mem,mem_insert_self _ _⟩⟩
    exact (hitT i (mem_biUnion.mpr ⟨H,h,mem⟩)).trans (more (subset_insert _ _) i)

end EJRDelegated
open EJRDelegated Finset

open EJRPrepaid
set_option maxHeartbeats 1500000

theorem ejr_adaptive_ballot_core {n m a t : ℕ} (A : Fin n → Finset (Fin m))
    (hn : 0 < n) (S D : Finset (Fin n)) (B : Finset (Fin m))
    (ds : D ⊆ S) (bd : B.card*n ≤ D.card*a)
    (double : ∀ i ∈ D, 2 ≤ (A i ∩ B).card)
    (pairs : ∀ r, 2 ≤ r → ∀ G ⊆ S, is_ejr_cohesive_group A a r G →
      ∃ i ∈ G, r ≤ (A i ∩ B).card)
    (F : Finset (Finset (Fin n)))
    (room : ∀ H ∈ F, t+1 ≤ (univ.filter fun c => ∀ i ∈ H, c ∈ A i).card)
    (cover : ∀ r, t < r → ∀ G ⊆ S, is_ejr_cohesive_group A (t*a) r G →
      (∀ i ∈ G, (A i ∩ B).card < r) →
      r ≤ t+1 ∧ ∃ H ∈ F, ∀ j ∈ H, ∃ i ∈ G, A j ⊆ A i)
    (pay : ∃ P ⊆ F, afford S D a P ∧ ∀ J ⊆ rest S D P, ∃ L, works S D J F P a t L) :
    ∃ U V : Finset (Fin m), U ⊆ V ∧ U.card*n ≤ S.card*a ∧
      V.card*n + (∑ i ∈ S,
        let v := (A i ∩ V).card
        t*a-v*a) ≤ S.card*(t*a) ∧
      (∀ r, 1 ≤ r → ∀ G ⊆ S, is_ejr_cohesive_group A a r G →
        ∃ i ∈ G, r ≤ (A i ∩ U).card) ∧
      (∀ r, t*a < r*a → ∀ G ⊆ S, is_ejr_cohesive_group A (t*a) r G →
        ∃ i ∈ G, r ≤ (A i ∩ V).card) := by
  classical
  obtain ⟨P,pf,bill,react⟩ := pay
  let Y := (S \ D) \ P.biUnion id
  obtain ⟨R,J,jy,rj,single,jr⟩ := ones A hn a Y
  obtain ⟨L,lf,pl,buy,sat⟩ := react J jy
  let v (i : Fin n) := (if i ∈ D then 2 else if i ∈ J then 1 else 0) +
    (L.filter fun G => decide (i ∈ G)).length
  obtain ⟨V,sub,sz,chosen,inc⟩ := carry A (B ∪ R) t L (fun G g => room G (lf G g))
  obtain ⟨T,tv,tc,hits⟩ := select A V P (fun G g => chosen G (pl G g))
  let U := (B ∪ R) ∪ T
  have bu : B ⊆ U := subset_union_left.trans subset_union_left
  have ru : R ⊆ U := subset_union_right.trans subset_union_left
  have tu : T ⊆ U := subset_union_right
  have ec : U.card*n ≤ S.card*a := by
    have step : U.card ≤ B.card + R.card + P.card :=
      (card_union_le _ _).trans (Nat.add_le_add (card_union_le B R) tc)
    have total := Nat.mul_le_mul_right n step
    rw [add_mul,add_mul] at total
    have jcost := Nat.mul_le_mul_right a (card_le_card jy)
    change P.card*n + Y.card*a ≤ _ at bill
    have part := congrArg (fun z : ℕ => z*a) (card_sdiff_add_card_eq_card ds)
    rw [add_mul] at part
    omega
  have level (i) : min (t+1) (v i) ≤ hit A V i := by
    refine le_trans (min_le_min_left _ (Nat.add_le_add_right ?_ _)) (inc i)
    by_cases h : i ∈ D
    · rw [if_pos h]
      exact (double i h).trans (more subset_union_left _)
    rw [if_neg h]
    by_cases hi : i ∈ J
    · rw [if_pos hi]
      exact (single i hi).trans (more subset_union_right _)
    rw [if_neg hi]
    exact Nat.zero_le _
  refine ⟨U,V,union_subset sub tv,ec,?_,?_,?_⟩
  · let rem (i : Fin n) := t*a-hit A V i*a
    have capPaid : (∑ i ∈ S, min t (v i)*a) + ∑ i ∈ S, rem i ≤ S.card*(t*a) := by
      rw [← sum_add_distrib]
      refine le_trans (b := ∑ _i ∈ S, t*a) (sum_le_sum fun i _ => ?_) (by simp)
      have le := Nat.mul_le_mul_right a (show min t (v i) ≤ hit A V i by have := level i; omega)
      have upper := Nat.mul_le_mul_right a (min_le_left t (v i))
      unfold rem
      omega
    have lc := Nat.mul_le_mul_right n (sz.trans
      (Nat.add_le_add_right (card_union_le B R) L.length))
    rw [add_mul,add_mul] at lc
    change L.length*n + (D.card+J.card)*a ≤ ∑ i ∈ S, min t (v i)*a at buy
    rw [add_mul] at buy
    change V.card*n + (∑ i ∈ S, rem i) ≤ _
    omega
  · intro r hr G gs co
    by_cases one : r = 1
    · subst r
      by_cases touch : ∃ i ∈ G, i ∈ D ∨ i ∈ P.biUnion id
      · obtain ⟨i,ig,h|h⟩ := touch
        · exact ⟨i,ig,(show 1 ≤ 2 by decide).trans ((double i h).trans (more bu i))⟩
        · exact ⟨i,ig,(hits i h).trans (more tu i)⟩
      have gy : G ⊆ Y := fun i h => mem_sdiff.mpr
        ⟨mem_sdiff.mpr ⟨gs h,fun e => touch ⟨i,h,.inl e⟩⟩,fun e => touch ⟨i,h,.inr e⟩⟩
      obtain ⟨i,ig,h⟩ := jr G gy co
      exact ⟨i,ig,h.trans (more ru i)⟩
    obtain ⟨i,ig,h⟩ := pairs r (by omega) G gs co
    exact ⟨i,ig,h.trans (more bu i)⟩
  intro r large G gs co
  have hi : t < r := Nat.lt_of_mul_lt_mul_right large
  by_cases done : ∃ i ∈ G, r ≤ (A i ∩ B).card
  · obtain ⟨i,ig,yes⟩ := done
    exact ⟨i,ig,yes.trans (more (bu.trans (union_subset sub tv)) i)⟩
  push Not at done
  obtain ⟨bound,H,h,forward⟩ := cover r hi G gs co done
  obtain ⟨j,jh,satisfied⟩ := sat H h
  obtain ⟨i,ig,subset⟩ := forward j jh
  have z : t+1 ≤ hit A V j := (le_min le_rfl satisfied).trans (level j)
  exact ⟨i,ig,(bound.trans z).trans (card_le_card fun c hc =>
    mem_inter.mpr ⟨subset (mem_inter.mp hc).1,(mem_inter.mp hc).2⟩)⟩
