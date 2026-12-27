import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.EjrLargestBlock
import AFTD.Kb.GameTheoryEconomics.EjrDiscountedCompletion

/-!
# ejr_two_sizes_crossing_bound

Topic: social_choice   Node: 990fe7cb27f7

Provenance: original. Related work: OP-22, arXiv:2007.01795 Q2. Compare adjacent sizes in arXiv:2302.01989 Proposition 8 and the discussion in arXiv:2612.35194. Extends the AFTD block argument ejr_window_cores to arbitrary gaps with a guarantee for each earlier claim. Experiment 83673 rules out first taking a largest unserved group greedily at the early size.

For any approval profile on n positive voters and m candidates and any two natural sizes a ≤ b ≤ m, there are committees U and V with U of size a, U contained in V, and V satisfying EJR at b. For every positive r and every r-cohesive voter group G at a, some member of G approves at least r members of U provided either r equals one or the following condition holds. For every level s and every s-cohesive group H at b intersecting G with sa greater than b and s greater than the number of candidates approved by every voter in G, the size of H times a is at least rn.
-/

open Finset
namespace EJRBridge

variable {n m a b : ℕ}

private def claims (A : Fin n → Finset (Fin m)) (t : ℕ) (S : Finset (Fin n))
    (W : Finset (Fin m)) : Prop :=
  ∀ r, 1 ≤ r → ∀ G ⊆ S, is_ejr_cohesive_group A t r G →
    ∃ i ∈ G, r ≤ (A i ∩ W).card

private def clear (A : Fin n → Finset (Fin m)) (a b r : ℕ) (G : Finset (Fin n)) : Prop :=
  ∀ s H, is_ejr_cohesive_group A b s H → ¬ Disjoint G H → b < s*a →
    (univ.filter fun c => ∀ i ∈ G, c ∈ A i).card < s → r*n ≤ H.card*a

private def pair (A : Fin n → Finset (Fin m)) (a b : ℕ) (S : Finset (Fin n)) : Prop :=
  ∃ U V : Finset (Fin m), U ⊆ V ∧ U.card*n ≤ S.card*a ∧ V.card*n ≤ S.card*b ∧
    (∀ r, 1 ≤ r → ∀ G ⊆ S, is_ejr_cohesive_group A a r G →
      clear A a b r G → ∃ i ∈ G, r ≤ (A i ∩ U).card) ∧ claims A b S V

end EJRBridge

namespace EJRBridge
open Finset
variable {n m a b : ℕ}
private lemma finish (A : Fin n → Finset (Fin m)) (S : Finset (Fin n))
    (U : Finset (Fin m)) (p : Fin n → ℚ) (hn : 0 < n)
    (p0 : ∀ i, 0 ≤ p i)
    (afford : ∀ r, 1 ≤ r → ∀ G ⊆ S, is_ejr_cohesive_group A b r G →
      ∀ i ∈ G, (r : ℚ) ≤ ((A i ∩ U).card : ℚ) + p i * G.card) :
    ∃ V : Finset (Fin m), U ⊆ V ∧ (V.card : ℚ) ≤ U.card + ∑ i, p i ∧ claims A b S V := by
  classical
  let common (G : Finset (Fin n)) :=
    univ.filter fun c => ∀ i ∈ G, c ∈ A i
  let kept (G : Finset (Fin n)) := (common G ∩ U).card
  let B (i : Fin n) := A i \ U
  let needs (k d : ℕ) (G : Finset (Fin n)) :=
    1 ≤ d ∧ G ⊆ S ∧ is_ejr_cohesive_group A b (k+d) G ∧ kept G = k
  let bonus (k _d : ℕ) (i : Fin n) := (A i ∩ U).card - k
  have occupied (r : ℕ) (hr : 1 ≤ r) (G : Finset (Fin n))
      (co : is_ejr_cohesive_group A b r G) : G.Nonempty := by
    apply card_pos.mp
    have big : r*n ≤ G.card*b := co.1
    by_contra bad
    rw [show G.card = 0 by omega, zero_mul] at big
    exact (Nat.mul_pos hr hn).not_ge big
  have already (G : Finset (Fin n)) (i : Fin n) (hi : i ∈ G) :
      kept G ≤ (A i ∩ U).card := by
    apply card_le_card
    intro c hc
    obtain ⟨hall,hu⟩ := mem_inter.mp hc
    exact mem_inter.mpr ⟨(mem_filter.mp hall).2 i hi,hu⟩
  have valid (k d : ℕ) (G : Finset (Fin n)) (req : needs k d G) :
      G.Nonempty ∧ d ≤ (univ.filter fun c => ∀ i ∈ G, c ∈ B i).card := by
    obtain ⟨hd,_,co,hk⟩ := req
    refine ⟨occupied (k+d) (by omega) G co,?_⟩
    have sub : common G \ U ⊆ univ.filter fun c => ∀ i ∈ G, c ∈ B i := by
      intro c hc
      obtain ⟨hall,out⟩ := mem_sdiff.mp hc
      exact mem_filter.mpr ⟨mem_univ _,fun i hi =>
        mem_sdiff.mpr ⟨(mem_filter.mp hall).2 i hi,out⟩⟩
    have allc : k+d ≤ (common G).card := co.2
    have splitCard : (common G \ U).card + kept G = (common G).card :=
      card_sdiff_add_card_inter (common G) U
    exact (show d ≤ (common G \ U).card by omega).trans (card_le_card sub)
  have price (k d : ℕ) (G : Finset (Fin n)) (req : needs k d G) (i : Fin n) (hi : i ∈ G) :
      (d : ℚ) ≤ (bonus k d i : ℚ) + p i * G.card := by
    obtain ⟨hd,gs,co,hk⟩ := req
    have bound := afford (k+d) (by omega) G gs co i hi
    have paid : k ≤ (A i ∩ U).card := hk.ge.trans (already G i hi)
    rw [Nat.cast_add] at bound
    change (d : ℚ) ≤ (((A i ∩ U).card - k : ℕ) : ℚ) + p i * G.card
    rw [Nat.cast_sub paid]
    linarith only [bound]
  obtain ⟨W,cost,ok⟩ := ejr_discounted_completion B needs bonus p p0 valid price
  have extU : U ⊆ U ∪ W := fun _ hu => mem_union.mpr (Or.inl hu)
  refine ⟨U ∪ W,extU,?_,?_⟩
  · calc
      ((U ∪ W).card : ℚ) ≤ (U.card : ℚ) + W.card := by exact_mod_cast card_union_le U W
      _ ≤ (U.card : ℚ) + ∑ i, p i := by linarith only [cost]
  intro r hr G gs co
  by_cases done : r ≤ kept G
  · obtain ⟨i,hi⟩ := occupied r hr G co
    exact ⟨i,hi,(done.trans (already G i hi)).trans
      (card_le_card (inter_subset_inter_left extU))⟩
  have req : needs (kept G) (r - kept G) G := by
    refine ⟨by omega,gs,?_,rfl⟩
    rw [show kept G + (r - kept G) = r by omega]
    exact co
  obtain ⟨i,hi,hit⟩ := ok (kept G) (r - kept G) G req
  refine ⟨i,hi,?_⟩
  have dis : Disjoint (B i ∩ W) (A i ∩ U) := by
    rw [disjoint_left]
    intro c hc hu
    exact (mem_sdiff.mp (mem_inter.mp hc).1).2 (mem_inter.mp hu).2
  have count : (B i ∩ W).card + (A i ∩ U).card ≤ (A i ∩ (U ∪ W)).card := by
    rw [← card_union_of_disjoint dis]
    apply card_le_card
    intro c hc
    rcases mem_union.mp hc with hw|hu
    · obtain ⟨hb,hw⟩ := mem_inter.mp hw
      exact mem_inter.mpr ⟨(mem_sdiff.mp hb).1,mem_union.mpr (Or.inr hw)⟩
    · obtain ⟨ha,hu⟩ := mem_inter.mp hu
      exact mem_inter.mpr ⟨ha,extU hu⟩
  have paid := already G i hi
  change r - kept G ≤ (B i ∩ W).card + ((A i ∩ U).card - kept G) at hit
  omega
end EJRBridge

namespace EJRBridge
open Finset
variable {n m a b : ℕ}

private lemma early (A : Fin n → Finset (Fin m)) (a : ℕ) (S : Finset (Fin n)) (hn : 0 < n) :
    ∃ U : Finset (Fin m), U.card*n ≤ S.card*a ∧ claims A a S U ∧
      U.card*n ≤ (S.filter fun i => 1 ≤ (A i ∩ U).card).card * a := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases h : ∃ r, 1 ≤ r ∧ ∃ G ⊆ S, is_ejr_cohesive_group A a r G
    · obtain ⟨r,G,hr,sub,ne,co,best⟩ := ejr_largest_block A S hn h
      obtain ⟨V,_,sat,paid⟩ := ih (S \ G) (sdiff_ssubset sub ne)
      obtain ⟨C,common,sz⟩ := exists_subset_card_eq co.2
      have gain (i : Fin n) (hi : i ∈ G) : r ≤ (A i ∩ (V ∪ C)).card := by
        rw [← sz]
        apply card_le_card
        intro c hc
        exact mem_inter.mpr ⟨(mem_filter.mp (common hc)).2 i hi,mem_union_right _ hc⟩
      have keep (i : Fin n) : (A i ∩ V).card ≤ (A i ∩ (V ∪ C)).card :=
        card_le_card (inter_subset_inter_left subset_union_left)
      let D := (S \ G).filter fun i => 1 ≤ (A i ∩ V).card
      let T := S.filter fun i => 1 ≤ (A i ∩ (V ∪ C)).card
      have dis : Disjoint D G := by
        apply disjoint_left.mpr
        intro i hi
        exact (mem_sdiff.mp (mem_filter.mp hi).1).2
      have covered : D ∪ G ⊆ T := by
        intro i hi
        rcases mem_union.mp hi with hd | hg
        · obtain ⟨hs,hit⟩ := mem_filter.mp hd
          exact mem_filter.mpr ⟨(mem_sdiff.mp hs).1,hit.trans (keep i)⟩
        · exact mem_filter.mpr ⟨sub hg,hr.trans (gain i hg)⟩
      have cost : (V ∪ C).card*n ≤ T.card*a := by
        calc
          _ ≤ (V.card + C.card)*n := Nat.mul_le_mul_right n (card_union_le V C)
          _ = V.card*n + r*n := by rw [add_mul,sz]
          _ ≤ D.card*a + G.card*a := Nat.add_le_add paid co.1
          _ = (D ∪ G).card*a := by rw [card_union_of_disjoint dis,add_mul]
          _ ≤ _ := Nat.mul_le_mul_right a (card_le_card covered)
      have ts : T ⊆ S := filter_subset _ _
      refine ⟨V ∪ C,cost.trans (Nat.mul_le_mul_right a (card_le_card ts)),?_,cost⟩
      intro s hs B bs bc
      by_cases sep : Disjoint B G
      · have rem : B ⊆ S \ G := by
          intro i hi
          exact mem_sdiff.mpr ⟨bs hi,disjoint_left.mp sep hi⟩
        obtain ⟨i,hi,hit⟩ := sat s hs B rem bc
        exact ⟨i,hi,hit.trans (keep i)⟩
      · obtain ⟨i,hi,hg⟩ := not_disjoint_iff.mp sep
        exact ⟨i,hi,(best s hs B bs bc).1.trans (gain i hg)⟩
    · refine ⟨∅,by simp,?_,by simp⟩
      intro r hr G gs gc
      exact (h ⟨r,hr,G,gs,gc⟩).elim

end EJRBridge

namespace EJRBridge
open Finset
variable {n m a b : ℕ}
private lemma low (A : Fin n → Finset (Fin m)) (S : Finset (Fin n)) (hn : 0 < n)
    (hab : a ≤ b)
    (small : ∀ r, 1 ≤ r → ∀ G ⊆ S, is_ejr_cohesive_group A b r G → r*a ≤ b) :
    pair A a b S := by
  obtain ⟨U, hU, cU, hcov⟩ := early A a S hn
  let T := S.filter fun i => 1 ≤ (A i ∩ U).card
  let p : Fin n → ℚ := fun i =>
    (if i ∈ S then (b : ℚ) / n else 0) -
    (if i ∈ T then (a : ℚ) / n else 0)
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have habq : (a : ℚ) ≤ b := by exact_mod_cast hab
  have p0 : ∀ i, 0 ≤ p i := by
    intro i
    dsimp only [p]
    by_cases hit : i ∈ T
    · have hi : i ∈ S := (mem_filter.mp hit).1
      rw [if_pos hi, if_pos hit]
      exact sub_nonneg.mpr (div_le_div_of_nonneg_right habq hnq.le)
    · rw [if_neg hit, sub_zero]
      split_ifs <;> positivity
  have afford : ∀ r, 1 ≤ r → ∀ G ⊆ S, is_ejr_cohesive_group A b r G →
      ∀ i ∈ G, (r : ℚ) ≤ ((A i ∩ U).card : ℚ) + p i * G.card := by
    intro r hr G hGS hc i hi
    have hs : (r : ℚ) * n ≤ (G.card : ℚ) * b := by exact_mod_cast hc.1
    dsimp only [p]
    rw [if_pos (hGS hi)]
    by_cases hit : i ∈ T
    · rw [if_pos hit, ← sub_div, div_mul_eq_mul_div₀]
      have hu : (1 : ℚ) ≤ (A i ∩ U).card := by
        exact_mod_cast (show 1 ≤ (A i ∩ U).card from (mem_filter.mp hit).2)
      have hb : 0 < b := by
        by_contra! hz
        have hsize := hc.1
        rw [Nat.eq_zero_of_le_zero hz, Nat.mul_zero] at hsize
        exact (not_le_of_gt (Nat.mul_pos (show 0 < r from hr) hn)) hsize
      have hbq : (0 : ℚ) < b := by exact_mod_cast hb
      have hsmall : (r : ℚ) * a ≤ b := by exact_mod_cast small r hr G hGS hc
      have hgap : (r : ℚ) - 1 ≤ ((b : ℚ) - a) * G.card / n := by
        apply (le_div_iff₀ hnq).2
        apply le_of_mul_le_mul_left _ hbq
        nlinarith only [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr habq),
          mul_le_mul_of_nonneg_right hsmall hnq.le]
      linarith only [hu, hgap]
    · rw [if_neg hit, sub_zero, div_mul_eq_mul_div₀]
      have hbase : (r : ℚ) ≤ (b : ℚ) * G.card / n := by
        rw [le_div_iff₀ hnq, mul_comm (b : ℚ)]
        exact hs
      exact hbase.trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨V, huv, cost, cV⟩ := finish A S U p hn p0 afford
  have charge (D : Finset (Fin n)) (c : ℕ) :
      (∑ i : Fin n, if i ∈ D then (c : ℚ) / n else 0) =
        (D.card : ℚ) * ((c : ℚ) / n) := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  have total : (∑ i, p i) =
      (S.card : ℚ) * ((b : ℚ) / n) - (T.card : ℚ) * ((a : ℚ) / n) := by
    dsimp only [p]
    rw [sum_sub_distrib, charge, charge]
  rw [total] at cost
  have paid : (U.card : ℚ) ≤ (T.card : ℚ) * ((a : ℚ) / n) := by
    rw [← mul_div_assoc, le_div_iff₀ hnq]
    change U.card * n ≤ T.card * a at hcov
    exact_mod_cast hcov
  have budget : (V.card : ℚ) ≤ (S.card : ℚ) * ((b : ℚ) / n) := by
    linarith only [cost, paid]
  rw [← mul_div_assoc, le_div_iff₀ hnq] at budget
  refine ⟨U, V, huv, hU, ?_, ?_, cV⟩
  · exact_mod_cast budget
  · intro r hr G hGS hc _
    exact cU r hr G hGS hc
end EJRBridge

namespace EJRBridge
open Finset
variable {n m a b : ℕ}

private lemma mergeCost {S G : Finset (Fin n)} {V C : Finset (Fin m)}
    {t : ℕ} (sub : G ⊆ S) (first : V.card*n ≤ (S \ G).card*t)
    (second : C.card*n ≤ G.card*t) : (V ∪ C).card*n ≤ S.card*t := by
  have cost := Nat.mul_le_mul_right n (card_union_le V C)
  rw [add_mul] at cost
  have size := card_sdiff_add_card_eq_card sub
  exact cost.trans ((Nat.add_le_add first second).trans (by rw [← add_mul,size]))

set_option maxHeartbeats 1500000 in
private lemma solve (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    (hab : a ≤ b) (S : Finset (Fin n)) : pair A a b S := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases small : ∀ r, 1 ≤ r → ∀ G ⊆ S, is_ejr_cohesive_group A b r G → r*a ≤ b
    · exact low A S hn hab small
    push Not at small
    obtain ⟨z,hz,F,fs,cf,hlarge⟩ := small
    obtain ⟨L,G,pos,sub,nonempty,co,best⟩ :=
      ejr_largest_block A S hn ⟨z,hz,F,fs,cf⟩
    have large : b < L*a := hlarge.trans_le (Nat.mul_le_mul_right _ (best z hz F fs cf).1)
    obtain ⟨U,V,uv,ue,vl,earlyRep,lateRep⟩ := ih (S \ G) (sdiff_ssubset sub nonempty)
    obtain ⟨C,common,csize⟩ := exists_subset_card_eq co.2
    let d := min L (G.card*a/n)
    obtain ⟨D,inc,dsize⟩ := exists_subset_card_eq (show d ≤ C.card by
      rw [csize]; exact min_le_left _ _)
    refine ⟨U ∪ D,V ∪ C,union_subset_union uv inc,
      mergeCost sub ue ?_,mergeCost sub vl ?_,?_,?_⟩
    · rw [dsize]
      exact (Nat.le_div_iff_mul_le hn).mp (min_le_right _ _)
    · rw [csize]
      exact co.1
    · intro r hr H hs hc clean
      by_cases dis : Disjoint H G
      · obtain ⟨i,hi,p⟩ := earlyRep r hr H
          (fun i hi => mem_sdiff.mpr ⟨hs hi,disjoint_left.mp dis hi⟩) hc clean
        exact ⟨i,hi,p.trans (card_le_card (inter_subset_inter_left subset_union_left))⟩
      obtain ⟨i,hi,hg⟩ := not_disjoint_iff.mp dis
      have up : is_ejr_cohesive_group A b r H := ⟨hc.1.trans (Nat.mul_le_mul_left _ hab),hc.2⟩
      have le := (best r hr H hs up).1
      have fits : r*n ≤ G.card*a := by
        by_contra! exceeds
        have cap : (univ.filter fun c => ∀ i ∈ H, c ∈ A i).card < L := by
          by_contra! plenty
          have more : G.card < H.card :=
            Nat.lt_of_mul_lt_mul_right (exceeds.trans_le hc.1)
          have big : is_ejr_cohesive_group A b L H :=
            ⟨co.1.trans (Nat.mul_le_mul_right _ more.le),plenty⟩
          exact more.not_ge ((best L pos H hs big).2 rfl)
        exact exceeds.not_ge (clean L G co dis large cap)
      have enough : r ≤ D.card := by
        rw [dsize]
        exact le_min le ((Nat.le_div_iff_mul_le hn).mpr fits)
      refine ⟨i,hi,enough.trans (card_le_card ?_)⟩
      intro c hc
      exact mem_inter.mpr ⟨(mem_filter.mp (common (inc hc))).2 i hg,mem_union_right _ hc⟩
    · intro r hr H hs hc
      by_cases dis : Disjoint H G
      · obtain ⟨i,hi,p⟩ := lateRep r hr H
          (fun i hi => mem_sdiff.mpr ⟨hs hi,disjoint_left.mp dis hi⟩) hc
        exact ⟨i,hi,p.trans (card_le_card (inter_subset_inter_left subset_union_left))⟩
      obtain ⟨i,hi,hg⟩ := not_disjoint_iff.mp dis
      have enough : r ≤ C.card := csize.symm ▸ (best r hr H hs hc).1
      refine ⟨i,hi,enough.trans (card_le_card ?_)⟩
      intro c hc
      exact mem_inter.mpr ⟨(mem_filter.mp (common hc)).2 i hg,mem_union_right _ hc⟩
end EJRBridge

open Finset in

theorem ejr_two_sizes_crossing_bound {n m a b : ℕ} (A : Fin n → Finset (Fin m))
    (hn : 0 < n) (hab : a ≤ b) (hb : b ≤ m) :
    ∃ U V : Finset (Fin m), U.card = a ∧ U ⊆ V ∧ is_ejr_committee A b V ∧
      ∀ r, 1 ≤ r → ∀ G, is_ejr_cohesive_group A a r G →
        (r = 1 ∨ ∀ s H, is_ejr_cohesive_group A b s H → ¬ Disjoint G H →
          b < s*a → (univ.filter fun c => ∀ i ∈ G, c ∈ A i).card < s → r*n ≤ H.card*a) →
        ∃ i ∈ G, r ≤ (A i ∩ U).card := by
  obtain ⟨X,Y,xy,hx,hy,early,late⟩ := EJRBridge.solve A hn hab univ
  rw [card_univ,Fintype.card_fin,mul_comm n a] at hx
  rw [card_univ,Fintype.card_fin,mul_comm n b] at hy
  have xs := Nat.le_of_mul_le_mul_right hx hn
  have ys := Nat.le_of_mul_le_mul_right hy hn
  obtain ⟨V,yv,_,vs⟩ := exists_subsuperset_card_eq (subset_univ Y) ys
    (show b ≤ (univ : Finset (Fin m)).card by simpa using hb)
  obtain ⟨U,xu,uv,us⟩ := exists_subsuperset_card_eq (xy.trans yv) xs (hab.trans vs.ge)
  refine ⟨U,V,us,uv,⟨vs,?_⟩,?_⟩
  · intro r hr G co
    obtain ⟨i,hi,h⟩ := late r hr G (subset_univ _) co
    exact ⟨i,hi,h.trans (card_le_card (inter_subset_inter_left yv))⟩
  · intro r hr G co mark
    have clean : EJRBridge.clear A a b r G := by
      rcases mark with rfl | h
      · intro s H ch _ large _
        have pa : 0 < a := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at large
        have pb : 0 < b := pa.trans_le hab
        rw [one_mul]
        apply Nat.le_of_mul_le_mul_right _ pb
        calc
          n*b ≤ n*(s*a) := Nat.mul_le_mul_left _ large.le
          _ = s*n*a := by ac_rfl
          _ ≤ H.card*b*a := Nat.mul_le_mul_right _ ch.1
          _ = H.card*a*b := by ac_rfl
      · exact h
    obtain ⟨i,hi,h⟩ := early r hr G (subset_univ _) co clean
    exact ⟨i,hi,h.trans (card_le_card (inter_subset_inter_left xu))⟩
