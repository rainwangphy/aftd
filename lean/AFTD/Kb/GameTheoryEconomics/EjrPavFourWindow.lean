import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.EjrPavSatisfiesEjr
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ejr_pav_four_window

Topic: social_choice   Node: dd2f99f17bde

Provenance: original. Related work: OP-22, arXiv:2007.01795 Q2. Compare arXiv:1407.8269 Theorem 10 for a harmonic optimum at its own size, arXiv:2302.01989 Proposition 8 for some nested pair, and the AFTD result ejr_ranking_four_sizes for a window without a specified committee. The two sharpness examples arose in experiments 83415 and 83436. See ejr_unique_pav_no_three and ejr_unique_pav_no_two_deletions for sharp limits at both ends.

Let A be any approval profile on n voters and m candidates with n positive. Let W be any nonempty committee of size k, with k+2 at most m, maximizing the sum over voters of the harmonic number of their approved winner count among all committees of size k. There is a subset B of W satisfying EJR at size k−1, W itself satisfies EJR at size k, and there exist committees X and V with W ⊆ X ⊆ V satisfying EJR at sizes k+1 and k+2 respectively.
-/

namespace EJRGrow
open Finset

set_option maxHeartbeats 2400000 in
theorem triple {n m k : ℕ} (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    (W : Finset (Fin m)) (hk : W.card ≤ k) (km : k ≤ m)
    (bad : ¬ ∃ V, W ⊆ V ∧ is_ejr_committee A k V) (gap : k = W.card + 2) :
    ∃ T : Finset (Fin m), Disjoint W T ∧ T.card = 3 ∧
      3 * (n : ℚ) ≤ (k : ℚ) * ∑ i, ((A i ∩ T).card : ℚ) /
        ((A i ∩ (W ∪ T)).card : ℚ) := by
  classical
  let Active := fun (T : Finset (Fin m)) (r : ℕ) (G : Finset (Fin n)) =>
    1 ≤ r ∧ is_ejr_cohesive_group A k r G ∧
      ∀ i ∈ G, (A i ∩ (W ∪ T)).card < r
  have pick (T : Finset (Fin m)) (hd : Disjoint W T) (ht : T.card ≤ 2) :
      ∃ r G, Active T r G ∧ (∀ s H, Active T s H → s ≤ r) ∧
        ∃ c ∉ W ∪ T, ∀ i ∈ G, c ∈ A i := by
    let levels := (range (m+1)).filter fun r => ∃ G, Active T r G
    have inL (r G) (a : Active T r G) : r ∈ levels := by
      have le := a.2.1.2.trans (card_le_univ _)
      rw [Fintype.card_fin] at le
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),G,a⟩
    have ne : levels.Nonempty := by
      by_contra h
      obtain ⟨V,sub,_,size⟩ := exists_subsuperset_card_eq (subset_univ (W ∪ T))
        (show (W ∪ T).card ≤ k by rw [card_union_of_disjoint hd]; omega)
        (by simpa using km)
      apply bad
      refine ⟨V,subset_union_left.trans sub,size,?_⟩
      intro r one G co
      by_contra! no
      exact h ⟨r,inL r G ⟨one,co,fun i hi =>
        lt_of_le_of_lt (card_le_card (inter_subset_inter_left sub)) (no i hi)⟩⟩
    let r := levels.max' ne
    obtain ⟨G,a⟩ : ∃ G, Active T r G := (mem_filter.mp (max'_mem levels ne)).2
    refine ⟨r,G,a,fun s H b => le_max' levels s (inL s H b),?_⟩
    obtain ⟨one,co,low⟩ := a
    have hg : G.Nonempty := card_pos.mp (by
      have := lt_of_lt_of_le (Nat.mul_pos one hn) co.1
      by_contra! z
      simp [show G.card = 0 by omega] at this)
    by_contra! no
    obtain ⟨i,hi⟩ := hg
    apply (low i hi).not_ge
    refine co.2.trans (card_le_card ?_)
    intro c hc
    have ok := (mem_filter.mp hc).2
    refine mem_inter.mpr ⟨ok i hi,?_⟩
    by_contra miss
    obtain ⟨j,hj,noapp⟩ := no c miss
    exact noapp (ok j hj)
  have ratio (w s t : ℕ) (le : s ≤ t) :
      (s : ℚ) / ((w+s : ℕ) : ℚ) ≤ (t : ℚ) / ((w+t : ℕ) : ℚ) := by
    by_cases z : w+s = 0
    · rw [z,Nat.cast_zero,div_zero]
      positivity
    have p : 0 < ((w+s : ℕ) : ℚ) := by exact_mod_cast (show 0 < w+s by omega)
    have q : 0 < ((w+t : ℕ) : ℚ) := by exact_mod_cast (show 0 < w+t by omega)
    rw [div_le_div_iff₀ p q]
    exact_mod_cast (show s * (w+t) ≤ t * (w+s) by
      nlinarith only [Nat.mul_le_mul_left w le])
  have grow (j : ℕ) (hj : j ≤ 3) :
      ∃ (T : Finset (Fin m)) (q : Fin n → ℚ), Disjoint W T ∧ T.card = j ∧
        (j : ℚ) * n ≤ (k : ℚ) * ∑ i, q i ∧
        (∀ i, q i ≤ ((A i ∩ T).card : ℚ) / ((A i ∩ (W ∪ T)).card : ℚ)) ∧
        (∀ r G, Active T r G → ∀ i, q i ≤ ((A i ∩ T).card : ℚ) / r) := by
    induction j with
    | zero =>
      refine ⟨∅,fun _ => 0,by simp,by simp,by simp,?_,?_⟩
      · intro i; simp
      · intro r G a i; simp
    | succ j ih =>
      obtain ⟨T,q,hd,sz,paid,actual,rate⟩ := ih (by omega)
      obtain ⟨r,G,a,top,c,miss,common⟩ := pick T hd (by omega)
      have mc : c ∉ T := fun h => miss (mem_union_right _ h)
      have mw : c ∉ W := fun h => miss (mem_union_left _ h)
      have hd' : Disjoint W (insert c T) := disjoint_insert_right.mpr ⟨mw,hd⟩
      have rp : 0 < (r : ℚ) := by exact_mod_cast (show 0 < r from a.1)
      let price := fun i => if i ∈ G then 1 / (r : ℚ) else 0
      let q' := fun i => q i + price i
      have inc (i) : (A i ∩ T).card ≤ (A i ∩ insert c T).card :=
        card_le_card (inter_subset_inter_left (subset_insert c T))
      have added (i) (hi : i ∈ G) :
          (A i ∩ insert c T).card = (A i ∩ T).card + 1 := by
        have eq : A i ∩ insert c T = insert c (A i ∩ T) := by
          ext x
          by_cases h : x = c
          · subst x; simp [common i hi]
          · simp [h]
        rw [eq,card_insert_of_notMem (fun h => mc (mem_inter.mp h).2)]
      have now (i) : q' i ≤ ((A i ∩ insert c T).card : ℚ) / r := by
        by_cases hi : i ∈ G
        · simp only [q',price,if_pos hi,added i hi,Nat.cast_add,Nat.cast_one,add_div]
          exact add_le_add (rate r G a i) le_rfl
        · simp only [q',price,if_neg hi,add_zero]
          exact (rate r G a i).trans (div_le_div_of_nonneg_right
            (by exact_mod_cast inc i) rp.le)
      refine ⟨insert c T,q',hd',by rw [card_insert_of_notMem mc,sz],?_,?_,?_⟩
      · have sumPrice : ∑ i, price i = (G.card : ℚ) * (1 / (r : ℚ)) := by
          simp [price]
        have gain : (n : ℚ) ≤ (k : ℚ) * ∑ i, price i := by
          rw [sumPrice,← mul_assoc,← mul_div_assoc,mul_one,le_div_iff₀ rp]
          rw [mul_comm (n : ℚ),mul_comm (k : ℚ)]
          exact_mod_cast a.2.1.1
        simp only [q',sum_add_distrib,Nat.cast_succ,add_mul,one_mul,mul_add]
        exact add_le_add paid gain
      · intro i
        rw [inter_union_distrib_left,card_union_of_disjoint
          (hd'.mono inter_subset_right inter_subset_right)]
        by_cases hi : i ∈ G
        · have low := a.2.2 i hi
          rw [inter_union_distrib_left,card_union_of_disjoint
            (hd.mono inter_subset_right inter_subset_right)] at low
          have pos : 0 < ((A i ∩ W).card : ℚ) + (A i ∩ insert c T).card := by
            rw [added i hi,Nat.cast_add,Nat.cast_one]
            positivity
          have le : (A i ∩ W).card + (A i ∩ insert c T).card ≤ r := by
            rw [added i hi]; omega
          exact (now i).trans (div_le_div_of_nonneg_left (by positivity)
            (by rw [Nat.cast_add]; exact pos) (by exact_mod_cast le))
        · have prev := actual i
          rw [inter_union_distrib_left,card_union_of_disjoint
            (hd.mono inter_subset_right inter_subset_right)] at prev
          simp only [q',price,if_neg hi,add_zero]
          exact prev.trans (ratio _ _ _ (inc i))
      · intro s H b i
        have sub : W ∪ T ⊆ W ∪ insert c T :=
          union_subset_union (by exact Subset.rfl) (subset_insert c T)
        have old : Active T s H := ⟨b.1,b.2.1,fun x hx =>
          lt_of_le_of_lt (card_le_card (inter_subset_inter_left sub)) (b.2.2 x hx)⟩
        have sp : 0 < s := b.1
        exact (now i).trans (div_le_div_of_nonneg_left (by positivity)
          (by exact_mod_cast sp) (by exact_mod_cast top s H old))
  obtain ⟨T,q,hd,sz,paid,actual,_⟩ := grow 3 le_rfl
  refine ⟨T,hd,sz,?_⟩
  norm_num only [Nat.cast_ofNat] at paid
  exact paid.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun i _ => actual i)) (by positivity))

end EJRGrow

namespace EJRWindowPAV
open Finset EJRHarm
variable {n m : ℕ} (A : Fin n → Finset (Fin m))

private theorem lower (a j : ℕ) : (j : ℚ)/((a+j : ℕ) : ℚ) ≤
    harmonic (a+j) - harmonic a := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc,harmonic_succ,Nat.cast_succ j,add_div,one_div]
    have le : (j : ℚ) / ((a+j+1 : ℕ) : ℚ) ≤ (j : ℚ) / ((a+j : ℕ) : ℚ) := by
      by_cases zero : j = 0
      · simp [zero]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by push_cast; linarith)
    linarith

private theorem gain (W T : Finset (Fin m)) (hd : Disjoint W T) :
    ∑ c ∈ T, loss A (W ∪ T) c ≤ score A (W ∪ T) - score A W := by
  rw [sum_loss A _ _ subset_union_right,score,score,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [inter_union_distrib_left,card_union_of_disjoint
    (hd.mono inter_subset_right inter_subset_right)]
  exact lower _ _

set_option maxHeartbeats 600000 in
private theorem two (W : Finset (Fin m)) (hn : 0 < n) (hw : 0 < W.card) (hm : W.card + 2 ≤ m)
    (opt : ∀ U : Finset (Fin m), U.card = W.card → score A U ≤ score A W) :
    ∃ V, W ⊆ V ∧ is_ejr_committee A (W.card + 2) V := by
  by_contra bad
  obtain ⟨T,hd,sz,cred⟩ := EJRGrow.triple A hn W (by omega) hm bad rfl
  have price : 3 * (n : ℚ) / (W.card+2) ≤ ∑ c ∈ T, loss A (W ∪ T) c := by
    rw [sum_loss A _ _ subset_union_right,div_le_iff₀ (by positivity),mul_comm _ ((W.card : ℚ)+2)]
    push_cast at cred
    exact cred
  have total := all_loss A (W ∪ T)
  rw [sum_union hd] at total
  let p : ℚ := ((n : ℚ) - 3 * n / (W.card+2)) / W.card
  have avg : ∑ c ∈ W, loss A (W ∪ T) c ≤ ∑ _ ∈ W, p := by
    rw [sum_const,nsmul_eq_mul]
    unfold p
    rw [mul_div_cancel₀ _ (by positivity : (W.card : ℚ) ≠ 0)]
    linarith
  obtain ⟨c,hc,hp⟩ := exists_le_of_sum_le (card_pos.mp hw) avg
  have s : ((W ∪ T).erase c).card = W.card + 2 := by
    rw [card_erase_of_mem (mem_union_left _ hc),card_union_of_disjoint hd,sz]
    omega
  obtain ⟨B,bsize,bhi⟩ := trim A ((W ∪ T).erase c) (by omega)
  rw [s,Nat.cast_add,Nat.cast_ofNat] at bhi
  have blo := next_bound A opt B (by omega)
  have arith : p + (n : ℚ)/(W.card+2) + (n : ℚ)/(W.card+1) < 3 * n / (W.card+2) := by
    have hw' : 0 < (W.card : ℚ) := by positivity
    unfold p
    field_simp
    linarith
  have g := gain A W T hd
  unfold loss at hp
  linarith

private theorem optimal_next {W : Finset (Fin m)} (hn : 0 < n)
    (opt : ∀ U : Finset (Fin m), U.card = W.card → score A U ≤ score A W)
    (bad : ¬ ∀ r, 1 ≤ r → ∀ G, is_ejr_cohesive_group A (W.card+1) r G →
      ∃ i ∈ G, r ≤ (A i ∩ W).card) :
    ∃ X, W ⊆ X ∧ X.card = W.card + 1 ∧
      ∀ U : Finset (Fin m), U.card = X.card → score A U ≤ score A X := by
  push Not at bad
  obtain ⟨r,hr,G,hg,low⟩ := bad
  obtain ⟨c,hc,le⟩ := breach A hn hr G hg low
  push_cast at le
  refine ⟨insert c W,subset_insert _ _,card_insert_of_notMem hc,?_⟩
  intro U sz
  rw [card_insert_of_notMem hc] at sz
  exact (next_bound A opt U sz).trans le

private theorem mid {W : Finset (Fin m)} (hn : 0 < n) (hm : W.card+1 ≤ m)
    (opt : ∀ U : Finset (Fin m), U.card = W.card → score A U ≤ score A W) :
    ∃ X, W ⊆ X ∧ is_ejr_committee A (W.card+1) X := by
  by_cases ok : ∀ r, 1 ≤ r → ∀ G, is_ejr_cohesive_group A (W.card+1) r G →
      ∃ i ∈ G, r ≤ (A i ∩ W).card
  · obtain ⟨X,hx,s⟩ := exists_superset_card_eq (s := W) (Nat.le_succ _)
      (show W.card+1 ≤ Fintype.card (Fin m) by simpa using hm)
    refine ⟨X,hx,s,?_⟩
    intro r hr G g
    obtain ⟨i,hi,h⟩ := ok r hr G g
    exact ⟨i,hi,h.trans (card_le_card (inter_subset_inter_left hx))⟩
  obtain ⟨X,sub,sz,best⟩ := optimal_next A hn opt ok
  exact ⟨X,sub,sz ▸ ejr_pav_satisfies_ejr A hn X best⟩

private theorem previous (W : Finset (Fin m)) (hn : 0 < n) (hw : 0 < W.card)
    (opt : ∀ U : Finset (Fin m), U.card = W.card → score A U ≤ score A W) :
    ∃ B ⊆ W, is_ejr_committee A (W.card-1) B := by
  have bd : ∑ c ∈ W, loss A W c ≤ ∑ _ ∈ W, (n : ℚ)/W.card := by
    rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity : (W.card : ℚ) ≠ 0)]
    exact all_loss A W
  obtain ⟨c,hc,le⟩ := exists_le_of_sum_le (card_pos.mp hw) bd
  refine ⟨W.erase c,erase_subset ..,card_erase_of_mem hc,?_⟩
  intro r hr G g
  by_contra! bad
  have pos : 0 < W.card - 1 :=
    Nat.pos_of_mul_pos_left (lt_of_lt_of_le (Nat.mul_pos hr hn) g.1)
  obtain ⟨x,hx,gain⟩ := breach A hn hr G g bad
  have strict : (n : ℚ)/W.card < (n : ℚ)/((W.card-1 : ℕ) : ℚ) :=
    div_lt_div_of_pos_left (by positivity) (by positivity)
      (by exact_mod_cast (show W.card-1 < W.card by omega))
  have small := opt (insert x (W.erase c)) (by
    rw [card_insert_of_notMem hx,card_erase_of_mem hc]; omega)
  unfold loss at le
  linarith

end EJRWindowPAV

open Finset EJRWindowPAV

theorem ejr_pav_four_window {n m : ℕ} (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    (W : Finset (Fin m)) (hw : 0 < W.card) (hm : W.card + 2 ≤ m)
    (opt : ∀ U : Finset (Fin m), U.card = W.card →
      (∑ i, harmonic (A i ∩ U).card) ≤ ∑ i, harmonic (A i ∩ W).card) :
    (∃ B ⊆ W, is_ejr_committee A (W.card-1) B) ∧ is_ejr_committee A W.card W ∧
    ∃ X V, W ⊆ X ∧ X ⊆ V ∧
      is_ejr_committee A (W.card + 1) X ∧ is_ejr_committee A (W.card + 2) V := by
  refine ⟨previous A W hn hw opt,ejr_pav_satisfies_ejr A hn W opt,?_⟩
  by_cases ok : ∀ r, 1 ≤ r → ∀ G, is_ejr_cohesive_group A (W.card+1) r G →
      ∃ i ∈ G, r ≤ (A i ∩ W).card
  · obtain ⟨V,sub,ej⟩ := two A W hn hw hm opt
    obtain ⟨X,hx,xv,size⟩ := exists_subsuperset_card_eq sub (Nat.le_succ _)
      (show W.card + 1 ≤ V.card by rw [ej.1]; omega)
    refine ⟨X,V,hx,xv,⟨size,?_⟩,ej⟩
    intro r hr G g
    obtain ⟨i,hi,h⟩ := ok r hr G g
    exact ⟨i,hi,h.trans (card_le_card (inter_subset_inter_left hx))⟩
  obtain ⟨X,sub,sz,best⟩ := optimal_next A (W := W) hn opt ok
  obtain ⟨V,xv,ej⟩ := mid A (W := X) hn (by omega) best
  rw [sz,show W.card+1+1 = W.card+2 by omega] at ej
  exact ⟨X,V,sub,xv,sz ▸ ejr_pav_satisfies_ejr A hn X best,ej⟩
