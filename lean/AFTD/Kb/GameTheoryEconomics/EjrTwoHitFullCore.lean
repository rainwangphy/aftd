import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.EjrHighReserveCompletion
import AFTD.Kb.GameTheoryEconomics.EjrTwoHitCertificate

/-!
# ejr_two_hit_full_core

Topic: social_choice   Node: 4249df9719f7

Provenance: helper lemma. IN-3440, OP-22. Approval rankings, arXiv:2007.01795 §7.1 Q2. Generalizes the construction of ejr_two_hit_certificate to all early levels. Rescale ejr_high_reserve_completion to include every positive late level. The conditions are sufficient only, as in 92834.

Fix an approval profile on n positive voters and m candidates, integers 0<a≤b and a positive integer scale L. Let S be a voter subset, H a list of k voter sets, and d,p nonnegative integer functions on voters. Each voter i of S belongs to at least d(i) entries of H and each such entry has at least d(i)+2 common candidates. On S require aL≤p(i) and bL≤p(i)+d(i)aL. Assume knL plus the sum of p on S is at most |S|bL. For every level r with ra>b and every r-cohesive group G at b inside S, require one of the following. Some member has d at least r, or a subset T of G with |T|a≥n has d at least r−1 throughout, or a subset T of G with |T|a≥n and sum of p at least 2nL has d at least r−2 throughout. Then some nested candidate sets W contained in V with n|W|≤a|S| and n|V|≤b|S| satisfy every positive cohesive demand inside S at a and b respectively.
-/

namespace EJRTwoFree
open Finset
variable {n m a b L : ℕ}

private def hit (A : Fin n → Finset (Fin m)) (W : Finset (Fin m)) (i : Fin n) :=
  (A i ∩ W).card
private def common (A : Fin n → Finset (Fin m)) (G : Finset (Fin n)) :=
  univ.filter fun c => ∀ i ∈ G, c ∈ A i

private lemma more {A : Fin n → Finset (Fin m)} {V W : Finset (Fin m)} (vw : V ⊆ W)
    (i : Fin n) : hit A V i ≤ hit A W i := card_le_card (inter_subset_inter_left vw)

private lemma raiseOne (A : Fin n → Finset (Fin m)) (G : Finset (Fin n)) (W : Finset (Fin m)) :
    ∃ V : Finset (Fin m), W ⊆ V ∧ V.card ≤ W.card + 1 ∧
      ∀ i ∈ G, min (common A G).card (hit A W i + 1) ≤ hit A V i := by
  by_cases h : common A G ⊆ W
  · refine ⟨W,Subset.rfl,by omega,fun i hi => (min_le_left _ _).trans (card_le_card ?_)⟩
    intro c hc
    exact mem_inter.mpr ⟨(mem_filter.mp hc).2 i hi,h hc⟩
  obtain ⟨c,cm,no⟩ := not_subset.mp h
  refine ⟨insert c W,subset_insert _ _,card_insert_le _ _,fun i hi => ?_⟩
  unfold hit
  rw [inter_insert_of_mem ((mem_filter.mp cm).2 i hi),
    card_insert_of_notMem (fun h => no (mem_inter.mp h).2)]
  exact min_le_right _ _

private lemma supply {k : ℕ} (A : Fin n → Finset (Fin m)) (H : Fin k → Finset (Fin n))
    (d : Fin n → ℕ) (S : Finset (Fin n))
    (many : ∀ i ∈ S, d i ≤ (univ.filter fun j => i ∈ H j).card)
    (room : ∀ j, ∀ i ∈ S, i ∈ H j → d i + 2 ≤ (common A (H j)).card)
    (V : Finset (Fin m)) :
    ∃ W : Finset (Fin m), V ⊆ W ∧ W.card ≤ V.card + k ∧
      ∀ i ∈ S, d i + min 2 (hit A V i) ≤ hit A W i := by
  classical
  have go (T : Finset (Fin k)) : ∃ W : Finset (Fin m), V ⊆ W ∧ W.card ≤ V.card + T.card ∧
      ∀ i ∈ S, min (d i) (T.filter fun j => i ∈ H j).card + min 2 (hit A V i) ≤ hit A W i := by
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨V,Subset.rfl,by simp,fun i _ => by simp⟩
    | @insert j T outside ih =>
      obtain ⟨W,vw,size,gain⟩ := ih
      obtain ⟨U,wu,sz,up⟩ := raiseOne A (H j) W
      refine ⟨U,vw.trans wu,by rw [card_insert_of_notMem outside]; omega,?_⟩
      intro i hi
      have prev := gain i hi
      rw [filter_insert]
      by_cases ij : i ∈ H j
      · simp only [if_pos ij,card_insert_of_notMem (fun e => outside (mem_filter.mp e).1)]
        have inc := up i ij
        have enough := room j i hi ij
        omega
      rw [if_neg ij]
      exact prev.trans (more wu i)
  obtain ⟨W,vw,cost,h⟩ := go univ
  refine ⟨W,vw,by simpa using cost,fun i hi => ?_⟩
  simpa only [min_eq_left (many i hi)] using h i hi

private def reserve (a b x : ℕ) := b - x*a
private def zeroCost (a u : ℕ) := if u = 0 then a else 0
private def hold (a b d u v : ℕ) :=
  max (zeroCost a u) (reserve a b (d + min 2 v))

private lemma cheaper {x y z u v : ℕ} (hh : x ≤ y) (gg : u ≤ v) :
    hold a b z y v ≤ hold a b z x u := by
  have c := Nat.mul_le_mul_right a (show z + min 2 u ≤ z + min 2 v by omega)
  unfold hold reserve zeroCost
  split_ifs <;> omega

private def early (r : ℕ) := if r ≤ 2 then 1 else r-1
private def late (r : ℕ) := if r ≤ 2 then r else r-1

private lemma order {r t : ℕ} (le : r ≤ t) (_hi : t ≤ m+2) :
    early r ≤ early t ∧ late r ≤ late t := by
  unfold early late
  split_ifs <;> omega

private def request (A : Fin n → Finset (Fin m)) (a b L : ℕ) (d p : Fin n → ℕ)
    (r : ℕ) (G : Finset (Fin n)) :=
  1 ≤ r ∧ r ≤ m+2 ∧ early r*n ≤ G.card*a ∧ late r ≤ (common A G).card ∧
    late r*n*L + (∑ i ∈ G, reserve a b (d i + min 2 (late r))*L) ≤ ∑ i ∈ G, p i

private def fit (A : Fin n → Finset (Fin m)) (a b L : ℕ) (d p : Fin n → ℕ)
    (S : Finset (Fin n)) (U V : Finset (Fin m)) :=
  U ⊆ V ∧ U.card*n + (∑ i ∈ S, zeroCost a (hit A U i)) ≤ S.card*a ∧
    V.card*n*L + (∑ i ∈ S, hold a b (d i) (hit A U i) (hit A V i)*L) ≤ ∑ i ∈ S, p i ∧
    ∀ r, ∀ G ⊆ S, request A a b L d p r G →
      ∃ i ∈ G, early r ≤ hit A U i ∧ late r ≤ hit A V i

private lemma choose (A : Fin n → Finset (Fin m)) {G : Finset (Fin n)} {r : ℕ}
    (lo : 1 ≤ r) (_hi : r ≤ m+2) (co : late r ≤ (common A G).card) :
    ∃ E F : Finset (Fin m), E ⊆ F ∧ E.card = early r ∧ F.card = late r ∧
      ∀ i ∈ G, E ⊆ A i ∧ F ⊆ A i := by
  have ef : early r ≤ late r := by unfold early late; split_ifs <;> omega
  obtain ⟨F,fs,fc⟩ := exists_subset_card_eq co
  obtain ⟨E,es,ec⟩ := exists_subset_card_eq (show early r ≤ F.card by omega)
  refine ⟨E,F,es,ec,fc,fun i hi => ?_⟩
  have all : F ⊆ A i := fun _ h => (mem_filter.mp (fs h)).2 i hi
  exact ⟨es.trans all,all⟩

private lemma decomp {S G : Finset (Fin n)} (gs : G ⊆ S)
    (f u : Fin n → ℕ) (small : ∀ i ∈ S \ G, f i ≤ u i)
    (g : Fin n → ℕ) (inside : ∀ i ∈ G, f i ≤ g i) :
    (∑ i ∈ S, f i) ≤ (∑ i ∈ S \ G, u i) + ∑ i ∈ G, g i := by
  rw [← sum_sdiff gs]
  exact Nat.add_le_add (sum_le_sum small) (sum_le_sum inside)

private lemma build (A : Fin n → Finset (Fin m)) (hn : 0 < n) (d p : Fin n → ℕ)
    (S : Finset (Fin n))
    (enough : ∀ i ∈ S, a*L ≤ p i ∧ b*L ≤ p i + d i*a*L) :
    ∃ U V, fit A a b L d p S U V := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let R := (range (m+3)).filter fun r => ∃ G ⊆ S, request A a b L d p r G
    have inside (r : ℕ) (G) (gs : G ⊆ S) (ok : request A a b L d p r G) : r ∈ R :=
      mem_filter.mpr ⟨mem_range.mpr (by have := ok.2.1; omega),G,gs,ok⟩
    by_cases empty : ¬R.Nonempty
    · refine ⟨∅,∅,Subset.rfl,?_,?_,fun r G gs ok => (empty ⟨r,inside r G gs ok⟩).elim⟩
      · simp [zeroCost,hit]
      simp only [card_empty,zero_mul,zero_add]
      refine sum_le_sum fun i hi => ?_
      obtain ⟨first,second⟩ := enough i hi
      simp only [hold,zeroCost,hit,inter_empty,card_empty,if_true,Nat.min_zero,add_zero,reserve]
      rcases le_total (b - d i*a) a with h|h
      · rwa [max_eq_left h]
      rw [max_eq_right h,Nat.sub_mul]
      omega
    obtain ⟨r,rr,best⟩ := R.exists_max_image id (not_not.mp empty)
    obtain ⟨G,gs,lo,hi,ear,co,pay⟩ := (mem_filter.mp rr).2
    have pos : 0 < early r := by unfold early; split <;> omega
    have nonempty : 0 < G.card := Nat.pos_of_mul_pos_right ((Nat.mul_pos pos hn).trans_le ear)
    have strict : S \ G ⊂ S := by
      refine ⟨sdiff_subset,fun h => ?_⟩
      have := card_le_card h
      have := card_sdiff_add_card_eq_card gs
      omega
    obtain ⟨U,V,uv,earlyCost,lateCost,sat⟩ :=
      ih _ strict (fun i h => enough i (mem_sdiff.mp h).1)
    obtain ⟨E,F,ef,ec,fc,all⟩ := choose A lo hi co
    have eu := subset_union_left (s₂ := E) (s₁ := U)
    have fv := subset_union_left (s₂ := F) (s₁ := V)
    have paid (i) (ig : i ∈ G) : early r ≤ hit A (U ∪ E) i ∧ late r ≤ hit A (V ∪ F) i := by
      rw [← ec,← fc]
      exact ⟨card_le_card (subset_inter (all i ig).1 subset_union_right),
        card_le_card (subset_inter (all i ig).2 subset_union_right)⟩
    refine ⟨U ∪ E,V ∪ F,union_subset_union uv ef,?_,?_,?_⟩
    · have z := decomp gs (fun i => zeroCost a (hit A (U ∪ E) i))
          (fun i => zeroCost a (hit A U i)) (fun i _ => by
            have h := more (A := A) eu i
            unfold zeroCost
            split_ifs <;> omega)
          (fun _ => 0) (fun i h => by
            have := (paid i h).1
            unfold zeroCost
            split_ifs <;> omega)
      simp only [sum_const_zero,add_zero] at z
      have cost := Nat.mul_le_mul_right n (card_union_le U E)
      rw [ec,add_mul] at cost
      have total := Nat.mul_le_mul_right a (le_of_eq (card_sdiff_add_card_eq_card gs))
      rw [add_mul] at total
      omega
    · have c := decomp gs
          (fun i => hold a b (d i) (hit A (U ∪ E) i) (hit A (V ∪ F) i)*L)
          (fun i => hold a b (d i) (hit A U i) (hit A V i)*L)
          (fun i _ => Nat.mul_le_mul_right _ (cheaper (more eu i) (more fv i)))
          (fun i => reserve a b (d i + min 2 (late r))*L) (fun i h => by
            apply Nat.mul_le_mul_right
            obtain ⟨e,f⟩ := paid i h
            have gain := Nat.mul_le_mul_right a (show d i + min 2 (late r) ≤ d i + min 2 (hit A (V ∪ F) i) by
              omega)
            unfold hold zeroCost reserve
            split_ifs <;> omega)
      have cost := Nat.mul_le_mul_right L (Nat.mul_le_mul_right n (card_union_le V F))
      rw [fc,add_mul,add_mul] at cost
      have total : (∑ i ∈ S \ G, p i) + ∑ i ∈ G, p i = ∑ i ∈ S, p i := sum_sdiff gs
      omega
    · intro j T ts good
      by_cases touch : ∃ i ∈ T, i ∈ G
      · obtain ⟨i,it,ig⟩ := touch
        have ord := order (show j ≤ r from best j (inside j T ts good)) hi
        exact ⟨i,it,ord.1.trans (paid i ig).1,ord.2.trans (paid i ig).2⟩
      obtain ⟨i,it,le,le'⟩ := sat j T
        (fun i h => mem_sdiff.mpr ⟨ts h,fun g => touch ⟨i,h,g⟩⟩) good
      exact ⟨i,it,le.trans (more eu i),le'.trans (more fv i)⟩

private lemma earlyRequest (A : Fin n → Finset (Fin m)) {S G : Finset (Fin n)}
    (d p : Fin n → ℕ)
    (enough : ∀ i ∈ S, a*L ≤ p i ∧ b*L ≤ p i + d i*a*L)
    {r : ℕ} (lo : 1 ≤ r) (gs : G ⊆ S) (co : is_ejr_cohesive_group A a r G) :
    request A a b L d p (if r = 1 then 1 else r+1) G := by
  let t := if r = 1 then 1 else r+1
  have er : early t = r := by unfold early t; split_ifs <;> omega
  have lr : late t = r := by unfold late t; split_ifs <;> omega
  have maxr : r ≤ m := co.2.trans (by simpa [common] using card_le_univ (common A G))
  refine ⟨by split <;> omega,by split <;> omega,by rw [er]; exact co.1,
    by rw [lr]; exact co.2,?_⟩
  rw [lr]
  have cost : r*n*L ≤ ∑ _i ∈ G, a*L := by
    rw [sum_const,smul_eq_mul,← mul_assoc]
    exact Nat.mul_le_mul_right _ co.1
  refine le_trans (Nat.add_le_add_right cost _) ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨h,hh⟩ := enough i (gs hi)
  have inc := Nat.mul_le_mul_right L (Nat.mul_le_mul_right a (show 1 ≤ min 2 r by omega))
  unfold reserve
  rw [Nat.sub_mul,add_mul,add_mul]
  rw [one_mul] at inc
  omega

private lemma finalBill {A : Fin n → Finset (Fin m)} (d p : Fin n → ℕ)
    (spos : 0 < L) {k : ℕ} {S : Finset (Fin n)} {U V W : Finset (Fin m)}
    (fit0 : fit A a b L d p S U V)
    (budget : k*n*L + (∑ i ∈ S, p i) ≤ S.card*b*L)
    (wc : W.card ≤ V.card + k)
    (gain : ∀ i ∈ S, d i + min 2 (hit A V i) ≤ hit A W i) :
    W.card*n + (∑ i ∈ S,
        let u := hit A U i
        let v := hit A W i
        if u = 0 then max a (b-v*a) else b-v*a) ≤ S.card*b := by
  let f (i : Fin n) := if hit A U i = 0 then max a (b-hit A W i*a)
    else b-hit A W i*a
  have taxes : ∑ i ∈ S, f i*L ≤ ∑ i ∈ S, hold a b (d i) (hit A U i) (hit A V i)*L := by
    refine sum_le_sum fun i hi => Nat.mul_le_mul_right _ ?_
    have z := Nat.mul_le_mul_right a (gain i hi)
    unfold f hold zeroCost reserve
    split_ifs <;> omega
  change W.card*n + (∑ i ∈ S, f i) ≤ _
  apply Nat.le_of_mul_le_mul_right _ spos
  rw [add_mul,sum_mul]
  have cmp := Nat.mul_le_mul_right L (Nat.mul_le_mul_right n wc)
  rw [add_mul,add_mul] at cmp
  have paid := fit0.2.2.1
  omega

end EJRTwoFree
open Finset EJRTwoFree

theorem ejr_two_hit_full_core {n m a b L k : ℕ} (A : Fin n → Finset (Fin m))
    (hn : 0 < n) (_ha : 0 < a) (ab : a ≤ b) (hL : 0 < L)
    (S : Finset (Fin n)) (H : Fin k → Finset (Fin n)) (d p : Fin n → ℕ)
    (many : ∀ i ∈ S, d i ≤ (univ.filter fun j => i ∈ H j).card)
    (room : ∀ j, ∀ i ∈ S, i ∈ H j → d i + 2 ≤
      (univ.filter fun c => ∀ v ∈ H j, c ∈ A v).card)
    (enough : ∀ i ∈ S, a*L ≤ p i ∧ b*L ≤ p i + d i*a*L)
    (budget : k*n*L + (∑ i ∈ S, p i) ≤ S.card*b*L)
    (cover : ∀ r, b < r*a → ∀ G ⊆ S, is_ejr_cohesive_group A b r G →
      (∃ i ∈ G, r ≤ d i) ∨
      (∃ T ⊆ G, n ≤ T.card*a ∧ ∀ i ∈ T, r ≤ d i + 1) ∨
      (∃ T ⊆ G, n ≤ T.card*a ∧ 2*n*L ≤ ∑ i ∈ T, p i ∧ ∀ i ∈ T, r ≤ d i + 2)) :
    ∃ W V : Finset (Fin m), W ⊆ V ∧ W.card*n ≤ S.card*a ∧ V.card*n ≤ S.card*b ∧
      (∀ r, 1 ≤ r → ∀ G ⊆ S, is_ejr_cohesive_group A a r G →
        ∃ i ∈ G, r ≤ (A i ∩ W).card) ∧
      (∀ r, 1 ≤ r → ∀ G ⊆ S, is_ejr_cohesive_group A b r G →
        ∃ i ∈ G, r ≤ (A i ∩ V).card) := by
  classical
  obtain ⟨U,V,ok⟩ := build A hn d p S enough
  obtain ⟨W,vw,wc,gain⟩ := supply A H d S many room V
  have hi : ∀ r, b < r*a → ∀ G ⊆ S, is_ejr_cohesive_group A b r G →
      ∃ i ∈ G, r ≤ hit A W i := by
    intro r big G gs co
    have r2 : 2 ≤ r := by
      by_contra! lt
      have z := Nat.mul_le_mul_right a (show r ≤ 1 by omega)
      omega
    have cm (T) (tg : T ⊆ G) : r ≤ (common A T).card := by
      refine co.2.trans (card_le_card fun c hc => mem_filter.mpr ⟨mem_univ _,?_⟩)
      exact fun i hi => (mem_filter.mp hc).2 i (tg hi)
    rcases cover r big G gs co with ⟨i,ig,h⟩|⟨T,tg,tc,one⟩|⟨T,tg,tc,pay,two⟩
    · exact ⟨i,ig,h.trans ((Nat.le_add_right _ _).trans (gain i (gs ig)))⟩
    · have ct : is_ejr_cohesive_group A a 1 T :=
        ⟨by simpa using tc,(show 1 ≤ r by omega).trans (cm T tg)⟩
      have need := earlyRequest A d p enough le_rfl (tg.trans gs) ct
      obtain ⟨i,it,_,hit1⟩ := ok.2.2.2 _ _ (tg.trans gs) need
      change 1 ≤ hit A V i at hit1
      refine ⟨i,tg it,le_trans ?_ (gain i (gs (tg it)))⟩
      have := one i it
      omega
    · have need : request A a b L d p 2 T := by
        refine ⟨by decide,by omega,by simpa [early] using tc,r2.trans (cm T tg),?_⟩
        have free : ∀ i ∈ T, reserve a b (d i + min 2 (late 2))*L = 0 := by
          intro i it
          have z := Nat.mul_le_mul_right a (two i it)
          change (b - (d i + 2)*a)*L = 0
          rw [Nat.sub_eq_zero_of_le (by omega),zero_mul]
        rw [sum_eq_zero free,add_zero]
        exact pay
      obtain ⟨i,it,_,hit2⟩ := ok.2.2.2 _ _ (tg.trans gs) need
      change 2 ≤ hit A V i at hit2
      refine ⟨i,tg it,le_trans ?_ (gain i (gs (tg it)))⟩
      have := two i it
      omega
  let q (i : Fin n) : ℚ := ((b - hit A W i*a : ℕ) : ℚ)
  have cost : W.card*(n:ℚ) + ∑ i ∈ S, q i ≤ S.card*(b:ℚ) := by
    have h := finalBill d p hL ok budget wc gain
    have hh : W.card*n + ∑ i ∈ S, (b - hit A W i*a) ≤ S.card*b := by
      refine le_trans (Nat.add_le_add_left (sum_le_sum ?_) _) h
      intro i _
      dsimp only
      split_ifs
      · exact le_max_right _ _
      · exact le_rfl
    unfold q
    exact_mod_cast hh
  have ready (i : Fin n) (_ : i ∈ S) :
      ((if b < ((A i ∩ W).card+1)*(b+1) then 0
        else b-(A i ∩ W).card*(b+1) : ℕ) : ℚ) ≤ q i := by
    have h := Nat.mul_le_mul_right (b+1) (show 1 ≤ (A i ∩ W).card+1 by omega)
    rw [one_mul] at h
    rw [if_pos (by omega), Nat.cast_zero]
    unfold q
    positivity
  have price (r : ℕ) (high : b < r*(b+1)) (G) (gs : G ⊆ S)
      (cg : is_ejr_cohesive_group A b r G) (miss : ∀ i ∈ G, (A i ∩ W).card < r) :
      (n:ℚ) ≤ ∑ i ∈ G, q i / ((r-(A i ∩ W).card : ℕ) : ℚ) := by
    have rp : 0 < r := Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) high)
    have low : r*a ≤ b := by
      by_contra! large
      obtain ⟨i,ig,ok⟩ := hi r large G gs cg
      exact (miss i ig).not_ge ok
    have z : (0:ℚ) < r := by exact_mod_cast rp
    refine le_trans (b := ∑ _i ∈ G, (b:ℚ)/r) ?_ (sum_le_sum fun i ig => ?_)
    · rw [sum_const,nsmul_eq_mul,← mul_div_assoc]
      apply (le_div_iff₀ z).mpr
      exact_mod_cast (show n*r ≤ G.card*b by rw [mul_comm n]; exact cg.1)
    · have lt : hit A W i < r := miss i ig
      have pos : (0:ℚ) < ((r-(A i ∩ W).card : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt (miss i ig)
      apply (div_le_div_iff₀ z pos).mpr
      unfold q hit
      exact_mod_cast (show b * (r - hit A W i) ≤ (b-hit A W i*a)*r by
        rw [Nat.mul_sub,Nat.sub_mul,mul_assoc (hit A W i),mul_comm a r,mul_comm b (hit A W i)]
        have := Nat.mul_le_mul_left (hit A W i) low
        omega)
  obtain ⟨V',wv,vc,all⟩ := ejr_high_reserve_completion A hn S W q (a := b+1) ready cost price
  refine ⟨U,V',ok.1.trans (vw.trans wv), (Nat.le_add_right _ _).trans ok.2.1,
    (Nat.le_add_right _ _).trans vc,?_,?_⟩
  · intro r hr G gs co
    have dem := earlyRequest A d p enough hr gs co
    obtain ⟨i,ig,sat,_⟩ := ok.2.2.2 _ _ gs dem
    refine ⟨i,ig,le_trans ?_ sat⟩
    unfold early
    split_ifs <;> omega
  · intro r hr G gs co
    have z := Nat.mul_le_mul_right (b+1) hr
    rw [one_mul] at z
    exact all r (by omega) G gs co
