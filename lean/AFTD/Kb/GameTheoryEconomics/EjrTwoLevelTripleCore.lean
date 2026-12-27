import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_two_level_triple_core

Topic: social_choice   Node: 9a59919ba1bc

Provenance: helper lemma. OP-22, IN-3040. Compare the open ranking question arXiv:2007.01795 Q2, adjacent-size result arXiv:2302.01989 Proposition 8 and arXiv:2612.35194 pp. 2–3. Extends the early level-one guarantee of ejr_two_sizes_crossing_bound at the doubling ratio. See experiments 83740 and 84038 for obstructions to simple greedy choices and 84082 for small-instance tests.

In a nonempty approval electorate let a be positive and let the integer b lie between twice and three times a, endpoints included. Let S be any voter subset in which every positive b-cohesive claim has level at most three. There are nested sets U and V of sizes at most |S|a/n and |S|b/n, respectively. Inside S, U satisfies all a-cohesive claims of levels one and two, and V satisfies all positive b-cohesive claims. Satisfaction of a claim means that some group member approves at least as many selected candidates as the level.
-/

namespace EJRSteps
open Finset
variable {n m a b : ℕ}
private def hit (A : Fin n → Finset (Fin m)) (W : Finset (Fin m)) (i : Fin n) := (A i ∩ W).card
private def miss (A : Fin n → Finset (Fin m)) (W : Finset (Fin m)) (r : ℕ) (G : Finset (Fin n)) :=
  ∀ i ∈ G, hit A W i < r
private def ok (A : Fin n → Finset (Fin m)) (k r : ℕ) (S : Finset (Fin n)) (W : Finset (Fin m)) :=
  ∀ G ⊆ S, is_ejr_cohesive_group A k r G → ¬miss A W r G

private def backed (A : Fin n → Finset (Fin m)) (V : Finset (Fin m))
    (a : ℕ) (Z G : Finset (Fin n)) (T : Finset (ℕ × Fin m)) :=
  ∃ e ∈ T, e.1 ≤ (G ∩ Z).card * a ∧ ¬miss A (insert e.2 V) 3 G
private def fund (n : ℕ) (T : Finset (ℕ × Fin m)) := ∑ e ∈ T, (n - e.1)
private def pool (a b : ℕ) (X Z : Finset (Fin n)) (T : Finset (ℕ × Fin m)) :=
  X.card * b + Z.card * (b-a) + fund n T
private def debt (A : Fin n → Finset (Fin m)) (a b : ℕ) (S X Z : Finset (Fin n))
    (V : Finset (Fin m)) (T : Finset (ℕ × Fin m)) :=
  (∀ i ∈ Z, 2 ≤ hit A V i) ∧
  (∀ r, 1 ≤ r → r ≤ 2 → ∀ G ⊆ S, is_ejr_cohesive_group A b r G → miss A V r G → G ⊆ X) ∧
  (∀ G ⊆ S, is_ejr_cohesive_group A b 3 G → miss A V 3 G →
    G ⊆ X ∪ Z ∨ backed A V a Z G T)
private def due (A : Fin n → Finset (Fin m)) (a : ℕ) (S X : Finset (Fin n)) (U : Finset (Fin m)) :=
  ∀ G ⊆ S, is_ejr_cohesive_group A a 1 G → miss A U 1 G → G ⊆ X
private def out (A : Fin n → Finset (Fin m)) (a b : ℕ) (S X Z : Finset (Fin n))
    (U V : Finset (Fin m)) (T : Finset (ℕ × Fin m)) :=
  ∃ W L : Finset (Fin m), U ⊆ W ∧ W ⊆ L ∧ V ⊆ L ∧
    W.card*n ≤ U.card*n + X.card*a ∧ L.card*n ≤ V.card*n + pool a b X Z T ∧
    ok A a 1 S W ∧ ∀ r, 1 ≤ r → r ≤ 3 → ok A b r S L
private lemma more (A : Fin n → Finset (Fin m)) {U V : Finset (Fin m)} (h : U ⊆ V) (i : Fin n) :
    hit A U i ≤ hit A V i := card_le_card (inter_subset_inter_left h)
private lemma before (A : Fin n → Finset (Fin m)) {U V : Finset (Fin m)} {G : Finset (Fin n)} {r : ℕ}
    (h : U ⊆ V) (mV : miss A V r G) : miss A U r G :=
  fun i hi => (more A h i).trans_lt (mV i hi)
private lemma pushOne (A : Fin n → Finset (Fin m)) (V : Finset (Fin m))
    {G : Finset (Fin n)} {r k : ℕ} (h : is_ejr_cohesive_group A k r G) (hr : 0 < r) :
    ∃ c : Fin m, (∀ i ∈ G, c ∈ A i) ∧
      ∀ i ∈ G, min r (hit A V i + 1) ≤ hit A (insert c V) i := by
  classical
  let C := univ.filter fun c => ∀ i ∈ G, c ∈ A i
  have big : r ≤ C.card := h.2
  by_cases hC : C ⊆ V
  · obtain ⟨c,hc⟩ := card_pos.mp (hr.trans_le big)
    refine ⟨c,(mem_filter.mp hc).2,fun i hi => (min_le_left _ _).trans (big.trans (card_le_card ?_))⟩
    exact fun d hd => mem_inter.mpr ⟨(mem_filter.mp hd).2 i hi,mem_insert_of_mem (hC hd)⟩
  obtain ⟨c,hc,hv⟩ := not_subset.mp hC
  refine ⟨c,(mem_filter.mp hc).2,fun i hi => (min_le_right _ _).trans ?_⟩
  unfold hit
  rw [inter_insert_of_mem ((mem_filter.mp hc).2 i hi),card_insert_of_notMem (fun he => hv (mem_inter.mp he).2)]
private lemma scale (L d : ℕ) (h : d ≤ L) (T U : Finset (ℕ × Fin m)) (sub : U ⊆ T)
    (low : ∀ e ∈ U, min L e.1 ≤ d) :
    fund d U + U.card * (L-d) ≤ fund L T := by
  have eq : fund d U + U.card * (L-d) = fund L U := by
    have val : (∑ _e ∈ U, (L-d)) = U.card * (L-d) := by simp
    unfold fund
    rw [← val, ← sum_add_distrib]
    exact sum_congr rfl (fun e he => by have := low e he; omega)
  rw [eq]
  exact sum_le_sum_of_subset sub

set_option maxHeartbeats 1200000 in
private lemma exchange (A : Fin n → Finset (Fin m))
    (S Z : Finset (Fin n)) (V : Finset (Fin m)) (T : Finset (ℕ × Fin m)) (L : ℕ)
    (z2 : ∀ i ∈ Z, 2 ≤ hit A V i)
    (cov : ∀ G ⊆ S, is_ejr_cohesive_group A b 3 G → miss A V 3 G → backed A V a Z G T) :
    ∃ W : Finset (Fin m), V ⊆ W ∧ W.card*L ≤ V.card*L + Z.card*a + fund L T ∧ ok A b 3 S W := by
  classical
  induction Z using Finset.strongInduction generalizing V T L with
  | H Z ih =>
    let choose (d : ℕ) := T.filter fun e => min L e.1 ≤ d
    let works (d : ℕ) := ∀ G ⊆ S, is_ejr_cohesive_group A b 3 G → miss A V 3 G →
      backed A V a Z G (choose d)
    have yesL : works L := by
      intro G gs co bad
      obtain ⟨e,et,rest⟩ := cov G gs co bad
      exact ⟨e,mem_filter.mpr ⟨et,min_le_left _ _⟩,rest⟩
    have existsD : ∃ d, works d := ⟨L,yesL⟩
    let d := Nat.find existsD
    have hd : d ≤ L := Nat.find_min' existsD yesL
    have good : works d := Nat.find_spec existsD
    let U := choose d
    have small (e) (h : e ∈ U) : min L e.1 ≤ d := (mem_filter.mp h).2
    have credit := scale L d hd T U (filter_subset _ _) small
    by_cases pay : U.card*L ≤ Z.card*a + fund L T
    · refine ⟨V ∪ U.image Prod.snd, subset_union_left, ?_, ?_⟩
      · have cnt : (V ∪ U.image Prod.snd).card ≤ V.card + U.card :=
          (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
        have est := Nat.mul_le_mul_right L cnt
        rw [Nat.add_mul] at est
        omega
      intro G gs co bad
      obtain ⟨e,et,_,done⟩ := good G gs co (before A subset_union_left bad)
      apply done
      apply before A _ bad
      exact insert_subset (mem_union.mpr (.inr (mem_image_of_mem _ et))) subset_union_left
    have pd : 0 < d := by
      by_contra! hh
      have z : d = 0 := by omega
      rw [z,Nat.sub_zero] at credit
      omega
    have no : ¬works (d-1) := Nat.find_min existsD (show d-1 < d by omega)
    unfold works at no
    push Not at no
    obtain ⟨G,gs,co,bad,none⟩ := no
    have size : d ≤ (G ∩ Z).card * a := by
      obtain ⟨e,et,eq,ok⟩ := good G gs co bad
      by_contra! lt
      exact none ⟨e,mem_filter.mpr ⟨(mem_filter.mp et).1,by omega⟩,eq,ok⟩
    obtain ⟨c,_,up⟩ := pushOne A V co (by decide)
    let Y := Z \ G
    have count : Y.card + (G ∩ Z).card = Z.card := by
      rw [inter_comm]
      exact card_sdiff_add_card_inter _ _
    have lt : Y ⊂ Z := by
      have pos : 0 < (G ∩ Z).card := Nat.pos_of_mul_pos_right (pd.trans_le size)
      exact ⟨sdiff_subset,fun h => (show Y.card < Z.card by omega).not_ge (card_le_card h)⟩
    have yz (i) (hi : i ∈ Y) : 2 ≤ hit A (insert c V) i :=
      (z2 i (mem_sdiff.mp hi).1).trans (more A (subset_insert _ _) i)
    have still (F) (fs : F ⊆ S) (fc : is_ejr_cohesive_group A b 3 F)
        (bf : miss A (insert c V) 3 F) : backed A (insert c V) a Y F U := by
      obtain ⟨e,et,fee,done⟩ := good F fs fc (before A (subset_insert _ _) bf)
      have sub : F ∩ Z ⊆ F ∩ Y := by
        intro i hi
        obtain ⟨fi,zi⟩ := mem_inter.mp hi
        refine mem_inter.mpr ⟨fi,mem_sdiff.mpr ⟨zi,fun gi => ?_⟩⟩
        have high := up i gi
        have z := z2 i zi
        have low := bf i fi
        omega
      exact ⟨e,et,fee.trans (Nat.mul_le_mul_right _ (card_le_card sub)),
        fun missF => done (before A (insert_subset_insert _ (subset_insert _ _)) missF)⟩
    obtain ⟨W,sub,cost,okW⟩ := ih Y lt (insert c V) U d yz still
    refine ⟨W,Subset.trans (subset_insert _ _) sub,?_,okW⟩
    have hY := congrArg (fun k => k*a) count
    change (Y.card + (G ∩ Z).card)*a = Z.card*a at hY
    rw [Nat.add_mul] at hY
    have inc := Nat.mul_le_mul_right d (card_insert_le c V)
    rw [Nat.add_mul,one_mul] at inc
    have wc : W.card*d ≤ V.card*d + Z.card*a + fund d U := by omega
    have prod (k : ℕ) : k*L = k*d + k*(L-d) := by rw [← Nat.left_distrib,Nat.add_sub_of_le hd]
    have lim : W.card ≤ V.card + U.card := by
      by_contra! gt
      have w := Nat.mul_lt_mul_of_pos_right gt pd
      rw [Nat.add_mul] at w
      rw [prod U.card] at pay
      omega
    have w := Nat.mul_le_mul_right (L-d) lim
    rw [Nat.add_mul] at w
    rw [prod W.card, prod V.card]
    omega

private lemma redeem (A : Fin n → Finset (Fin m)) (_hn : 0 < n)
    (S Z : Finset (Fin n)) (V : Finset (Fin m)) (T : Finset (ℕ × Fin m))
    (z2 : ∀ i ∈ Z, 2 ≤ hit A V i)
    (cov : ∀ G ⊆ S, is_ejr_cohesive_group A b 3 G → miss A V 3 G → backed A V a Z G T) :
    ∃ L : Finset (Fin m), V ⊆ L ∧ L.card*n ≤ V.card*n + Z.card*a + fund n T ∧ ok A b 3 S L := by
  exact exchange A S Z V T n z2 cov
-- All costs are doubled. The extra credit d is available only at zero hits.
private def termUnit (r p d v : ℕ) : ℕ :=
  (r - v) * p + if v = 0 then d else 0

private def termBank (A : Fin n → Finset (Fin m)) (V : Finset (Fin m))
    (X : Finset (Fin n)) (r p d : ℕ) :=
  ∑ i ∈ X, termUnit r p d (hit A V i)

private lemma termEmpty (A : Fin n → Finset (Fin m)) (V : Finset (Fin m)) (r p d : ℕ) :
    termBank A V ∅ r p d = 0 := by simp [termBank]

private lemma termAnti (r p d : ℕ) {v w : ℕ} (h : v ≤ w) :
    termUnit r p d w ≤ termUnit r p d v := by
  have hmul := Nat.mul_le_mul_right p (show r-w ≤ r-v by omega)
  unfold termUnit
  split_ifs <;> omega

private lemma termGain (r p d : ℕ) {v w : ℕ} (l : v < r) (h : v < w) :
    termUnit r p d w + p ≤ termUnit r p d v := by
  have hmul := Nat.mul_le_mul_right p (show r-w+1 ≤ r-v by omega)
  rw [Nat.add_mul, one_mul] at hmul
  unfold termUnit
  split_ifs <;> omega

private lemma termDrop (A : Fin n → Finset (Fin m)) (X G : Finset (Fin n))
    {U V : Finset (Fin m)} (r p d : ℕ) (sub : U ⊆ V)
    (bad : miss A U r G) (step : ∀ i ∈ G, hit A U i < hit A V i) :
    termBank A V X r p d + (G ∩ X).card * p ≤ termBank A U X r p d := by
  classical
  have hsum : (∑ i ∈ X, if i ∈ G then p else 0) = (G ∩ X).card * p := by
    rw [← sum_filter, filter_mem_eq_inter, inter_comm X G, sum_const, smul_eq_mul]
  unfold termBank
  rw [← hsum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ G
  · rw [if_pos hi]
    exact termGain r p d (bad i hi) (step i hi)
  · rw [if_neg hi, add_zero]
    exact termAnti r p d (more A sub i)

set_option maxHeartbeats 800000 in
private lemma termFill (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    (X Z : Finset (Fin n)) (V : Finset (Fin m)) (k r p d q : ℕ) (hr : 0 < r)
    (C : Finset (Fin n) → Prop)
    (coh : ∀ G, C G → is_ejr_cohesive_group A k r G)
    (pay : ∀ G, C G → 2*n ≤ (G ∩ X).card*p + (G ∩ Z).card*q) :
    ∃ L : Finset (Fin m), V ⊆ L ∧
      2*(L.card*n) + (termBank A L X r p d + termBank A L Z r q 0) ≤
      2*(V.card*n) + (termBank A V X r p d + termBank A V Z r q 0) ∧
      ∀ G, C G → ¬miss A L r G := by
  classical
  let cash := fun B => termBank A B X r p d + termBank A B Z r q 0
  suffices grow : ∀ e : ℕ, ∀ B : Finset (Fin m), cash B ≤ e →
      ∃ L : Finset (Fin m), B ⊆ L ∧ 2*(L.card*n) + cash L ≤ 2*(B.card*n) + cash B ∧
        ∀ G, C G → ¬miss A L r G by
    exact grow _ V le_rfl
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro B he
    by_cases done : ∀ G, C G → ¬miss A B r G
    · exact ⟨B, Subset.rfl, le_rfl, done⟩
    push Not at done
    obtain ⟨G, hG, bad⟩ := done
    obtain ⟨c, _, hc⟩ := pushOne A B (coh G hG) hr
    have inc : ∀ i ∈ G, hit A B i < hit A (insert c B) i := by
      intro i hi
      have h := hc i hi
      rw [min_eq_right (bad i hi)] at h
      exact h
    have dec : cash (insert c B) + 2*n ≤ cash B := by
      have hx := termDrop A X G r p d (subset_insert c B) bad inc
      have hz := termDrop A Z G r q 0 (subset_insert c B) bad inc
      have cost := pay G hG
      unfold cash
      omega
    obtain ⟨L, sub, cost, okL⟩ := ih (cash (insert c B)) (by omega) (insert c B) le_rfl
    have sz := Nat.mul_le_mul_right n (card_insert_le c B)
    rw [Nat.add_mul, one_mul] at sz
    exact ⟨L, (subset_insert c B).trans sub, by omega, okL⟩

private lemma termPrice {x z : ℕ} (ha : 0 < a) (lo : 2*a ≤ b) (up : b ≤ 3*a)
    (hx : x*a < n) (h : 3*n ≤ (x+z)*b) :
    2*n ≤ x*(b-a) + z*(2*(b-a)) := by
  let c := b-a
  have he : a+c = b := by unfold c; omega
  have h1 : a ≤ c := by omega
  have h2 : c ≤ 2*a := by omega
  have quad : 2*a*a+c*c ≤ 3*a*c := by nlinarith only [h1, h2]
  rw [← he] at h
  change 2*n ≤ x*c + z*(2*c)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < a*(a+c) by positivity)
  nlinarith only [Nat.mul_le_mul_right (2*a*c) h,
    Nat.mul_le_mul_right ((a+c)*c) hx.le, Nat.mul_le_mul_right n quad]

private lemma termJR (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    (S X : Finset (Fin n)) (U : Finset (Fin m)) (jr : due A a S X U) :
    ∃ W : Finset (Fin m), U ⊆ W ∧ ok A a 1 S W ∧
      2*(W.card*n) + termBank A W X 1 (2*a) 0 ≤ 2*(U.card*n) + 2*(X.card*a) := by
  classical
  let C := fun G => G ⊆ S ∧ is_ejr_cohesive_group A a 1 G ∧ G ⊆ X
  have pay : ∀ G, C G → 2*n ≤ (G ∩ X).card*(2*a) + (G ∩ ∅).card*0 := by
    intro G hG
    have size := hG.2.1.1
    rw [inter_eq_left.mpr hG.2.2, mul_left_comm G.card 2 a]
    omega
  obtain ⟨W, sub, cost, good⟩ :=
    termFill A hn X ∅ U a 1 (2*a) 0 0 (by decide) C (fun _ h => h.2.1) pay
  rw [termEmpty, termEmpty] at cost
  have init : termBank A U X 1 (2*a) 0 ≤ 2*(X.card*a) := by
    calc
      _ ≤ ∑ _i ∈ X, 2*a := by
        apply sum_le_sum
        intro i _
        exact (termAnti 1 (2*a) 0 (Nat.zero_le (hit A U i))).trans (by simp [termUnit])
      _ = _ := by rw [sum_const, smul_eq_mul, mul_left_comm]
  refine ⟨W, sub, ?_, by omega⟩
  intro G gs gh bad
  exact good G ⟨gs, gh, jr G gs gh (before A sub bad)⟩ bad

private lemma termCarry (A : Fin n → Finset (Fin m)) (lo : 2*a ≤ b) (up : b ≤ 3*a)
    (X : Finset (Fin n)) {W P : Finset (Fin m)} (wp : W ⊆ P) :
    termBank A P X 3 (b-a) (3*a-b) ≤ termBank A W X 1 (2*a) 0 + 2*(X.card*(b-a)) := by
  have eq : 2*(X.card*(b-a)) = ∑ _i ∈ X, 2*(b-a) := by
    rw [sum_const, smul_eq_mul, mul_left_comm 2 X.card]
  unfold termBank
  rw [eq, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply (termAnti 3 (b-a) (3*a-b) (more A wp i)).trans
  by_cases h : hit A W i = 0
  · rw [h]
    norm_num [termUnit]; omega
  · apply (termAnti 3 (b-a) (3*a-b) (show 1 ≤ hit A W i by omega)).trans
    norm_num [termUnit]

private lemma termStart (A : Fin n → Finset (Fin m)) (lo : 2*a ≤ b) (up : b ≤ 3*a)
    (X Z : Finset (Fin n)) {U V W : Finset (Fin m)} (uv : U ⊆ V) (uw : U ⊆ W)
    (z2 : ∀ i ∈ Z, 2 ≤ hit A V i)
    (early : 2*(W.card*n) + termBank A W X 1 (2*a) 0 ≤ 2*(U.card*n) + 2*(X.card*a)) :
    2*((V ∪ W).card*n) +
      (termBank A (V ∪ W) X 3 (b-a) (3*a-b) + termBank A (V ∪ W) Z 3 (2*(b-a)) 0) ≤
      2*(V.card*n) + 2*(X.card*b) + 2*(Z.card*(b-a)) := by
  have xc := termCarry A lo up X (show W ⊆ V ∪ W from subset_union_right)
  have zc : termBank A (V ∪ W) Z 3 (2*(b-a)) 0 ≤ 2*(Z.card*(b-a)) := by
    calc
      _ ≤ ∑ _i ∈ Z, 2*(b-a) := by
        apply sum_le_sum
        intro i hi
        have h := (z2 i hi).trans (more A (show V ⊆ V ∪ W from subset_union_left) i)
        exact (termAnti 3 (2*(b-a)) 0 h).trans (by norm_num [termUnit])
      _ = _ := by rw [sum_const, smul_eq_mul, mul_left_comm Z.card 2]
  have size : (V ∪ W).card + U.card ≤ V.card + W.card := by
    have sub := card_le_card (subset_inter uv uw)
    have h := card_union_add_card_inter V W
    omega
  have card := Nat.mul_le_mul_right n size
  rw [Nat.add_mul, Nat.add_mul] at card
  have eq : X.card*a + X.card*(b-a) = X.card*b := by
    rw [← Nat.mul_add, show a+(b-a)=b by omega]
  omega

private lemma termLowStep (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    (S X : Finset (Fin n)) (V : Finset (Fin m)) (r p : ℕ)
    (hr : 0 < r) (hp : r*p = 2*b)
    (allX : ∀ G ⊆ S, is_ejr_cohesive_group A b r G → miss A V r G → G ⊆ X) :
    ∃ L : Finset (Fin m), V ⊆ L ∧ ok A b r S L ∧
      2*(L.card*n) + termBank A L X r p 0 ≤ 2*(V.card*n) + termBank A V X r p 0 := by
  let C := fun G => G ⊆ S ∧ is_ejr_cohesive_group A b r G ∧ G ⊆ X
  have pay : ∀ G, C G → 2*n ≤ (G ∩ X).card*p + (G ∩ ∅).card*0 := by
    intro G hG
    rw [inter_eq_left.mpr hG.2.2, mul_zero, add_zero]
    apply Nat.le_of_mul_le_mul_right _ hr
    calc
      2*n*r = 2*(r*n) := by ring
      _ ≤ 2*(G.card*b) := Nat.mul_le_mul_left 2 hG.2.1.1
      _ = G.card*(r*p) := by rw [hp]; ring
      _ = G.card*p*r := by ring
  obtain ⟨L, sub, cost, good⟩ :=
    termFill A hn X ∅ V b r p 0 0 hr C (fun _ h => h.2.1) pay
  rw [termEmpty, termEmpty, add_zero, add_zero] at cost
  refine ⟨L, sub, ?_, cost⟩
  intro G gs gh bad
  exact good G ⟨gs, gh, allX G gs gh (before A sub bad)⟩ bad

private lemma termLow (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    (lo : 2*a ≤ b) (up : b ≤ 3*a) (S X : Finset (Fin n))
    {V P : Finset (Fin m)} (vp : V ⊆ P)
    (allX : ∀ r, 1 ≤ r → r ≤ 2 → ∀ G ⊆ S, is_ejr_cohesive_group A b r G →
        miss A V r G → G ⊆ X) :
    ∃ L : Finset (Fin m), P ⊆ L ∧ ok A b 1 S L ∧ ok A b 2 S L ∧
      2*(L.card*n) ≤ 2*(P.card*n) + termBank A V X 3 (b-a) (3*a-b) := by
  obtain ⟨Q, pq, qok, qc⟩ := termLowStep A hn S X P 2 b (by decide) rfl
    (fun G gs gh bad => allX 2 (by decide) (by decide) G gs gh (before A vp bad))
  obtain ⟨L, ql, lok, lc⟩ := termLowStep A hn S X Q 1 (2*b) (by decide) (one_mul _)
    (fun G gs gh bad => allX 1 (by decide) (by decide) G gs gh (before A (vp.trans pq) bad))
  have bank2 : termBank A P X 2 b 0 ≤ termBank A V X 3 (b-a) (3*a-b) := by
    unfold termBank
    apply sum_le_sum
    intro i _
    apply (termAnti 2 b 0 (more A vp i)).trans
    by_cases h : hit A V i = 0
    · rw [h]
      norm_num [termUnit]; omega
    by_cases h' : hit A V i = 1
    · rw [h']
      norm_num [termUnit]; omega
    simp [termUnit, show 2-hit A V i=0 by omega]
  have bank1 : termBank A Q X 1 (2*b) 0 ≤ termBank A Q X 2 b 0 := by
    unfold termBank
    apply sum_le_sum
    intro i _
    by_cases h : hit A Q i = 0
    · rw [h]
      norm_num [termUnit]
    simp [termUnit, show 1-hit A Q i=0 by omega]
  refine ⟨L, pq.trans ql, lok, ?_, by omega⟩
  intro G gs gh bad
  exact qok G gs gh (before A ql bad)

private lemma termRest (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    (lo : 2*a ≤ b) (up : b ≤ 3*a)
    (S X Z : Finset (Fin n)) (T : Finset (ℕ × Fin m)) {V P : Finset (Fin m)}
    (vp : V ⊆ P) (dd : debt A a b S X Z V T)
    (done : ∀ G ⊆ S, is_ejr_cohesive_group A b 3 G → G ⊆ X ∪ Z → ¬miss A P 3 G) :
    ∃ L : Finset (Fin m), P ⊆ L ∧
      2*(L.card*n) ≤ 2*(P.card*n) + (termBank A P X 3 (b-a) (3*a-b) +
        termBank A P Z 3 (2*(b-a)) 0) + 2*fund n T ∧
      ∀ r, 1 ≤ r → r ≤ 3 → ok A b r S L := by
  classical
  let D := Z.filter fun i => hit A P i < 3
  have d2 : ∀ i ∈ D, 2 ≤ hit A P i := by
    intro i hi
    exact (dd.1 i (mem_filter.mp hi).1).trans (more A vp i)
  have cov : ∀ G ⊆ S, is_ejr_cohesive_group A b 3 G → miss A P 3 G →
      backed A P a D G T := by
    intro G gs gh bad
    rcases dd.2.2 G gs gh (before A vp bad) with sub|back
    · exact (done G gs gh sub bad).elim
    obtain ⟨e, he, price, fixed⟩ := back
    have eq : G ∩ D = G ∩ Z := by
      ext i
      simp only [D, mem_inter, mem_filter]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, bad i h.1⟩⟩
    refine ⟨e, he, by rw [eq]; exact price, ?_⟩
    exact fun miss' => fixed (before A (insert_subset_insert e.2 vp) miss')
  have dcost : 2*(D.card*a) ≤ termBank A P Z 3 (2*(b-a)) 0 := by
    have eq : 2*(D.card*a) = ∑ i ∈ Z, if hit A P i < 3 then 2*a else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_left_comm 2 D.card]
    rw [eq]
    unfold termBank
    apply sum_le_sum
    intro i hi
    split_ifs with h
    · have h2 := (dd.1 i hi).trans (more A vp i)
      rw [show hit A P i = 2 by omega]
      norm_num [termUnit]; omega
    · exact Nat.zero_le _
  obtain ⟨Q, pq, qc, qok⟩ := redeem A hn S D P T d2 cov
  obtain ⟨L, ql, ok1, ok2, lc⟩ := termLow A hn lo up S X pq
    (fun r hr hu G gs gh bad => dd.2.1 r hr hu G gs gh (before A vp bad))
  refine ⟨L, pq.trans ql, by omega, ?_⟩
  intro r hr hu
  rcases (show r=1 ∨ r=2 ∨ r=3 by omega) with rfl|rfl|rfl
  · exact ok1
  · exact ok2
  · intro G gs gh bad
    exact qok G gs gh (before A ql bad)

set_option maxHeartbeats 800000 in
private lemma terminal (A : Fin n → Finset (Fin m)) (hn : 0 < n) (ha : 0 < a)
    (lo : 2*a ≤ b) (up : b ≤ 3*a) (S X Z : Finset (Fin n)) (U V : Finset (Fin m))
    (T : Finset (ℕ × Fin m)) (dis : Disjoint X Z) (uv : U ⊆ V)
    (jr : due A a S X U) (dd : debt A a b S X Z V T)
    (small : ∀ G ⊆ S, is_ejr_cohesive_group A b 3 G → miss A V 3 G → G ⊆ X ∪ Z →
      (G ∩ X).card * a < n) :
    out A a b S X Z U V T := by
  classical
  obtain ⟨W, uw, wok, wc⟩ := termJR A hn S X U jr
  have start := termStart A lo up X Z uv uw dd.1 wc
  let C := fun G => G ⊆ S ∧ is_ejr_cohesive_group A b 3 G ∧ miss A V 3 G ∧ G ⊆ X ∪ Z
  have pay : ∀ G, C G → 2*n ≤ (G ∩ X).card*(b-a) + (G ∩ Z).card*(2*(b-a)) := by
    intro G hG
    obtain ⟨gs, gh, bad, sub⟩ := hG
    have sep : Disjoint (G ∩ X) (G ∩ Z) :=
      dis.mono inter_subset_right inter_subset_right
    have sz : G.card = (G ∩ X).card + (G ∩ Z).card := by
      rw [← card_union_of_disjoint sep, ← inter_union_distrib_left, inter_eq_left.mpr sub]
    exact termPrice ha lo up (small G gs gh bad sub) (by rw [← sz]; exact gh.1)
  obtain ⟨P, sub, pc, covered⟩ := termFill A hn X Z (V ∪ W) b 3 (b-a) (3*a-b)
    (2*(b-a)) (by decide) C (fun _ h => h.2.1) pay
  have vp : V ⊆ P := subset_union_left.trans sub
  have wp : W ⊆ P := subset_union_right.trans sub
  obtain ⟨L, pl, lc, good⟩ := termRest A hn lo up S X Z T vp dd
    (fun G gs gh h bad => covered G ⟨gs, gh, before A vp bad, h⟩ bad)
  refine ⟨W, L, uw, wp.trans pl, vp.trans pl, by omega, ?_, wok, good⟩
  unfold pool
  omega
private lemma portions {G X Z : Finset (Fin n)} (sub : G ⊆ X ∪ Z) :
    G.card ≤ (G ∩ X).card + (G ∩ Z).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i gi
  rcases mem_union.mp (sub gi) with xi|zi
  · exact mem_union_left _ (mem_inter.mpr ⟨gi,xi⟩)
  · exact mem_union_right _ (mem_inter.mpr ⟨gi,zi⟩)

private lemma deficitBound {x z y w : ℕ} (lo : 2*a ≤ b)
    (big : 3*n ≤ (x+z)*b) (enough : 3*n ≤ (y+w)*b) (order : y ≤ x) :
    3*n - (x*b + z*(b-a)) ≤ w*a := by
  have ha : a ≤ b := by omega
  have mul (k : ℕ) : k*(b-a) + k*a = k*b := by rw [← Nat.left_distrib,Nat.sub_add_cancel ha]
  rw [Nat.add_mul] at big enough
  rcases le_total z w with le|le
  · have low := Nat.mul_le_mul_right a le
    have := mul z
    omega
  have low := Nat.mul_le_mul_right (b-a) le
  have high := Nat.mul_le_mul_right b order
  have := mul w
  omega

private lemma issue (T : Finset (ℕ × Fin m)) (e : ℕ × Fin m) :
    fund n (insert e T) ≤ fund n T + (n-e.1) := by
  by_cases he : e ∈ T
  · rw [insert_eq_of_mem he]
    omega
  unfold fund
  rw [sum_insert he]
  omega

private lemma mark (A : Fin n → Finset (Fin m)) {U V : Finset (Fin m)}
    (uv : U ⊆ V) {G : Finset (Fin n)} (co : is_ejr_cohesive_group A b 3 G) :
    ∃ (W D : Finset (Fin m)) (e : Fin m), U ⊆ W ∧ W ⊆ D ∧ V ⊆ D ∧
      W.card ≤ U.card+1 ∧ D.card ≤ V.card+2 ∧
      ∀ i ∈ G, 1 ≤ hit A W i ∧ 2 ≤ hit A D i ∧
        (2 ≤ hit A V i → 3 ≤ hit A D i) ∧ 3 ≤ hit A (insert e D) i := by
  obtain ⟨c,yes,up⟩ := pushOne A V co (by decide)
  obtain ⟨d,_,up'⟩ := pushOne A (insert c V) co (by decide)
  obtain ⟨e,_,up''⟩ := pushOne A (insert d (insert c V)) co (by decide)
  refine ⟨insert c U,insert d (insert c V),e,subset_insert _ _,
    Subset.trans (insert_subset_insert _ uv) (subset_insert _ _),
    Subset.trans (subset_insert _ _) (subset_insert _ _),card_insert_le _ _,
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1),?_⟩
  intro i gi
  have pos : 0 < hit A (insert c U) i :=
    card_pos.mpr ⟨c,mem_inter.mpr ⟨yes i gi,mem_insert_self _ _⟩⟩
  have h1 := up i gi
  have h2 := up' i gi
  have h3 := up'' i gi
  omega

private lemma leftover (G X : Finset (Fin n)) (a : ℕ) :
    (X \ G).card*a + (G ∩ X).card*a = X.card*a := by
  rw [← Nat.add_mul, inter_comm,card_sdiff_add_card_inter]

set_option maxHeartbeats 2200000 in
private lemma settle (A : Fin n → Finset (Fin m)) (hn : 0 < n) (ha : 0 < a)
    (lo : 2*a ≤ b) (up : b ≤ 3*a) (S X Z : Finset (Fin n)) (U V : Finset (Fin m))
    (T : Finset (ℕ × Fin m)) (dis : Disjoint X Z) (uv : U ⊆ V)
    (jr : due A a S X U) (dd : debt A a b S X Z V T) :
    out A a b S X Z U V T := by
  classical
  induction X using Finset.strongInduction generalizing Z U V T with
  | H X ih =>
    let R := S.powerset.filter fun G => is_ejr_cohesive_group A b 3 G ∧
      miss A V 3 G ∧ G ⊆ X ∪ Z
    have test (G : Finset (Fin n)) (gs : G ⊆ S) (co : is_ejr_cohesive_group A b 3 G)
        (bad : miss A V 3 G) (xz : G ⊆ X ∪ Z) : G ∈ R :=
      mem_filter.mpr ⟨mem_powerset.mpr gs,co,bad,xz⟩
    by_cases done : ∀ G ∈ R, (G ∩ X).card * a < n
    · exact terminal A hn ha lo up S X Z U V T dis uv jr dd
        (fun G gs co bad xz => done G (test G gs co bad xz))
    push Not at done
    obtain ⟨H,hR,rich⟩ := done
    obtain ⟨G,gR,most⟩ := R.exists_max_image (fun F => (F ∩ X).card) ⟨H,hR⟩
    obtain ⟨_,co,_,xz⟩ := mem_filter.mp gR
    have many : n ≤ (G ∩ X).card*a := rich.trans (Nat.mul_le_mul_right a (most H hR))
    have big : 3*n ≤ ((G ∩ X).card + (G ∩ Z).card)*b :=
      co.1.trans (Nat.mul_le_mul_right _ (portions xz))
    let Y := X \ G
    let J := Z \ G
    have lt : Y ⊂ X := by
      have pos : 0 < (G ∩ X).card := Nat.pos_of_mul_pos_right (hn.trans_le many)
      have c : Y.card + (G ∩ X).card = X.card := by
        rw [inter_comm]
        exact card_sdiff_add_card_inter _ _
      exact ⟨sdiff_subset,fun h => (show Y.card < X.card by omega).not_ge (card_le_card h)⟩
    obtain ⟨W,D,e,uw,wd,vd,early,late,gain⟩ := mark A uv co
    let gap := 3*n - ((G ∩ X).card*b + (G ∩ Z).card*(b-a))
    let P := insert (gap,e) T
    have j' : due A a S Y W := by
      intro F fs fc bad i fi
      refine mem_sdiff.mpr ⟨jr F fs fc (before A uw bad) fi,?_⟩
      exact fun gi => (bad i fi).not_ge (gain i gi).1
    have d' : debt A a b S Y J D P := by
      refine ⟨fun i ij => (dd.1 i (mem_sdiff.mp ij).1).trans (more A vd i),?_,?_⟩
      · intro r hr h2 F fs fc bad i fi
        refine mem_sdiff.mpr ⟨dd.2.1 r hr h2 F fs fc (before A vd bad) fi,?_⟩
        exact fun gi => (bad i fi).not_ge (h2.trans (gain i gi).2.1)
      intro F fs fc bad
      have old := before A vd bad
      have sub : F ∩ Z ⊆ F ∩ J := by
        intro i hi
        obtain ⟨fi,zi⟩ := mem_inter.mp hi
        exact mem_inter.mpr ⟨fi,mem_sdiff.mpr ⟨zi,fun gi =>
          (bad i fi).not_ge ((gain i gi).2.2.1 (dd.1 i zi))⟩⟩
      rcases dd.2.2 F fs fc old with free|bk
      · by_cases meet : (F ∩ G).Nonempty
        · right
          have fR := test F fs fc old free
          have d0 := deficitBound lo big
            (fc.1.trans (Nat.mul_le_mul_right b (portions free))) (most F fR)
          refine ⟨(gap,e),mem_insert_self _ _,d0.trans (Nat.mul_le_mul_right _ (card_le_card sub)),?_⟩
          obtain ⟨i,hi⟩ := meet
          obtain ⟨fi,gi⟩ := mem_inter.mp hi
          exact fun missF => (missF i fi).not_ge (gain i gi).2.2.2
        left
        intro i fi
        have ng : i ∉ G := fun gi => meet ⟨i,mem_inter.mpr ⟨fi,gi⟩⟩
        rcases mem_union.mp (free fi) with xi|zi
        · exact mem_union_left _ (mem_sdiff.mpr ⟨xi,ng⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨zi,ng⟩)
      obtain ⟨p,pt,cost,safe⟩ := bk
      exact Or.inr ⟨p,mem_insert_of_mem pt,cost.trans (Nat.mul_le_mul_right _ (card_le_card sub)),
        fun h => safe (before A (insert_subset_insert _ vd) h)⟩
    have dj : Disjoint Y J := dis.mono sdiff_subset sdiff_subset
    obtain ⟨W',L,ww,wl,dl,ew,ll,jok,lok⟩ := ih Y lt J W D P dj wd j' d'
    refine ⟨W',L,uw.trans ww,wl,vd.trans dl,?_,?_,jok,lok⟩
    · have c := Nat.mul_le_mul_right n early
      rw [Nat.add_mul, one_mul] at c
      have left : Y.card*a + (G ∩ X).card*a = X.card*a := leftover G X a
      omega
    have c := Nat.mul_le_mul_right n late
    rw [Nat.add_mul] at c
    have left : Y.card*b + (G ∩ X).card*b = X.card*b := leftover G X b
    have rest : J.card*(b-a) + (G ∩ Z).card*(b-a) = Z.card*(b-a) := leftover G Z (b-a)
    have val : fund n P ≤ fund n T + (n-gap) := issue T (gap,e)
    have fee := Nat.mul_le_mul_left (G ∩ X).card lo
    rw [← Nat.mul_assoc, Nat.mul_comm (G ∩ X).card 2, Nat.mul_assoc] at fee
    unfold pool at *
    unfold gap at val
    omega
private lemma triplePairs (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    (a : ℕ) (S : Finset (Fin n)) :
    ∃ (U : Finset (Fin m)) (Z : Finset (Fin n)), Z ⊆ S ∧ U.card*n ≤ Z.card*a ∧
      (∀ i ∈ Z, 2 ≤ hit A U i) ∧ ok A a 2 S U := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases h : ∃ G ⊆ S, is_ejr_cohesive_group A a 2 G
    · obtain ⟨G,gs,cg⟩ := h
      have ne : G.Nonempty := by
        rw [nonempty_iff_ne_empty]
        rintro rfl
        have bad := cg.1
        rw [card_empty,zero_mul] at bad
        omega
      obtain ⟨U,Z,zs,paid,z2,pairs⟩ := ih (S \ G) (sdiff_ssubset gs ne)
      obtain ⟨C,common,sz⟩ := exists_subset_card_eq cg.2
      have dis : Disjoint Z G := by
        apply disjoint_left.mpr
        intro i hi
        exact (mem_sdiff.mp (zs hi)).2
      have gain (i : Fin n) (hi : i ∈ G) : 2 ≤ hit A (U ∪ C) i := by
        unfold hit
        rw [← sz]
        apply card_le_card
        intro c hc
        exact mem_inter.mpr ⟨(mem_filter.mp (common hc)).2 i hi,mem_union_right _ hc⟩
      have sub : U ⊆ U ∪ C := subset_union_left
      refine ⟨U ∪ C,Z ∪ G,?_,?_,?_,?_⟩
      · intro i hi
        rcases mem_union.mp hi with hz | hg
        · exact (mem_sdiff.mp (zs hz)).1
        · exact gs hg
      · calc
          _ ≤ (U.card + C.card)*n := Nat.mul_le_mul_right n (card_union_le U C)
          _ = U.card*n + 2*n := by rw [add_mul,sz]
          _ ≤ Z.card*a + G.card*a := Nat.add_le_add paid cg.1
          _ = (Z ∪ G).card*a := by rw [card_union_of_disjoint dis,add_mul]
      · intro i hi
        rcases mem_union.mp hi with hz | hg
        · exact (z2 i hz).trans (more A sub i)
        · exact gain i hg
      · intro B bs cb missed
        have rem : B ⊆ S \ G := by
          intro i hi
          exact mem_sdiff.mpr ⟨bs hi,fun hg => (missed i hi).not_ge (gain i hg)⟩
        exact pairs B rem cb (before A sub missed)
    · refine ⟨∅,∅,empty_subset _,by simp,by simp,?_⟩
      intro G gs cg
      exact (h ⟨G,gs,cg⟩).elim

private lemma tripleWitness (A : Fin n → Finset (Fin m)) {W : Finset (Fin m)}
    {G : Finset (Fin n)} {r : ℕ} (h : ¬miss A W r G) :
    ∃ i ∈ G, r ≤ (A i ∩ W).card := by
  by_contra fail
  exact h (fun i hi => lt_of_not_ge (fun le => fail ⟨i,hi,le⟩))

private lemma triples (A : Fin n → Finset (Fin m)) (hn : 0 < n) (ha : 0 < a)
    (lo : 2*a ≤ b) (up : b ≤ 3*a) (S : Finset (Fin n))
    (maxr : ∀ r, 1 ≤ r → ∀ G ⊆ S, is_ejr_cohesive_group A b r G → r ≤ 3) :
    ∃ U V : Finset (Fin m), U ⊆ V ∧ U.card*n ≤ S.card*a ∧ V.card*n ≤ S.card*b ∧
      (∀ r, 1 ≤ r → r ≤ 2 → ∀ G ⊆ S, is_ejr_cohesive_group A a r G →
        ∃ i ∈ G, r ≤ (A i ∩ U).card) ∧
      (∀ r, 1 ≤ r → ∀ G ⊆ S, is_ejr_cohesive_group A b r G → ∃ i ∈ G, r ≤ (A i ∩ V).card) := by
  classical
  obtain ⟨U,Z,zs,paid,z2,pairs⟩ := triplePairs A hn a S
  let X := S \ Z
  have dis : Disjoint X Z := by
    apply disjoint_left.mpr
    intro i hi
    exact (mem_sdiff.mp hi).2
  have part : X.card + Z.card = S.card := card_sdiff_add_card_eq_card zs
  have rem (r : ℕ) (hr : r ≤ 2) (G : Finset (Fin n)) (gs : G ⊆ S)
      (h : miss A U r G) : G ⊆ X := by
    intro i hi
    exact mem_sdiff.mpr ⟨gs hi,fun hz => (h i hi).not_ge (hr.trans (z2 i hz))⟩
  have jr : due A a S X U := fun G gs _ => rem 1 (by decide) G gs
  have dd : debt A a b S X Z U ∅ := by
    refine ⟨z2,fun r _ hr G gs _ => rem r hr G gs,?_⟩
    intro G gs _ _
    left
    intro i hi
    by_cases hz : i ∈ Z
    · exact mem_union_right _ hz
    · exact mem_union_left _ (mem_sdiff.mpr ⟨gs hi,hz⟩)
  obtain ⟨W,L,uw,wl,_,cW,cL,ones,late⟩ :=
    settle A hn ha lo up S X Z U U ∅ dis (Subset.refl _) jr dd
  refine ⟨W,L,wl,?_,?_,?_,?_⟩
  · calc
      _ ≤ U.card*n + X.card*a := cW
      _ ≤ Z.card*a + X.card*a := Nat.add_le_add paid le_rfl
      _ = S.card*a := by rw [add_comm,← add_mul,part]
  · have ab : a ≤ b := by omega
    have full : Z.card*(b-a) + Z.card*a = Z.card*b := by
      rw [← mul_add,Nat.sub_add_cancel ab]
    have f : fund (m := m) n ∅ = 0 := by simp [fund]
    unfold pool at cL
    rw [f,add_zero] at cL
    rw [← part,add_mul]
    omega
  · intro r hr hr2 G gs cg
    apply tripleWitness A
    rcases (show r = 1 ∨ r = 2 by omega) with h | h
    · subst r
      exact ones G gs cg
    · subst r
      exact fun missed => pairs G gs cg (before A uw missed)
  · intro r hr G gs cg
    exact tripleWitness A (late r hr (maxr r hr G gs cg) G gs cg)
end EJRSteps

theorem ejr_two_level_triple_core {n m a b : ℕ} (A : Fin n → Finset (Fin m)) (hn : 0 < n) (ha : 0 < a)
    (lo : 2*a ≤ b) (up : b ≤ 3*a) (S : Finset (Fin n))
    (maxr : ∀ r, 1 ≤ r → ∀ G ⊆ S, is_ejr_cohesive_group A b r G → r ≤ 3) :
    ∃ U V : Finset (Fin m), U ⊆ V ∧ U.card*n ≤ S.card*a ∧ V.card*n ≤ S.card*b ∧
      (∀ r, 1 ≤ r → r ≤ 2 → ∀ G ⊆ S, is_ejr_cohesive_group A a r G →
        ∃ i ∈ G, r ≤ (A i ∩ U).card) ∧
      (∀ r, 1 ≤ r → ∀ G ⊆ S, is_ejr_cohesive_group A b r G → ∃ i ∈ G, r ≤ (A i ∩ V).card) := by
  exact EJRSteps.triples A hn ha lo up S maxr
