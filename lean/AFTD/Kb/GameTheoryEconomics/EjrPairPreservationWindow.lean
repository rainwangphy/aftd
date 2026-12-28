import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.EjrDiscountedCompletion

/-!
# ejr_pair_preservation_window

Topic: social_choice   Node: 397acb89d615

Provenance: original. Related work: OP-22, IN-3090. Companion to ejr_linear_pair_omission. The proof adapts the marked groups and scaled option rounding of ejr_two_level_triple_core, and uses ejr_discounted_completion. Compare arXiv:2007.01795 Question 2, arXiv:2302.01989 Proposition 8 for adjacent committees, arXiv:2612.35194 pp. 2–3, and experiments 84720 and 84887. At s=4 this handles all levels through four. When s≥5 the intermediate levels 3 through s−2 on groups meeting Z are not asserted.

Let A be an approval election with n positive voters and m candidates. Let a,b,s be natural numbers with 0<a, s≥3 and (s−1)a≤b≤sa. Let Z be a subset of a voter set S, and let B be a candidate set with n|B|≤a|Z| such that every voter in Z approves at least two members of B. There are sets U,V with B contained in U and U contained in V, n|U|≤a|S| and n|V|≤b|S|, satisfying the following. Every group in S that is 1-cohesive at a has a voter approving a member of U. For 1≤r≤s and an r-cohesive group G in S at b, if r≤2 or r≥s−1 or G is disjoint from Z, then some member of G approves at least r members of V.
-/

namespace EJRInterval
open Finset
variable {n m a b d : ℕ}
private def hit (A : Fin n → Finset (Fin m)) (W : Finset (Fin m)) (i : Fin n) := (A i ∩ W).card
private def miss (A : Fin n → Finset (Fin m)) (W : Finset (Fin m)) (r : ℕ) (G : Finset (Fin n)) :=
  ∀ i ∈ G, hit A W i < r
private def ok (A : Fin n → Finset (Fin m)) (k r : ℕ) (S : Finset (Fin n)) (W : Finset (Fin m)) :=
  ∀ G ⊆ S, is_ejr_cohesive_group A k r G → ¬miss A W r G

private def backed (d : ℕ) (A : Fin n → Finset (Fin m)) (V : Finset (Fin m))
    (a : ℕ) (Z G : Finset (Fin n)) (T : Finset (ℕ × Fin m)) :=
  ∃ e ∈ T, e.1 ≤ (G ∩ Z).card * a ∧ ¬miss A (insert e.2 V) (d+2) G
private def fund (n : ℕ) (T : Finset (ℕ × Fin m)) := ∑ e ∈ T, (n - e.1)
private def pool (a b : ℕ) (X Z : Finset (Fin n)) (T : Finset (ℕ × Fin m)) :=
  X.card * b + Z.card * (b-a) + fund n T
private def debt (d : ℕ) (A : Fin n → Finset (Fin m)) (a b : ℕ) (S X Z : Finset (Fin n))
    (V : Finset (Fin m)) (T : Finset (ℕ × Fin m)) :=
  (∀ i ∈ Z, 2 ≤ hit A V i) ∧
  (∀ r, 1 ≤ r → r ≤ d+1 → ∀ G ⊆ S, is_ejr_cohesive_group A b r G → miss A V r G → G ⊆ X ∪ Z) ∧
  (∀ G ⊆ S, is_ejr_cohesive_group A b (d+2) G → miss A V (d+2) G →
    G ⊆ X ∪ Z ∨ backed d A V a Z G T)
private def due (A : Fin n → Finset (Fin m)) (a : ℕ) (S X : Finset (Fin n)) (U : Finset (Fin m)) :=
  ∀ G ⊆ S, is_ejr_cohesive_group A a 1 G → miss A U 1 G → G ⊆ X
private def out (d : ℕ) (A : Fin n → Finset (Fin m)) (a b : ℕ) (S X Z : Finset (Fin n))
    (U V : Finset (Fin m)) (T : Finset (ℕ × Fin m)) :=
  ∃ W L : Finset (Fin m), U ⊆ W ∧ W ⊆ L ∧ V ⊆ L ∧
    W.card*n ≤ U.card*n + X.card*a ∧ L.card*n ≤ V.card*n + pool a b X Z T ∧
    ok A a 1 S W ∧ ok A b (d+2) S L ∧ ok A b (d+1) S L ∧
    ∀ r, 1 ≤ r → r ≤ d → ok A b r (S \ Z) L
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

private abbrev K (d : ℕ) := d*(d+1)
private abbrev px (d a b : ℕ) := d*(b-a)
private abbrev pz (d a b : ℕ) := (d+1)*(b-a)
private abbrev bonus (d a b : ℕ) := d*((d+2)*a-b)

private def rest (d : ℕ) (A : Fin n → Finset (Fin m)) (Z : Finset (Fin n))
    (V : Finset (Fin m)) (a : ℕ) :=
  ∑ i ∈ Z, (d+2-hit A V i)*a

private lemma restDrop (A : Fin n → Finset (Fin m)) (Z G : Finset (Fin n))
    {V W : Finset (Fin m)} (sub : V ⊆ W)
    (bad : miss A V (d+2) G)
    (up : ∀ i ∈ G, min (d+2) (hit A V i + 1) ≤ hit A W i) :
    rest d A Z W a + (G ∩ Z).card*a ≤ rest d A Z V a := by
  classical
  have hsum : (∑ i ∈ Z, if i ∈ G then a else 0) = (G ∩ Z).card * a := by
    rw [← sum_filter, filter_mem_eq_inter, inter_comm Z G, sum_const, smul_eq_mul]
  unfold rest
  rw [← hsum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ G
  · rw [if_pos hi]
    have low := bad i hi
    have gain := up i hi
    have h := Nat.mul_le_mul_right a (show d+2-hit A W i + 1 ≤ d+2-hit A V i by omega)
    rw [Nat.add_mul _ 1 a, one_mul] at h
    exact h
  · rw [if_neg hi, add_zero]
    have h := more A sub i
    exact Nat.mul_le_mul_right a (by omega)

private lemma scale (L t : ℕ) (h : t ≤ L) (T U : Finset (ℕ × Fin m)) (sub : U ⊆ T)
    (low : ∀ e ∈ U, min L e.1 ≤ t) :
    fund t U + U.card * (L-t) ≤ fund L T := by
  have eq : fund t U + U.card * (L-t) = fund L U := by
    have val : (∑ _e ∈ U, (L-t)) = U.card * (L-t) := by simp
    unfold fund
    rw [← val, ← sum_add_distrib]
    exact sum_congr rfl (fun e he => by have := low e he; omega)
  rw [eq]
  exact sum_le_sum_of_subset sub

set_option maxHeartbeats 1200000 in
private lemma exchange (A : Fin n → Finset (Fin m))
    (S Z : Finset (Fin n)) (V : Finset (Fin m)) (T : Finset (ℕ × Fin m)) (L : ℕ)
    (cov : ∀ G ⊆ S, is_ejr_cohesive_group A b (d+2) G →
      miss A V (d+2) G → backed d A V a Z G T) :
    ∃ W : Finset (Fin m), V ⊆ W ∧ W.card*L ≤ V.card*L + rest d A Z V a + fund L T ∧
      ok A b (d+2) S W := by
  classical
  suffices grow : ∀ j : ℕ, ∀ V : Finset (Fin m), ∀ T : Finset (ℕ × Fin m), ∀ L : ℕ,
      rest d A Z V a ≤ j →
      (∀ G ⊆ S, is_ejr_cohesive_group A b (d+2) G →
        miss A V (d+2) G → backed d A V a Z G T) →
      ∃ W : Finset (Fin m), V ⊆ W ∧ W.card*L ≤ V.card*L + rest d A Z V a + fund L T ∧
        ok A b (d+2) S W by
    exact grow _ V T L le_rfl cov
  clear cov V T L
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro V T L hbound cov
    let choose (t : ℕ) := T.filter fun e => min L e.1 ≤ t
    let works (t : ℕ) := ∀ G ⊆ S, is_ejr_cohesive_group A b (d+2) G →
      miss A V (d+2) G → backed d A V a Z G (choose t)
    have yesL : works L := by
      intro G gs co bad
      obtain ⟨e,et,fee⟩ := cov G gs co bad
      exact ⟨e,mem_filter.mpr ⟨et,min_le_left _ _⟩,fee⟩
    have existsT : ∃ t, works t := ⟨L,yesL⟩
    let t := Nat.find existsT
    have ht : t ≤ L := Nat.find_min' existsT yesL
    have good : works t := Nat.find_spec existsT
    let U := choose t
    have small (e) (h : e ∈ U) : min L e.1 ≤ t := (mem_filter.mp h).2
    have credit := scale L t ht T U (filter_subset _ _) small
    by_cases pay : U.card*L ≤ rest d A Z V a + fund L T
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
    have pt : 0 < t := by
      by_contra! hh
      have z : t = 0 := by omega
      rw [z,Nat.sub_zero] at credit
      omega
    have no : ¬works (t-1) := Nat.find_min existsT (show t-1 < t by omega)
    unfold works at no
    push Not at no
    obtain ⟨G,gs,co,bad,none⟩ := no
    have size : t ≤ (G ∩ Z).card * a := by
      obtain ⟨e,et,eq,ok⟩ := good G gs co bad
      by_contra! lt
      exact none ⟨e,mem_filter.mpr ⟨(mem_filter.mp et).1,by omega⟩,eq,ok⟩
    obtain ⟨c,_,up⟩ := pushOne A V co (by omega)
    have dec := restDrop (a := a) A Z G (subset_insert c V) bad up
    have lt : rest d A Z (insert c V) a < j := by omega
    have still (F) (fs : F ⊆ S) (fc : is_ejr_cohesive_group A b (d+2) F)
        (bf : miss A (insert c V) (d+2) F) : backed d A (insert c V) a Z F U := by
      obtain ⟨e,et,fee,done⟩ := good F fs fc (before A (subset_insert _ _) bf)
      exact ⟨e,et,fee,fun missF =>
        done (before A (insert_subset_insert _ (subset_insert _ _)) missF)⟩
    obtain ⟨W,sub,cost,okW⟩ := ih _ lt (insert c V) U t le_rfl still
    refine ⟨W,Subset.trans (subset_insert _ _) sub,?_,okW⟩
    have inc := Nat.mul_le_mul_right t (card_insert_le c V)
    rw [Nat.add_mul,one_mul] at inc
    have wc : W.card*t ≤ V.card*t + rest d A Z V a + fund t U := by omega
    have prod (k : ℕ) : k*L = k*t + k*(L-t) := by rw [← Nat.left_distrib,Nat.add_sub_of_le ht]
    have lim : W.card ≤ V.card + U.card := by
      by_contra! gt
      have w := Nat.mul_lt_mul_of_pos_right gt pt
      rw [Nat.add_mul] at w
      rw [prod U.card] at pay
      omega
    have w := Nat.mul_le_mul_right (L-t) lim
    rw [Nat.add_mul] at w
    rw [prod W.card, prod V.card]
    omega

private lemma redeem (A : Fin n → Finset (Fin m)) (_hn : 0 < n)
    (S Z : Finset (Fin n)) (V : Finset (Fin m)) (T : Finset (ℕ × Fin m))
    (cov : ∀ G ⊆ S, is_ejr_cohesive_group A b (d+2) G →
      miss A V (d+2) G → backed d A V a Z G T) :
    ∃ L : Finset (Fin m), V ⊆ L ∧
      L.card*n ≤ V.card*n + rest d A Z V a + fund n T ∧ ok A b (d+2) S L := by
  exact exchange A S Z V T n cov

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
private lemma termFill (A : Fin n → Finset (Fin m)) (hn : 0 < n) (κ : ℕ) (hk : 0 < κ)
    (X Z : Finset (Fin n)) (V : Finset (Fin m)) (k r p d q : ℕ) (hr : 0 < r)
    (C : Finset (Fin n) → Prop)
    (coh : ∀ G, C G → is_ejr_cohesive_group A k r G)
    (pay : ∀ G, C G → κ*n ≤ (G ∩ X).card*p + (G ∩ Z).card*q) :
    ∃ L : Finset (Fin m), V ⊆ L ∧
      κ*(L.card*n) + (termBank A L X r p d + termBank A L Z r q 0) ≤
      κ*(V.card*n) + (termBank A V X r p d + termBank A V Z r q 0) ∧
      ∀ G, C G → ¬miss A L r G := by
  classical
  have hp := Nat.mul_pos hk hn
  let cash := fun B => termBank A B X r p d + termBank A B Z r q 0
  suffices grow : ∀ e : ℕ, ∀ B : Finset (Fin m), cash B ≤ e →
      ∃ L : Finset (Fin m), B ⊆ L ∧ κ*(L.card*n) + cash L ≤ κ*(B.card*n) + cash B ∧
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
    have dec : cash (insert c B) + κ*n ≤ cash B := by
      have hx := termDrop A X G r p d (subset_insert c B) bad inc
      have hz := termDrop A Z G r q 0 (subset_insert c B) bad inc
      have cost := pay G hG
      unfold cash
      omega
    obtain ⟨L, sub, cost, okL⟩ := ih (cash (insert c B)) (by omega) (insert c B) le_rfl
    have sz := Nat.mul_le_mul_right n (card_insert_le c B)
    rw [Nat.add_mul, one_mul] at sz
    have sz2 := Nat.mul_le_mul_left κ sz
    rw [mul_add] at sz2
    exact ⟨L, (subset_insert c B).trans sub, by omega, okL⟩

private lemma termJR (A : Fin n → Finset (Fin m)) (hn : 0 < n) (hd : 1 ≤ d)
    (S X : Finset (Fin n)) (U : Finset (Fin m)) (jr : due A a S X U) :
    ∃ W : Finset (Fin m), U ⊆ W ∧ ok A a 1 S W ∧
      K d*(W.card*n) + termBank A W X 1 (K d*a) 0 ≤ K d*(U.card*n) + K d*(X.card*a) := by
  classical
  let C := fun G => G ⊆ S ∧ is_ejr_cohesive_group A a 1 G ∧ G ⊆ X
  have pay : ∀ G, C G → K d*n ≤ (G ∩ X).card*(K d*a) + (G ∩ ∅).card*0 := by
    intro G hG
    have size := hG.2.1.1
    rw [inter_eq_left.mpr hG.2.2, mul_left_comm G.card (K d) a]
    rw [mul_zero,add_zero]
    exact Nat.mul_le_mul_left _ (by simpa using size)
  obtain ⟨W, sub, cost, good⟩ :=
    termFill A hn (K d) (by unfold K; positivity) X ∅ U a 1 (K d*a) 0 0 (by decide) C (fun _ h => h.2.1) pay
  rw [termEmpty, termEmpty] at cost
  have init : termBank A U X 1 (K d*a) 0 ≤ K d*(X.card*a) := by
    calc
      _ ≤ ∑ _i ∈ X, K d*a := by
        apply sum_le_sum
        intro i _
        exact (termAnti 1 (K d*a) 0 (Nat.zero_le (hit A U i))).trans (by simp [termUnit])
      _ = _ := by rw [sum_const, smul_eq_mul, mul_left_comm]
  refine ⟨W, sub, ?_, by omega⟩
  intro G gs gh bad
  exact good G ⟨gs, gh, jr G gs gh (before A sub bad)⟩ bad

set_option maxHeartbeats 800000 in
private lemma termPrice {x z : ℕ} (ha : 0 < a) (hd : 1 ≤ d)
    (lo : (d+1)*a ≤ b) (up : b ≤ (d+2)*a)
    (hx : x*a < n) (h : (d+2)*n ≤ (x+z)*b) :
    K d*n ≤ x*px d a b + z*pz d a b := by
  let c := b-a
  have hab : a ≤ b := by
    have h1 := Nat.mul_le_mul_right a (show 1 ≤ d+1 by omega)
    simpa only [one_mul] using h1.trans lo
  have he : a+c = b := Nat.add_sub_of_le hab
  have low : d*a ≤ c := by
    rw [Nat.add_mul, one_mul] at lo
    omega
  have high : c ≤ (d+1)*a := by
    have eq : (d+2)*a = (d+1)*a + a := by ring
    omega
  have quad : K d*a*(a+c) + (a+c)*c ≤ (d+2)*((d+1)*a*c) := by
    obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le low
    have hy' : y ≤ a := by
      rw [Nat.add_mul, one_mul] at high
      omega
    have add : K d*a*(a+c) + (a+c)*c + y*y ≤ (d+2)*((d+1)*a*c) + y*y := by
      calc
        _ ≤ K d*a*(a+c) + (a+c)*c + y*a :=
          Nat.add_le_add_left (Nat.mul_le_mul_left y hy') _
        _ = _ := by rw [hy]; unfold K; ring
    exact Nat.le_of_add_le_add_right add
  rw [← he] at h
  change K d*n ≤ x*(d*c) + z*((d+1)*c)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < a*(a+c) by positivity)
  have sum : K d*n*(a*(a+c)) + x*a*((a+c)*c) ≤
      (x*(d*c) + z*((d+1)*c))*(a*(a+c)) + x*a*((a+c)*c) := by
    calc
      _ ≤ K d*n*(a*(a+c)) + n*((a+c)*c) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hx.le) _
      _ = (K d*a*(a+c) + (a+c)*c)*n := by ring
      _ ≤ (d+2)*((d+1)*a*c)*n := Nat.mul_le_mul_right _ quad
      _ = ((d+2)*n)*((d+1)*a*c) := by ring
      _ ≤ ((x+z)*(a+c))*((d+1)*a*c) := Nat.mul_le_mul_right _ h
      _ = _ := by ring
  exact Nat.le_of_add_le_add_right sum

private lemma termCarry (A : Fin n → Finset (Fin m))
    (lo : (d+1)*a ≤ b) (up : b ≤ (d+2)*a)
    (X : Finset (Fin n)) {W P : Finset (Fin m)} (wp : W ⊆ P) :
    termBank A P X (d+2) (px d a b) (bonus d a b) ≤
      termBank A W X 1 (K d*a) 0 + K d*(X.card*(b-a)) := by
  have hab : a ≤ b := by
    rw [Nat.add_mul, one_mul] at lo
    omega
  have he : (b-a) + ((d+2)*a-b) = (d+1)*a := by
    have eq : (d+2)*a = (d+1)*a + a := by ring
    omega
  have zero : termUnit (d+2) (px d a b) (bonus d a b) 0 =
      K d*a + K d*(b-a) := by
    rw [termUnit, Nat.sub_zero, if_pos rfl]
    calc
      _ = K d*(b-a) + d*((b-a) + ((d+2)*a-b)) := by unfold px bonus K; ring
      _ = _ := by rw [he]; unfold K; ring
  have one : termUnit (d+2) (px d a b) (bonus d a b) 1 = K d*(b-a) := by
    unfold termUnit
    rw [show d+2-1 = d+1 by omega, if_neg (by decide : (1 : ℕ) ≠ 0), add_zero]
    unfold px K
    ring
  have eq : K d*(X.card*(b-a)) = ∑ _i ∈ X, K d*(b-a) := by
    rw [sum_const, smul_eq_mul, mul_left_comm (K d) X.card]
  unfold termBank
  rw [eq, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply (termAnti (d+2) (px d a b) (bonus d a b) (more A wp i)).trans
  by_cases h : hit A W i = 0
  · rw [h, zero]
    simp [termUnit]
  · apply (termAnti (d+2) (px d a b) (bonus d a b)
      (show 1 ≤ hit A W i by omega)).trans
    rw [one]
    exact Nat.le_add_left _ _

private lemma termStart (A : Fin n → Finset (Fin m)) (hd : 1 ≤ d)
    (lo : (d+1)*a ≤ b) (up : b ≤ (d+2)*a)
    (X Z : Finset (Fin n)) {U V W : Finset (Fin m)} (uv : U ⊆ V) (uw : U ⊆ W)
    (z2 : ∀ i ∈ Z, 2 ≤ hit A V i)
    (early : K d*(W.card*n) + termBank A W X 1 (K d*a) 0 ≤
      K d*(U.card*n) + K d*(X.card*a)) :
    K d*((V ∪ W).card*n) +
      (termBank A (V ∪ W) X (d+2) (px d a b) (bonus d a b) +
        termBank A (V ∪ W) Z (d+2) (pz d a b) 0) ≤
      K d*(V.card*n) + K d*(X.card*b) + K d*(Z.card*(b-a)) := by
  have xc := termCarry A lo up X (show W ⊆ V ∪ W from subset_union_right)
  have two : termUnit (d+2) (pz d a b) 0 2 = K d*(b-a) := by
    unfold termUnit
    rw [Nat.add_sub_cancel, if_neg (by decide : (2 : ℕ) ≠ 0), add_zero]
    unfold pz K
    ring
  have zc : termBank A (V ∪ W) Z (d+2) (pz d a b) 0 ≤ K d*(Z.card*(b-a)) := by
    calc
      _ ≤ ∑ _i ∈ Z, K d*(b-a) := by
        apply sum_le_sum
        intro i hi
        have h := (z2 i hi).trans (more A (show V ⊆ V ∪ W from subset_union_left) i)
        exact (termAnti (d+2) (pz d a b) 0 h).trans two.le
      _ = _ := by rw [sum_const, smul_eq_mul, mul_left_comm Z.card (K d)]
  have size : (V ∪ W).card + U.card ≤ V.card + W.card := by
    have sub := card_le_card (subset_inter uv uw)
    have h := card_union_add_card_inter V W
    omega
  have card := Nat.mul_le_mul_left (K d) (Nat.mul_le_mul_right n size)
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add] at card
  have hab : a ≤ b := by
    have h1 := Nat.mul_le_mul_right a (show 1 ≤ d+1 by omega)
    simpa only [one_mul] using h1.trans lo
  have eq : K d*(X.card*a) + K d*(X.card*(b-a)) = K d*(X.card*b) := by
    rw [← Nat.mul_add, ← Nat.mul_add, Nat.add_sub_of_le hab]
  omega

private lemma midRate {j : ℕ} (h : (j+1)*a ≤ b) : j*b ≤ (j+1)*(b-a) := by
  have hab : a ≤ b := by
    rw [Nat.add_mul, one_mul] at h
    omega
  have sum : (j+1)*(b-a) + (j+1)*a = j*b + b := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hab]
    ring
  omega

private lemma midX (lo : (d+1)*a ≤ b) (up : b ≤ (d+2)*a) (v : ℕ) :
    termUnit (d+1) (d*b) 0 v ≤ termUnit (d+2) (px d a b) (bonus d a b) v := by
  by_cases hv : v = 0
  · have hab : a ≤ b := by
      rw [Nat.add_mul, one_mul] at lo
      omega
    have he : (b-a) + ((d+2)*a-b) = (d+1)*a := by
      have hx : (d+2)*a = (d+1)*a + a := by ring
      omega
    have eq : (d+2)*px d a b + bonus d a b = (d+1)*(d*b) := by
      calc
        _ = d*(d+1)*(b-a) + d*((b-a) + ((d+2)*a-b)) := by unfold px bonus; ring
        _ = d*(d+1)*((b-a)+a) := by rw [he]; ring
        _ = _ := by rw [Nat.sub_add_cancel hab]; ring
    simp only [termUnit, hv, Nat.sub_zero, if_pos rfl, add_zero]
    exact eq.ge
  by_cases high : d+1 ≤ v
  · simp [termUnit, Nat.sub_eq_zero_of_le high]
  have ht : (d+1-v+1)*a ≤ b :=
    (Nat.mul_le_mul_right _ (show d+1-v+1 ≤ d+1 by omega)).trans lo
  simp only [termUnit, if_neg hv, add_zero]
  calc
    _ = d*((d+1-v)*b) := by ring
    _ ≤ d*((d+1-v+1)*(b-a)) := Nat.mul_le_mul_left _ (midRate ht)
    _ = _ := by rw [show d+2-v = d+1-v+1 by omega]; unfold px; ring

private lemma midZ (q d v w : ℕ) (h : v ≤ w) :
    termUnit (d+2) q 0 w + termUnit (d+1) q 0 v ≤
      termUnit (d+1) q 0 w + termUnit (d+2) q 0 v := by
  have hnum : d+2-w + (d+1-v) ≤ d+1-w + (d+2-v) := by omega
  simpa only [termUnit, ite_self, add_zero, Nat.add_mul] using Nat.mul_le_mul_right q hnum

set_option maxHeartbeats 800000 in
private lemma termMid (A : Fin n → Finset (Fin m)) (hn : 0 < n) (hd : 1 ≤ d)
    (lo : (d+1)*a ≤ b) (up : b ≤ (d+2)*a)
    (S X Z : Finset (Fin n)) (P : Finset (Fin m)) (dis : Disjoint X Z)
    (lower : ∀ G ⊆ S, is_ejr_cohesive_group A b (d+1) G →
      miss A P (d+1) G → G ⊆ X ∪ Z) :
    ∃ L : Finset (Fin m), P ⊆ L ∧ ok A b (d+1) S L ∧
      K d*(L.card*n) + (termBank A L X (d+1) (d*b) 0 +
        termBank A L Z (d+2) (pz d a b) 0) ≤
      K d*(P.card*n) + (termBank A P X (d+2) (px d a b) (bonus d a b) +
        termBank A P Z (d+2) (pz d a b) 0) := by
  let C := fun G => G ⊆ S ∧ is_ejr_cohesive_group A b (d+1) G ∧ G ⊆ X ∪ Z
  have hk : 0 < K d := Nat.mul_pos hd (by omega)
  have pay : ∀ G, C G → K d*n ≤
      (G ∩ X).card*(d*b) + (G ∩ Z).card*(pz d a b) := by
    intro G hG
    have sep : Disjoint (G ∩ X) (G ∩ Z) := dis.mono inter_subset_right inter_subset_right
    have sz : G.card = (G ∩ X).card + (G ∩ Z).card := by
      rw [← card_union_of_disjoint sep, ← inter_union_distrib_left, inter_eq_left.mpr hG.2.2]
    calc
      K d*n = d*((d+1)*n) := by unfold K; ring
      _ ≤ d*(G.card*b) := Nat.mul_le_mul_left _ hG.2.1.1
      _ = G.card*(d*b) := by ring
      _ = (G ∩ X).card*(d*b) + (G ∩ Z).card*(d*b) := by rw [sz, Nat.add_mul]
      _ ≤ _ := Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (midRate lo))
  obtain ⟨L, sub, cost, good⟩ :=
    termFill A hn (K d) hk X Z P b (d+1) (d*b) 0 (pz d a b) (by omega) C
      (fun _ h => h.2.1) pay
  have xc : termBank A P X (d+1) (d*b) 0 ≤
      termBank A P X (d+2) (px d a b) (bonus d a b) := by
    unfold termBank
    exact sum_le_sum fun i _ => midX lo up (hit A P i)
  have zc : termBank A L Z (d+2) (pz d a b) 0 + termBank A P Z (d+1) (pz d a b) 0 ≤
      termBank A L Z (d+1) (pz d a b) 0 + termBank A P Z (d+2) (pz d a b) 0 := by
    unfold termBank
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun i _ => midZ _ _ _ _ (more A sub i)
  refine ⟨L, sub, ?_, by omega⟩
  intro G gs gh bad
  exact good G ⟨gs, gh, lower G gs gh (before A sub bad)⟩ bad

private lemma lowQuota {r v g : ℕ} (low : r ≤ d+1) (mass : r*n ≤ g*b) :
    r*(K d*n) ≤ v*(K d*n) + termUnit (d+1) (d*b) 0 v * g := by
  calc
    r*(K d*n) = (d+1)*(d*(r*n)) := by unfold K; ring
    _ ≤ (v+(d+1-v))*(d*(r*n)) := Nat.mul_le_mul_right _ (by omega)
    _ = v*(d*(r*n)) + (d+1-v)*(d*(r*n)) := Nat.add_mul _ _ _
    _ ≤ v*(d*((d+1)*n)) + (d+1-v)*(d*(g*b)) :=
      Nat.add_le_add
        (Nat.mul_le_mul_left v (Nat.mul_le_mul_left d (Nat.mul_le_mul_right n low)))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left d mass))
    _ = _ := by simp only [termUnit, ite_self, add_zero]; unfold K; ring

set_option maxHeartbeats 1500000 in
private lemma termLow (A : Fin n → Finset (Fin m)) (hn : 0 < n) (hd : 1 ≤ d)
    (X : Finset (Fin n)) (P : Finset (Fin m)) :
    ∃ L : Finset (Fin m), P ⊆ L ∧
      K d*(L.card*n) ≤ K d*(P.card*n) + termBank A P X (d+1) (d*b) 0 ∧
      ∀ r, 1 ≤ r → r ≤ d+1 → ok A b r X L := by
  classical
  let N := K d*n
  let cash (i : Fin n) :=
    if i ∈ X then termUnit (d+1) (d*b) 0 (hit A P i) else 0
  let p (i : Fin n) : ℚ := (cash i : ℚ) / N
  have hN : 0 < N := Nat.mul_pos (Nat.mul_pos hd (Nat.succ_pos d)) hn
  have hnq : (0 : ℚ) < N := by exact_mod_cast hN
  have p0 : ∀ i, 0 ≤ p i := by intro i; unfold p; positivity
  have paid (i : Fin n) : p i * N = (cash i : ℚ) := div_mul_cancel₀ _ hnq.ne'
  have total : (∑ i, p i) * N = (termBank A P X (d+1) (d*b) 0 : ℚ) := by
    have eq : (∑ i, cash i) = termBank A P X (d+1) (d*b) 0 := by
      unfold cash termBank
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [sum_mul, ← eq, Nat.cast_sum]
    exact sum_congr rfl (fun i _ => paid i)
  have afford (r : ℕ) (low : r ≤ d+1) (G : Finset (Fin n))
      (gs : G ⊆ X) (co : is_ejr_cohesive_group A b r G) (i : Fin n) (hi : i ∈ G) :
      (r : ℚ) ≤ ((A i ∩ P).card : ℚ) + p i * G.card := by
    have bound : r*N ≤ (A i ∩ P).card*N + cash i * G.card := by
      unfold cash
      rw [if_pos (gs hi)]
      exact lowQuota (v := hit A P i) low co.1
    apply le_of_mul_le_mul_right _ hnq
    calc
      (r : ℚ) * N ≤ ((A i ∩ P).card : ℚ)*N + (cash i : ℚ)*G.card := by
        exact_mod_cast bound
      _ = (((A i ∩ P).card : ℚ) + p i * G.card)*N := by rw [← paid i]; ring
  let common (G : Finset (Fin n)) :=
    univ.filter fun c => ∀ i ∈ G, c ∈ A i
  let kept (G : Finset (Fin n)) := (common G ∩ P).card
  let B (i : Fin n) := A i \ P
  let needs (k t : ℕ) (G : Finset (Fin n)) :=
    1 ≤ t ∧ G ⊆ X ∧ k+t ≤ d+1 ∧ is_ejr_cohesive_group A b (k+t) G ∧ kept G = k
  let extra (k _d : ℕ) (i : Fin n) := (A i ∩ P).card - k
  have occupied (r : ℕ) (hr : 1 ≤ r) (G : Finset (Fin n))
      (co : is_ejr_cohesive_group A b r G) : G.Nonempty := by
    apply card_pos.mp
    have big : r*n ≤ G.card*b := co.1
    by_contra bad
    rw [show G.card = 0 by omega, zero_mul] at big
    exact (Nat.mul_pos hr hn).not_ge big
  have already (G : Finset (Fin n)) (i : Fin n) (hi : i ∈ G) :
      kept G ≤ (A i ∩ P).card := by
    apply card_le_card
    intro c hc
    obtain ⟨hall,hv⟩ := mem_inter.mp hc
    exact mem_inter.mpr ⟨(mem_filter.mp hall).2 i hi,hv⟩
  have valid (k t : ℕ) (G : Finset (Fin n)) (req : needs k t G) :
      G.Nonempty ∧ t ≤ (univ.filter fun c => ∀ i ∈ G, c ∈ B i).card := by
    obtain ⟨ht,_,_,co,hk⟩ := req
    refine ⟨occupied (k+t) (by omega) G co,?_⟩
    have sub : common G \ P ⊆ univ.filter fun c => ∀ i ∈ G, c ∈ B i := by
      intro c hc
      obtain ⟨hall,out⟩ := mem_sdiff.mp hc
      exact mem_filter.mpr ⟨mem_univ _,fun i hi =>
        mem_sdiff.mpr ⟨(mem_filter.mp hall).2 i hi,out⟩⟩
    have allc : k+t ≤ (common G).card := co.2
    have splitCard : (common G \ P).card + kept G = (common G).card :=
      card_sdiff_add_card_inter (common G) P
    exact (show t ≤ (common G \ P).card by omega).trans (card_le_card sub)
  have price (k t : ℕ) (G : Finset (Fin n)) (req : needs k t G) (i : Fin n) (hi : i ∈ G) :
      (t : ℚ) ≤ (extra k t i : ℚ) + p i * G.card := by
    obtain ⟨ht,gs,low,co,hk⟩ := req
    have bound := afford (k+t) low G gs co i hi
    have prev : k ≤ (A i ∩ P).card := hk.ge.trans (already G i hi)
    rw [Nat.cast_add] at bound
    change (t : ℚ) ≤ (((A i ∩ P).card - k : ℕ) : ℚ) + p i * G.card
    rw [Nat.cast_sub prev]
    linarith only [bound]
  obtain ⟨W,cost,doneAll⟩ := ejr_discounted_completion B needs extra p p0 valid price
  have extP : P ⊆ P ∪ W := subset_union_left
  refine ⟨P ∪ W,extP,?_,?_⟩
  · have wc : W.card*N ≤ termBank A P X (d+1) (d*b) 0 := by
      have h := (mul_le_mul_of_nonneg_right cost hnq.le).trans_eq total
      exact_mod_cast h
    calc
      K d*((P ∪ W).card*n) = (P ∪ W).card*N := by unfold N; ring
      _ ≤ (P.card+W.card)*N := Nat.mul_le_mul_right N (card_union_le P W)
      _ = K d*(P.card*n) + W.card*N := by unfold N; ring
      _ ≤ _ := Nat.add_le_add_left wc _
  intro r hr low G gs co bad
  by_cases done : r ≤ kept G
  · obtain ⟨i,hi⟩ := occupied r hr G co
    exact (bad i hi).not_ge ((done.trans (already G i hi)).trans (more A extP i))
  have req : needs (kept G) (r - kept G) G := by
    refine ⟨by omega,gs,?_,?_,rfl⟩
    · rw [show kept G + (r - kept G) = r by omega]
      exact low
    · rw [show kept G + (r - kept G) = r by omega]
      exact co
  obtain ⟨i,hi,got⟩ := doneAll (kept G) (r - kept G) G req
  apply (bad i hi).not_ge
  have dis : Disjoint (B i ∩ W) (A i ∩ P) := by
    rw [disjoint_left]
    intro c hc hv
    exact (mem_sdiff.mp (mem_inter.mp hc).1).2 (mem_inter.mp hv).2
  have count : (B i ∩ W).card + (A i ∩ P).card ≤ (A i ∩ (P ∪ W)).card := by
    rw [← card_union_of_disjoint dis]
    apply card_le_card
    intro c hc
    rcases mem_union.mp hc with hw|hv
    · obtain ⟨hb,hw⟩ := mem_inter.mp hw
      exact mem_inter.mpr ⟨(mem_sdiff.mp hb).1,mem_union.mpr (Or.inr hw)⟩
    · obtain ⟨ha,hv⟩ := mem_inter.mp hv
      exact mem_inter.mpr ⟨ha,extP hv⟩
  have prev := already G i hi
  change r - kept G ≤ (B i ∩ W).card + ((A i ∩ P).card - kept G) at got
  change r ≤ (A i ∩ (P ∪ W)).card
  omega

set_option maxHeartbeats 1800000 in
private lemma terminal (A : Fin n → Finset (Fin m)) (hn : 0 < n) (ha : 0 < a)
    (hd : 1 ≤ d) (lo : (d+1)*a ≤ b) (up : b ≤ (d+2)*a) (S X Z : Finset (Fin n)) (U V : Finset (Fin m))
    (T : Finset (ℕ × Fin m)) (dis : Disjoint X Z) (uv : U ⊆ V)
    (jr : due A a S X U) (dd : debt d A a b S X Z V T)
    (small : ∀ G ⊆ S, is_ejr_cohesive_group A b (d+2) G → miss A V (d+2) G → G ⊆ X ∪ Z →
      (G ∩ X).card * a < n) :
    out d A a b S X Z U V T := by
  classical
  obtain ⟨W, uw, wok, wc⟩ := termJR A hn hd S X U jr
  have start := termStart A hd lo up X Z uv uw dd.1 wc
  let C := fun G => G ⊆ S ∧ is_ejr_cohesive_group A b (d+2) G ∧ miss A V (d+2) G ∧ G ⊆ X ∪ Z
  have pay : ∀ G, C G → K d*n ≤ (G ∩ X).card*px d a b + (G ∩ Z).card*pz d a b := by
    intro G hG
    obtain ⟨gs, gh, bad, sub⟩ := hG
    have sep : Disjoint (G ∩ X) (G ∩ Z) :=
      dis.mono inter_subset_right inter_subset_right
    have sz : G.card = (G ∩ X).card + (G ∩ Z).card := by
      rw [← card_union_of_disjoint sep, ← inter_union_distrib_left, inter_eq_left.mpr sub]
    exact termPrice ha hd lo up (small G gs gh bad sub) (by rw [← sz]; exact gh.1)
  obtain ⟨P, sub, pc, covered⟩ := termFill A hn (K d) (by unfold K; positivity) X Z (V ∪ W) b (d+2) (px d a b) (bonus d a b)
    (pz d a b) (by omega) C (fun _ h => h.2.1) pay
  have vp : V ⊆ P := subset_union_left.trans sub
  have wp : W ⊆ P := subset_union_right.trans sub
  obtain ⟨Q,pq,qok,qc⟩ := termMid A hn hd lo up S X Z P dis
    (fun G gs gh bad => dd.2.1 _ (by omega) le_rfl G gs gh (before A vp bad))
  have vq := vp.trans pq
  have cov : ∀ G ⊆ S, is_ejr_cohesive_group A b (d+2) G → miss A Q (d+2) G →
      backed d A Q a Z G T := by
    intro G gs gh bad
    rcases dd.2.2 G gs gh (before A vq bad) with beyond|back
    · exact (covered G ⟨gs,gh,before A vq bad,beyond⟩ (before A pq bad)).elim
    obtain ⟨e,et,price,right⟩ := back
    exact ⟨e,et,price,fun miss' => right (before A (insert_subset_insert e.2 vq) miss')⟩
  obtain ⟨R,qr,rc,rok⟩ := redeem A hn S Z Q T cov
  obtain ⟨L,rl,lc,lok⟩ := termLow (b := b) A hn hd X R
  have ql := qr.trans rl
  have kp : 0 < K d := Nat.mul_pos hd (by omega)
  refine ⟨W,L,uw,wp.trans (pq.trans ql),vq.trans ql,?_,?_,wok,?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ kp
    rw [mul_add]
    omega
  · have restZ : K d * rest d A Z Q a ≤ termBank A Q Z (d+2) (pz d a b) 0 := by
      have rate : K d*a ≤ pz d a b := by
        unfold K pz
        rw [mul_comm d, mul_assoc]
        apply Nat.mul_le_mul_left
        rw [add_mul,one_mul] at lo
        omega
      unfold rest termBank
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro i _
      simp only [termUnit, ite_self, add_zero]
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ rate
    have xr : termBank A R X (d+1) (d*b) 0 ≤ termBank A Q X (d+1) (d*b) 0 :=
      sum_le_sum fun i _ => termAnti _ _ _ (more A qr i)
    have rc' := Nat.mul_le_mul_left (K d) rc
    rw [mul_add, mul_add] at rc'
    apply Nat.le_of_mul_le_mul_left _ kp
    unfold pool
    simp only [mul_add (K d)]
    omega
  · exact fun G gs gh bad => rok G gs gh (before A rl bad)
  · exact fun G gs gh bad => qok G gs gh (before A ql bad)
  · intro r hr rd G gs co bad
    have gz : G ⊆ X ∪ Z :=
      dd.2.1 r hr (by omega) G (gs.trans sdiff_subset) co (before A (vq.trans ql) bad)
    have gx : G ⊆ X := fun i hi => (mem_union.mp (gz hi)).resolve_right (mem_sdiff.mp (gs hi)).2
    exact lok r hr (by omega) G gx co bad

private lemma portions {G X Z : Finset (Fin n)} (sub : G ⊆ X ∪ Z) :
    G.card ≤ (G ∩ X).card + (G ∩ Z).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i gi
  rcases mem_union.mp (sub gi) with xi|zi
  · exact mem_union_left _ (mem_inter.mpr ⟨gi,xi⟩)
  · exact mem_union_right _ (mem_inter.mpr ⟨gi,zi⟩)

private lemma deficitBound {x z y w : ℕ} (lo : (d+1)*a ≤ b)
    (big : (d+2)*n ≤ (x+z)*b) (enough : (d+2)*n ≤ (y+w)*b) (order : y ≤ x) :
    (d+2)*n - (x*b + z*(b-a)) ≤ w*a := by
  have ha : a ≤ b := by rw [Nat.add_mul, one_mul] at lo; omega
  have mul (k : ℕ) : k*(b-a) + k*a = k*b := by rw [← Nat.left_distrib,Nat.sub_add_cancel ha]
  rw [Nat.add_mul x z b] at big
  rw [Nat.add_mul y w b] at enough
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

private lemma addSteps (A : Fin n → Finset (Fin m)) {G : Finset (Fin n)}
    (co : is_ejr_cohesive_group A b (d+2) G) (V : Finset (Fin m)) (k : ℕ) :
    ∃ D : Finset (Fin m), V ⊆ D ∧ D.card ≤ V.card+k ∧
      ∀ i ∈ G, min (d+2) (hit A V i + k) ≤ hit A D i := by
  induction k with
  | zero =>
    refine ⟨V,Subset.rfl,by omega,?_⟩
    intro i _
    exact min_le_right _ _
  | succ k ih =>
    obtain ⟨W,vw,wc,gain⟩ := ih
    obtain ⟨c,_,step⟩ := pushOne A W co (by omega)
    refine ⟨insert c W,vw.trans (subset_insert _ _),?_,?_⟩
    · have cap := card_insert_le c W
      omega
    intro i hi
    have h := gain i hi
    have j := step i hi
    omega

private lemma mark (A : Fin n → Finset (Fin m)) (hd : 1 ≤ d) {U V : Finset (Fin m)}
    (uv : U ⊆ V) {G : Finset (Fin n)} (co : is_ejr_cohesive_group A b (d+2) G) :
    ∃ (W D : Finset (Fin m)) (e : Fin m), U ⊆ W ∧ W ⊆ D ∧ V ⊆ D ∧
      W.card ≤ U.card+1 ∧ D.card ≤ V.card+(d+1) ∧
      ∀ i ∈ G, 1 ≤ hit A W i ∧ d+1 ≤ hit A D i ∧
        (2 ≤ hit A V i → d+2 ≤ hit A D i) ∧ d+2 ≤ hit A (insert e D) i := by
  have pos : 0 < d+2 := hd.trans (Nat.le_add_right d 2)
  obtain ⟨c,yes,step⟩ := pushOne A V co pos
  obtain ⟨D,cd,cost,gain⟩ := addSteps A co (insert c V) d
  obtain ⟨e,_,finish⟩ := pushOne A D co pos
  refine ⟨insert c U,D,e,subset_insert _ _,
    Subset.trans (insert_subset_insert _ uv) cd,
    Subset.trans (subset_insert _ _) cd,card_insert_le _ _,?_,?_⟩
  · have cap := card_insert_le c V
    omega
  intro i gi
  have first : 0 < hit A (insert c U) i :=
    card_pos.mpr ⟨c,mem_inter.mpr ⟨yes i gi,mem_insert_self _ _⟩⟩
  have h1 := step i gi
  have h2 := gain i gi
  have h3 := finish i gi
  omega

private lemma leftover (G X : Finset (Fin n)) (a : ℕ) :
    (X \ G).card*a + (G ∩ X).card*a = X.card*a := by
  rw [← Nat.add_mul, inter_comm,card_sdiff_add_card_inter]

set_option maxHeartbeats 2200000 in
private lemma settle (A : Fin n → Finset (Fin m)) (hn : 0 < n) (ha : 0 < a)
    (hd : 1 ≤ d) (lo : (d+1)*a ≤ b) (up : b ≤ (d+2)*a) (S X Z : Finset (Fin n)) (U V : Finset (Fin m))
    (T : Finset (ℕ × Fin m)) (dis : Disjoint X Z) (uv : U ⊆ V)
    (jr : due A a S X U) (dd : debt d A a b S X Z V T) :
    out d A a b S X Z U V T := by
  classical
  induction X using Finset.strongInduction generalizing Z U V T with
  | H X ih =>
    let R := S.powerset.filter fun G => is_ejr_cohesive_group A b (d+2) G ∧
      miss A V (d+2) G ∧ G ⊆ X ∪ Z
    have test (G : Finset (Fin n)) (gs : G ⊆ S) (co : is_ejr_cohesive_group A b (d+2) G)
        (bad : miss A V (d+2) G) (xz : G ⊆ X ∪ Z) : G ∈ R :=
      mem_filter.mpr ⟨mem_powerset.mpr gs,co,bad,xz⟩
    by_cases done : ∀ G ∈ R, (G ∩ X).card * a < n
    · exact terminal A hn ha hd lo up S X Z U V T dis uv jr dd
        (fun G gs co bad xz => done G (test G gs co bad xz))
    push Not at done
    obtain ⟨H,hR,rich⟩ := done
    obtain ⟨G,gR,most⟩ := R.exists_max_image (fun F => (F ∩ X).card) ⟨H,hR⟩
    obtain ⟨_,co,_,xz⟩ := mem_filter.mp gR
    have many : n ≤ (G ∩ X).card*a := rich.trans (Nat.mul_le_mul_right a (most H hR))
    have big : (d+2)*n ≤ ((G ∩ X).card + (G ∩ Z).card)*b :=
      co.1.trans (Nat.mul_le_mul_right _ (portions xz))
    let Y := X \ G
    let J := Z \ G
    have lt : Y ⊂ X := by
      have pos : 0 < (G ∩ X).card := Nat.pos_of_mul_pos_right (hn.trans_le many)
      have c : Y.card + (G ∩ X).card = X.card := by
        rw [inter_comm]
        exact card_sdiff_add_card_inter _ _
      exact ⟨sdiff_subset,fun h => (show Y.card < X.card by omega).not_ge (card_le_card h)⟩
    obtain ⟨W,D,e,uw,wd,vd,early,late,gain⟩ := mark A hd uv co
    let gap := (d+2)*n - ((G ∩ X).card*b + (G ∩ Z).card*(b-a))
    let P := insert (gap,e) T
    have j' : due A a S Y W := by
      intro F fs fc bad i fi
      refine mem_sdiff.mpr ⟨jr F fs fc (before A uw bad) fi,?_⟩
      exact fun gi => (bad i fi).not_ge (gain i gi).1
    have d' : debt d A a b S Y J D P := by
      refine ⟨fun i ij => (dd.1 i (mem_sdiff.mp ij).1).trans (more A vd i),?_,?_⟩
      · intro r hr h2 F fs fc bad i fi
        have ng : i ∉ G := fun gi => (bad i fi).not_ge (h2.trans (gain i gi).2.1)
        rcases mem_union.mp (dd.2.1 r hr h2 F fs fc (before A vd bad) fi) with xi|zi
        · exact mem_union_left _ (mem_sdiff.mpr ⟨xi,ng⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨zi,ng⟩)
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
    have cut : S \ Z ⊆ S \ J := fun _ h => mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,
      fun h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1⟩
    refine ⟨W',L,uw.trans ww,wl,vd.trans dl,?_,?_,jok,lok.1,lok.2.1,
      fun r hr hr' F fs => lok.2.2 r hr hr' F (fs.trans cut)⟩
    · have c := Nat.mul_le_mul_right n early
      rw [Nat.add_mul, one_mul] at c
      have left : Y.card*a + (G ∩ X).card*a = X.card*a := leftover G X a
      omega
    have c := Nat.mul_le_mul_right n late
    rw [Nat.add_mul] at c
    have left : Y.card*b + (G ∩ X).card*b = X.card*b := leftover G X b
    have rest : J.card*(b-a) + (G ∩ Z).card*(b-a) = Z.card*(b-a) := leftover G Z (b-a)
    have val : fund n P ≤ fund n T + (n-gap) := issue T (gap,e)
    have fee : (d+1)*n ≤ (G ∩ X).card*b := by
      calc
        (d+1)*n ≤ (d+1)*((G ∩ X).card*a) := Nat.mul_le_mul_left _ many
        _ = (G ∩ X).card*((d+1)*a) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ lo
    have splitCost : (d+2)*n = (d+1)*n + n := by ring
    have gapBound : gap ≤ n := by
      unfold gap
      omega
    have paid :
        (d+1)*n + (n-gap) ≤ (G ∩ X).card*b + (G ∩ Z).card*(b-a) := by
      have total : (d+2)*n ≤ (G ∩ X).card*b + (G ∩ Z).card*(b-a) + gap := by
        unfold gap
        omega
      omega
    unfold pool at ll ⊢
    omega

private lemma witness (A : Fin n → Finset (Fin m))
    {G : Finset (Fin n)} {r : ℕ} {W : Finset (Fin m)} (h : ¬miss A W r G) :
    ∃ i ∈ G, r ≤ (A i ∩ W).card := by
  by_contra fail
  exact h (fun i hi => lt_of_not_ge (fun le => fail ⟨i,hi,le⟩))

end EJRInterval
open Finset

theorem ejr_pair_preservation_window {n m a b s : ℕ} (A : Fin n → Finset (Fin m))
    (hn : 0 < n) (ha : 0 < a) (hs : 3 ≤ s) (lo : (s-1)*a ≤ b) (up : b ≤ s*a)
    (S Z : Finset (Fin n)) (B : Finset (Fin m)) (zs : Z ⊆ S) (bc : B.card*n ≤ Z.card*a)
    (z2 : ∀ i ∈ Z, 2 ≤ (A i ∩ B).card) :
    ∃ U V : Finset (Fin m), B ⊆ U ∧ U ⊆ V ∧ U.card*n ≤ S.card*a ∧ V.card*n ≤ S.card*b ∧
      (∀ G ⊆ S, is_ejr_cohesive_group A a 1 G → ∃ i ∈ G, 1 ≤ (A i ∩ U).card) ∧
      (∀ r, 1 ≤ r → r ≤ s → ∀ G ⊆ S, is_ejr_cohesive_group A b r G →
        (r ≤ 2 ∨ s-1 ≤ r ∨ Disjoint G Z) → ∃ i ∈ G, r ≤ (A i ∩ V).card) := by
  classical
  obtain ⟨d,hd,rfl⟩ : ∃ d, 1 ≤ d ∧ s = d+2 := ⟨s-2,by omega,by omega⟩
  rw [show d+2-1 = d+1 by omega] at lo
  let X := S \ Z
  have dis : Disjoint X Z := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have part : X.card + Z.card = S.card := card_sdiff_add_card_eq_card zs
  have union : S ⊆ X ∪ Z := by
    intro i hi
    by_cases hz : i ∈ Z
    · exact mem_union_right _ hz
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hz⟩)
  have jr : EJRInterval.due A a S X B := by
    intro G gs _ bad i hi
    exact mem_sdiff.mpr ⟨gs hi,fun h => (bad i hi).not_ge ((show 1 ≤ 2 by decide).trans (z2 i h))⟩
  have debt : EJRInterval.debt d A a b S X Z B ∅ :=
    ⟨z2,fun _ _ _ _ gs _ _ => gs.trans union,fun _ gs _ _ => Or.inl (gs.trans union)⟩
  obtain ⟨W,L,bw,wl,bl,cW,cL,ones,top,mid,low⟩ :=
    EJRInterval.settle A hn ha hd lo up S X Z B B ∅ dis (Subset.refl _) jr debt
  refine ⟨W,L,bw,wl,?_,?_,fun G gs co => EJRInterval.witness A (ones G gs co),?_⟩
  · rw [← part,add_mul]
    omega
  · have ab : a ≤ b := by rw [add_mul,one_mul] at lo; omega
    have full : Z.card*(b-a) + Z.card*a = Z.card*b := by
      rw [← mul_add,Nat.sub_add_cancel ab]
    have f : EJRInterval.fund (m := m) n ∅ = 0 := by simp [EJRInterval.fund]
    unfold EJRInterval.pool at cL
    rw [f,add_zero] at cL
    rw [← part,add_mul]
    omega
  · intro r hr hu G gs co ok
    apply EJRInterval.witness A
    by_cases t : r=d+2
    · subst r; exact top G gs co
    by_cases m' : r=d+1
    · subst r; exact mid G gs co
    intro bad
    have cut : G ⊆ S \ Z := by
      intro i hi
      refine mem_sdiff.mpr ⟨gs hi,?_⟩
      intro iz
      rcases ok with small|big|sep
      · exact (bad i hi).not_ge (small.trans ((z2 i iz).trans (EJRInterval.more A bl i)))
      · omega
      · exact disjoint_left.mp sep hi iz
    exact low r hr (by omega) G cut co bad
