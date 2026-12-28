import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainGridFilter

/-!
# balanced_chain_edit_transfer

Topic: combinatorics   Node: b5f6c91d3fcb

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the size gap in §7 of arXiv:2612.39219. Study the central even states on all balanced chains using biased independent signs.

Take independent site probabilities in [1/4,3/4] on n labels. Fix counts k,l on A and its complement with |A|≥n/4. Fix a list of allowed positive traces on W with i removed, where |W|≤n/8 and i lies in both A and W. Subject to those counts and the trace event, the joint mass with i negative is at most 3 times the sum of (1+512t) times the joint mass with i positive and 2 exp(−t²n), for 0<t≤1/256 and tn≥1.
-/

open Finset in
set_option maxHeartbeats 1200000 in
theorem balanced_chain_site_flow {n : ℕ} (p : Fin n → ℝ) (S : Finset (Fin n))
    (f : Fin n → Finset (Fin n) → ℝ) :
    let m := fun Z : Finset (Fin n) => ∏ i, if i ∈ Z then p i else 1-p i
    (∑ Z, m Z * ∑ i ∈ S, if i ∈ Z then 0 else p i * f i Z) =
      ∑ Z, m Z * ∑ i ∈ S, if i ∈ Z then (1-p i)*f i (Z.erase i) else 0 := by
  intro m
  let u (Z : Finset (Fin n)) (i : Fin n) := if i ∈ Z then p i else 1-p i
  have factor (Z : Finset (Fin n)) (i : Fin n) :
      m Z = (∏ j ∈ univ.erase i, u Z j) * u Z i :=
    (prod_erase_mul univ (u Z) (mem_univ i)).symm
  have swap (Z : Finset (Fin n)) (i : Fin n) (hi : i ∉ Z) :
      m Z * (p i * f i Z) =
        m (insert i Z) * ((1-p i) * f i ((insert i Z).erase i)) := by
    have same : (∏ j ∈ univ.erase i, u (insert i Z) j) =
        ∏ j ∈ univ.erase i, u Z j := by
      apply prod_congr rfl
      intro j hj
      simp [u, (mem_erase.mp hj).1]
    rw [erase_insert hi, factor Z i, factor (insert i Z) i, same,
      show u Z i = 1-p i by simp [u, hi],
      show u (insert i Z) i = p i by simp [u]]
    ring
  simp only [mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  let X := univ.filter (fun Z : Finset (Fin n) => i ∉ Z)
  let Y := univ.filter (fun Z : Finset (Fin n) => i ∈ Z)
  calc
    _ = ∑ Z ∈ X, m Z * (p i * f i Z) := by
      unfold X
      rw [sum_filter]
      apply sum_congr rfl
      intro Z _
      by_cases hi : i ∈ Z <;> simp [hi]
    _ = ∑ Z ∈ Y, m Z * ((1-p i) * f i (Z.erase i)) := by
      refine sum_bij (fun Z _ => insert i Z) ?_ ?_ ?_ ?_
      · intro Z _
        exact mem_filter.mpr ⟨mem_univ _, mem_insert_self _ _⟩
      · intro Z hZ W hW eq
        have e := congrArg (fun T : Finset (Fin n) => T.erase i) eq
        simpa only [erase_insert ((mem_filter.mp hZ).2),
          erase_insert ((mem_filter.mp hW).2)] using e
      · intro W hW
        exact ⟨W.erase i, mem_filter.mpr ⟨mem_univ _, notMem_erase _ _⟩,
          insert_erase (mem_filter.mp hW).2⟩
      · intro Z hZ
        exact swap Z i (mem_filter.mp hZ).2
    _ = _ := by
      unfold Y
      rw [sum_filter]
      apply sum_congr rfl
      intro Z _
      by_cases hi : i ∈ Z <;> simp [hi]

theorem balanced_chain_rate_gap {n a b t : ℝ} (np : 0 < n) (tp : 0 < t)
    (small : t ≤ 1/256) (low : n/32 ≤ a+b) (near : |b-a| ≤ 4*t*n) :
    0 < a ∧ b ≤ (1+512*t)*a := by
  have upper := (abs_le.mp near).2
  have bound := mul_le_mul_of_nonneg_right small np.le
  have ha : n/128 ≤ a := by linarith only [upper,bound,low]
  refine ⟨lt_of_lt_of_le (by positivity) ha,?_⟩
  linarith only [upper,mul_le_mul_of_nonneg_left ha tp.le]

open Finset in
theorem balanced_chain_site_rates {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 1/4 ≤ p i ∧ p i ≤ 3/4) (S : Finset (Fin n)) (Z : Finset (Fin n)) :
    let a := fun T : Finset (Fin n) => ∑ i ∈ S, if i ∈ T then 0 else p i
    let b := fun T : Finset (Fin n) => ∑ i ∈ S, if i ∈ T then 1-p i else 0
    (S.card:ℝ)/4 ≤ a Z + b Z ∧
      b Z - a Z = ((S ∩ Z).card:ℝ) - ∑ i ∈ S, p i ∧
      (∀ i, a Z ≤ a (Z.erase i)) ∧ (∀ i, b Z ≤ b (insert i Z)) := by
  intro a b
  refine ⟨?_,?_,?_,?_⟩
  · dsimp only [a,b]
    rw [← sum_add_distrib]
    have eq : (S.card:ℝ)/4 = ∑ _i ∈ S, (1/4:ℝ) := by
      rw [sum_const,nsmul_eq_mul]
      ring
    rw [eq]
    refine sum_le_sum ?_
    intro i _
    split_ifs <;> linarith only [(hp i).1,(hp i).2]
  · have hits : ((S ∩ Z).card:ℝ) = ∑ i ∈ S, if i ∈ Z then (1:ℝ) else 0 := by
      rw [← sum_filter,filter_mem_eq_inter]
      simp
    dsimp only [a,b]
    rw [hits,← sum_sub_distrib,← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro i _
    split_ifs <;> ring
  · intro i
    dsimp only [a]
    refine sum_le_sum ?_
    intro j _
    by_cases h : j ∈ Z
    · rw [if_pos h]
      split
      · exact le_rfl
      · linarith only [(hp j).1]
    · have he : j ∉ Z.erase i := fun hj => h (mem_erase.mp hj).2
      rw [if_neg h,if_neg he]
  · intro i
    dsimp only [b]
    refine sum_le_sum ?_
    intro j _
    by_cases h : j ∈ Z
    · rw [if_pos h,if_pos (mem_insert_of_mem h)]
    · rw [if_neg h]
      split
      · linarith only [(hp j).2]
      · exact le_rfl

open Finset in
set_option maxHeartbeats 4500000 in
theorem balanced_chain_toggle_mass {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 1/4 ≤ p i ∧ p i ≤ 3/4) (t : ℝ) (tp : 0 < t)
    (small : t ≤ 1/256) (large : 1 ≤ t*n) (S : Finset (Fin n)) (hs : n ≤ 8*S.card)
    (E E' : Finset (Finset (Fin n)))
    (arrow : ∀ Z : Finset (Fin n), ∀ i ∈ S, i ∉ Z → (Z ∈ E ↔ insert i Z ∈ E')) :
    let m := fun Z : Finset (Fin n) => ∏ i, if i ∈ Z then p i else 1-p i
    let u := 1+512*t
    let e := 2*Real.exp (-(t^2)*n)
    (∑ Z ∈ E, m Z) ≤ u * (∑ Z ∈ E', m Z) + e ∧
      (∑ Z ∈ E', m Z) ≤ u * (∑ Z ∈ E, m Z) + e := by
  classical
  intro m u e
  let a (Z : Finset (Fin n)) := ∑ i ∈ S, if i ∈ Z then 0 else p i
  let b (Z : Finset (Fin n)) := ∑ i ∈ S, if i ∈ Z then 1-p i else 0
  let x (Z : Finset (Fin n)) : ℝ := ((S ∩ Z).card:ℝ) - ∑ i ∈ S, p i
  let G (Z : Finset (Fin n)) := |x Z| ≤ 2*t*n
  have np : 0 < (n:ℝ) := pos_of_mul_pos_right (by linarith : 0 < t*n) tp.le
  have rates (Z) : (S.card:ℝ)/4 ≤ a Z + b Z ∧ b Z - a Z = x Z ∧
      (∀ i, a Z ≤ a (Z.erase i)) ∧ (∀ i, b Z ≤ b (insert i Z)) :=
    balanced_chain_site_rates p hp S Z
  have gap (Z) (hz : |x Z| ≤ 4*t*n) :
      (0 < a Z ∧ b Z ≤ u * a Z) ∧ (0 < b Z ∧ a Z ≤ u * b Z) := by
    have count : (n:ℝ) ≤ 8*S.card := by exact_mod_cast hs
    have low : (n:ℝ)/32 ≤ a Z + b Z := by linarith only [(rates Z).1,count]
    have eq := (rates Z).2.1
    exact ⟨balanced_chain_rate_gap np tp small low (by rwa [eq]),
      balanced_chain_rate_gap np tp small (low.trans_eq (add_comm _ _))
        (by rwa [abs_sub_comm,eq])⟩
  have near (Z) (hz : G Z) : |x Z| ≤ 4*t*n := by
    unfold G at hz
    linarith only [hz,large]
  have step (Z : Finset (Fin n)) (i) (hi : i ∈ S) (h : i ∉ Z) :
      x (insert i Z) = x Z + 1 := by
    have eq : S ∩ insert i Z = insert i (S ∩ Z) := by
      ext j
      simp only [mem_inter,mem_insert]
      by_cases hj : j = i
      · subst j; simp [hi]
      simp [hj]
    unfold x
    rw [eq,card_insert_of_notMem (by simp [h]),Nat.cast_add,Nat.cast_one]
    ring
  have pn (i) : 0 ≤ p i ∧ p i ≤ 1 := by constructor <;> linarith only [(hp i).1,(hp i).2]
  have mn (Z) : 0 ≤ m Z := by
    refine prod_nonneg ?_
    intro i _
    split
    · exact (pn i).1
    exact sub_nonneg.mpr (pn i).2
  have discard (U : Finset (Finset (Fin n))) :
      (∑ Z ∈ U, m Z) ≤ (∑ Z ∈ U.filter G, m Z) + e := by
    have tail : (∑ Z ∈ univ.filter (fun Z => 2*t*n ≤ |x Z|), m Z) ≤ e :=
      balanced_chain_grid_tail p pn S t tp (by linarith)
    have eq := sum_filter_add_sum_filter_not U G m
    exact eq.ge.trans (add_le_add le_rfl ((sum_le_sum_of_subset_of_nonneg
      (fun Z hz => mem_filter.mpr ⟨mem_univ _, (le_of_not_ge (mem_filter.mp hz).2)⟩)
      (fun Z _ _ => mn Z)).trans tail))
  have forward (Z : Finset (Fin n)) (i) (hi : i ∈ S) (h : i ∉ Z) (gz : G Z) :
      |x (insert i Z)| ≤ 4*t*n := by
    have bb := abs_le.mp gz
    rw [step Z i hi h,abs_le]
    constructor <;> linarith only [bb.1,bb.2,large]
  have backward (Z : Finset (Fin n)) (i) (hi : i ∈ S) (h : i ∉ Z) (gz : G (insert i Z)) :
      |x Z| ≤ 4*t*n := by
    have bb := abs_le.mp gz
    rw [step Z i hi h] at bb
    rw [abs_le]
    constructor <;> linarith only [bb.1,bb.2,large]
  have un : 0 ≤ u := by unfold u; positivity
  constructor
  · let U := E.filter G
    let f (Z) := if Z ∈ U then (a Z)⁻¹ else 0
    have start (Z : Finset (Fin n)) :
        (if Z ∈ U then m Z else 0) =
          m Z * ∑ i ∈ S, if i ∈ Z then 0 else p i * f Z := by
      have factor : (∑ i ∈ S, if i ∈ Z then 0 else p i * f Z) = a Z * f Z := by
        unfold a
        rw [sum_mul]
        exact sum_congr rfl fun i _ => by split <;> simp
      rw [factor]
      by_cases hz : Z ∈ U
      · have ap := (gap Z (near Z (mem_filter.mp hz).2)).1.1
        simp [f,hz,ap.ne']
      simp [f,hz]
    have finish (Z : Finset (Fin n)) :
        (∑ i ∈ S, if i ∈ Z then (1-p i)*f (Z.erase i) else 0) ≤
          if Z ∈ E' then u else 0 := by
      by_cases act : ∃ i ∈ S, i ∈ Z ∧ Z.erase i ∈ U
      · obtain ⟨i,hi,iz,hu⟩ := act
        obtain ⟨he,hg⟩ := mem_filter.mp hu
        have inE := (arrow (Z.erase i) i hi (notMem_erase _ _)).mp he
        have close := forward (Z.erase i) i hi (notMem_erase _ _) hg
        rw [insert_erase iz] at inE close
        obtain ⟨ap,ba⟩ := (gap Z close).1
        rw [if_pos inE]
        calc
          _ ≤ ∑ i ∈ S, (if i ∈ Z then 1-p i else 0) * (a Z)⁻¹ := by
            refine sum_le_sum ?_
            intro j _
            by_cases hj : j ∈ Z
            · rw [if_pos hj,if_pos hj]
              apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (pn j).2)
              unfold f
              split
              · simpa only [one_div] using one_div_le_one_div_of_le ap ((rates Z).2.2.1 j)
              exact inv_nonneg.mpr ap.le
            simp [hj]
          _ ≤ u := by
            rw [← sum_mul,← div_eq_mul_inv]
            exact (div_le_iff₀ ap).mpr ba
      push Not at act
      rw [sum_eq_zero]
      · split <;> first | exact un | exact le_rfl
      intro i hi
      by_cases h : i ∈ Z
      · simp [h,f,act i hi h]
      simp [h]
    refine (discard E).trans (add_le_add ?_ le_rfl)
    change ∑ Z ∈ U, m Z ≤ _
    calc
      _ = ∑ Z, m Z * ∑ i ∈ S, if i ∈ Z then 0 else p i * f Z := by
        simp_rw [← start]
        rw [← sum_filter,filter_mem_eq_inter,univ_inter]
      _ = ∑ Z, m Z * ∑ i ∈ S, if i ∈ Z then (1-p i)*f (Z.erase i) else 0 :=
        balanced_chain_site_flow p S (fun _ Z => f Z)
      _ ≤ ∑ Z, m Z * (if Z ∈ E' then u else 0) :=
        sum_le_sum fun Z _ => mul_le_mul_of_nonneg_left (finish Z) (mn Z)
      _ = _ := by
        simp only [mul_ite,mul_zero]
        rw [← sum_filter,filter_mem_eq_inter,univ_inter,← sum_mul,mul_comm]
  · let U := E'.filter G
    let f (Z) := if Z ∈ U then (b Z)⁻¹ else 0
    have start (Z : Finset (Fin n)) :
        (if Z ∈ U then m Z else 0) =
          m Z * ∑ i ∈ S, if i ∈ Z then (1-p i)*f (insert i (Z.erase i)) else 0 := by
      have factor : (∑ i ∈ S, if i ∈ Z then (1-p i)*f (insert i (Z.erase i)) else 0) =
          b Z * f Z := by
        unfold b
        rw [sum_mul]
        refine sum_congr rfl ?_
        intro i _
        by_cases hi : i ∈ Z
        · simp [hi,insert_erase hi]
        simp [hi]
      rw [factor]
      by_cases hz : Z ∈ U
      · have bp := (gap Z (near Z (mem_filter.mp hz).2)).2.1
        simp [f,hz,bp.ne']
      simp [f,hz]
    have finish (Z : Finset (Fin n)) :
        (∑ i ∈ S, if i ∈ Z then 0 else p i*f (insert i Z)) ≤
          if Z ∈ E then u else 0 := by
      by_cases act : ∃ i ∈ S, i ∉ Z ∧ insert i Z ∈ U
      · obtain ⟨i,hi,iz,hu⟩ := act
        obtain ⟨he,hg⟩ := mem_filter.mp hu
        have inE := (arrow Z i hi iz).mpr he
        obtain ⟨bp,ab⟩ := (gap Z (backward Z i hi iz hg)).2
        rw [if_pos inE]
        calc
          _ ≤ ∑ i ∈ S, (if i ∈ Z then 0 else p i) * (b Z)⁻¹ := by
            refine sum_le_sum ?_
            intro j _
            by_cases hj : j ∈ Z
            · simp [hj]
            rw [if_neg hj,if_neg hj]
            apply mul_le_mul_of_nonneg_left _ (pn j).1
            unfold f
            split
            · simpa only [one_div] using one_div_le_one_div_of_le bp ((rates Z).2.2.2 j)
            exact inv_nonneg.mpr bp.le
          _ ≤ u := by
            rw [← sum_mul,← div_eq_mul_inv]
            exact (div_le_iff₀ bp).mpr ab
      push Not at act
      rw [sum_eq_zero]
      · split <;> first | exact un | exact le_rfl
      intro i hi
      by_cases h : i ∈ Z
      · simp [h]
      simp [h,f,act i hi h]
    refine (discard E').trans (add_le_add ?_ le_rfl)
    change ∑ Z ∈ U, m Z ≤ _
    calc
      _ = ∑ Z, m Z * ∑ i ∈ S, if i ∈ Z then (1-p i)*f (insert i (Z.erase i)) else 0 := by
        simp_rw [← start]
        rw [← sum_filter,filter_mem_eq_inter,univ_inter]
      _ = ∑ Z, m Z * ∑ i ∈ S, if i ∈ Z then 0 else p i*f (insert i Z) :=
        (balanced_chain_site_flow p S (fun i Z => f (insert i Z))).symm
      _ ≤ ∑ Z, m Z * (if Z ∈ E then u else 0) :=
        sum_le_sum fun Z _ => mul_le_mul_of_nonneg_left (finish Z) (mn Z)
      _ = _ := by
        simp only [mul_ite,mul_zero]
        rw [← sum_filter,filter_mem_eq_inter,univ_inter,← sum_mul,mul_comm]

open Finset in
set_option maxHeartbeats 1200000 in
theorem balanced_chain_level_shift {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 1/4 ≤ p i ∧ p i ≤ 3/4) (t : ℝ)
    (tp : 0 < t) (small : t ≤ 1/256) (large : 1 ≤ t*n)
    (A W : Finset (Fin n)) (hA : n ≤ 4*A.card) (hC : n ≤ 4*(Aᶜ).card)
    (hW : W.card*8 ≤ n) (L : Finset (Finset (Fin n))) (k l : ℕ) :
    let m := fun Z : Finset (Fin n) => ∏ i, if i ∈ Z then p i else 1-p i
    let u := 1+512*t
    let e := 2*Real.exp (-(t^2)*n)
    let E := fun a b : ℕ => univ.filter (fun Z : Finset (Fin n) =>
      Z ∩ W ∈ L ∧ (A ∩ Z).card = a ∧ (Aᶜ ∩ Z).card = b)
    (∑ Z ∈ E k (l+1), m Z) ≤ u^2 * (∑ Z ∈ E (k+1) l, m Z) + (1+u)*e ∧
    (∑ Z ∈ E (k+1) l, m Z) ≤ u^2 * (∑ Z ∈ E k (l+1), m Z) + (1+u)*e := by
  intro m u e E
  have room (X : Finset (Fin n)) (hx : n ≤ 4*X.card) :
      n ≤ 8*(X \ W).card := by
    have hxw : X.card ≤ (X \ W).card + W.card := card_le_card_sdiff_add_card
    omega
  have same (X Z : Finset (Fin n)) (i : Fin n) (hi : i ∉ X) :
      X ∩ insert i Z = X ∩ Z := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [hi]
    · simp [hj]
  have obs (Z : Finset (Fin n)) (i : Fin n) (hi : i ∉ W) :
      insert i Z ∩ W = Z ∩ W := by
    rw [inter_comm (insert i Z) W, same W Z i hi, inter_comm W Z]
  have grow (X Z : Finset (Fin n)) (i : Fin n) (hi : i ∈ X) (hz : i ∉ Z) :
      (X ∩ insert i Z).card = (X ∩ Z).card + 1 := by
    have eq : X ∩ insert i Z = insert i (X ∩ Z) := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [hi]
      · simp [hj]
    rw [eq, card_insert_of_notMem (show i ∉ X ∩ Z from fun h => hz (mem_inter.mp h).2)]
  have left : ∀ Z : Finset (Fin n), ∀ i ∈ A \ W, i ∉ Z →
      (Z ∈ E k (l+1) ↔ insert i Z ∈ E (k+1) (l+1)) := by
    intro Z i hi hz
    obtain ⟨ha,hw⟩ := mem_sdiff.mp hi
    have hc : i ∉ Aᶜ := fun h => (mem_compl.mp h) ha
    simp only [E, mem_filter, mem_univ, true_and, obs Z i hw,
      grow A Z i ha hz, same Aᶜ Z i hc, Nat.add_right_cancel_iff]
  have right : ∀ Z : Finset (Fin n), ∀ i ∈ Aᶜ \ W, i ∉ Z →
      (Z ∈ E (k+1) l ↔ insert i Z ∈ E (k+1) (l+1)) := by
    intro Z i hi hz
    obtain ⟨hc,hw⟩ := mem_sdiff.mp hi
    have ha : i ∉ A := mem_compl.mp hc
    simp only [E, mem_filter, mem_univ, true_and, obs Z i hw,
      same A Z i ha, grow Aᶜ Z i hc hz, Nat.add_right_cancel_iff]
  have x := balanced_chain_toggle_mass p hp t tp small large (A \ W) (room A hA)
    (E k (l+1)) (E (k+1) (l+1)) left
  have y := balanced_chain_toggle_mass p hp t tp small large (Aᶜ \ W) (room Aᶜ hC)
    (E (k+1) l) (E (k+1) (l+1)) right
  have hu : 0 ≤ u := by unfold u; positivity
  have chain (a b c : ℝ) (ab : a ≤ u*b + e) (bc : b ≤ u*c + e) :
      a ≤ u^2*c + (1+u)*e := by
    calc
      a ≤ u*b + e := ab
      _ ≤ u*(u*c + e) + e := add_le_add (mul_le_mul_of_nonneg_left bc hu) (le_refl e)
      _ = u^2*c + (1+u)*e := by ring
  exact ⟨chain _ _ _ x.1 y.2, chain _ _ _ y.1 x.2⟩

open Finset in
set_option maxHeartbeats 1500000 in
theorem balanced_chain_forced_site {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 1/4 ≤ p i ∧ p i ≤ 3/4) (i : Fin n)
    (E T : Finset (Finset (Fin n))) (absent : ∀ Z ∈ E, i ∉ Z)
    (incl : ∀ Z ∈ E, insert i Z ∈ T) :
    let m := fun Z : Finset (Fin n) => ∏ j, if j ∈ Z then p j else 1-p j
    (∑ Z ∈ E, m Z) ≤ 3 * (∑ Z ∈ T, m Z) := by
  intro m
  have mn (Z) : 0 ≤ m Z := by
    refine prod_nonneg ?_
    intro j _
    split <;> linarith only [(hp j).1,(hp j).2]
  have point (Z) (hz : Z ∈ E) : m Z ≤ 3 * m (insert i Z) := by
    let v (W : Finset (Fin n)) (j : Fin n) := if j ∈ W then p j else 1-p j
    have defm (W : Finset (Fin n)) :
        m W = (∏ j ∈ univ.erase i, v W j) * v W i :=
      (prod_erase_mul univ (v W) (mem_univ _)).symm
    have same : (∏ j ∈ univ.erase i, v (insert i Z) j) =
        ∏ j ∈ univ.erase i, v Z j := by
      refine prod_congr rfl ?_
      intro j hj
      simp [v,(mem_erase.mp hj).1]
    rw [defm Z,defm (insert i Z),same,mul_left_comm (3:ℝ)]
    apply mul_le_mul_of_nonneg_left
    · rw [show v Z i = 1-p i from if_neg (absent Z hz),
          show v (insert i Z) i = p i from if_pos (mem_insert_self _ _)]
      linarith only [(hp i).1]
    apply prod_nonneg
    intro j _
    unfold v
    split <;> linarith only [(hp j).1,(hp j).2]
  have inject : Set.InjOn (fun Z => insert i Z) (↑E : Set (Finset (Fin n))) := by
    intro Z hz X hx eq
    have e := congrArg (fun W : Finset (Fin n) => W.erase i) eq
    simpa only [erase_insert (absent Z hz),erase_insert (absent X hx)] using e
  have sub : E.image (fun Z => insert i Z) ⊆ T := by
    intro Z hz
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hz
    exact incl X hx
  calc
    _ ≤ ∑ Z ∈ E, 3*m (insert i Z) := sum_le_sum point
    _ = 3*(∑ Z ∈ E.image (fun Z => insert i Z), m Z) := by rw [sum_image inject,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg sub (fun Z _ _ => mn Z)) (by norm_num)

open Finset in
set_option maxHeartbeats 1800000 in
theorem balanced_chain_edit_transfer {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 1/4 ≤ p i ∧ p i ≤ 3/4) (t : ℝ)
    (tp : 0 < t) (small : t ≤ 1/256) (large : 1 ≤ t*n)
    (A W : Finset (Fin n)) (hA : n ≤ 4*A.card) (hW : W.card*8 ≤ n)
    (i : Fin n) (ha : i ∈ A) (hw : i ∈ W) (L : Finset (Finset (Fin n))) (k l : ℕ) :
    let m := fun Z : Finset (Fin n) => ∏ j, if j ∈ Z then p j else 1-p j
    let E := univ.filter (fun Z : Finset (Fin n) =>
      i ∉ Z ∧ (Z ∩ W).erase i ∈ L ∧ (A ∩ Z).card = k ∧ (Aᶜ ∩ Z).card = l)
    let F := univ.filter (fun Z : Finset (Fin n) =>
      i ∈ Z ∧ (Z ∩ W).erase i ∈ L ∧ (A ∩ Z).card = k ∧ (Aᶜ ∩ Z).card = l)
    (∑ Z ∈ E, m Z) ≤
      3 * ((1+512*t) * (∑ Z ∈ F, m Z) + 2*Real.exp (-(t^2)*n)) := by
  intro m E F
  let T := univ.filter (fun Z : Finset (Fin n) =>
      i ∈ Z ∧ (Z ∩ W).erase i ∈ L ∧ (A ∩ Z).card = k+1 ∧ (Aᶜ ∩ Z).card = l)
  have room : n ≤ 8*(A \ W).card := by
    have : A.card ≤ (A \ W).card + W.card := card_le_card_sdiff_add_card
    omega
  have step (Z : Finset (Fin n)) (j) (hj : j ∈ A) (hz : j ∉ Z) :
      (A ∩ insert j Z).card = (A ∩ Z).card + 1 ∧ Aᶜ ∩ insert j Z = Aᶜ ∩ Z := by
    have grow : A ∩ insert j Z = insert j (A ∩ Z) := by
      ext r
      by_cases h : r = j
      · subst r; simp [hj]
      simp [h]
    constructor
    · rw [grow,card_insert_of_notMem (by simp [hz])]
    ext r
    by_cases h : r = j
    · subst r; simp [hj]
    simp [h]
  have incl (Z) (hz : Z ∈ E) : insert i Z ∈ T := by
    obtain ⟨neg,pat,ka,lc⟩ := (mem_filter.mp hz).2
    have eq : (insert i Z ∩ W).erase i = (Z ∩ W).erase i := by
      ext j
      by_cases h : j = i <;> simp [h]
    obtain ⟨grow,same⟩ := step Z i ha neg
    exact mem_filter.mpr ⟨mem_univ _,mem_insert_self _ _,eq.symm ▸ pat,
      grow.trans (congrArg (· + 1) ka),by rw [same,lc]⟩
  have arrow : ∀ Z : Finset (Fin n), ∀ j ∈ A \ W, j ∉ Z →
      (Z ∈ F ↔ insert j Z ∈ T) := by
    intro Z j hj hz
    obtain ⟨ja,jw⟩ := mem_sdiff.mp hj
    have ne : i ≠ j := fun eq => jw (eq ▸ hw)
    have obs : insert j Z ∩ W = Z ∩ W := by
      ext r
      by_cases h : r = j
      · subst r; simp [jw]
      simp [h]
    obtain ⟨grow,same⟩ := step Z j ja hz
    simp only [F,T,mem_filter,mem_univ,true_and,mem_insert,ne,false_or,obs,grow,same,Nat.add_right_cancel_iff]
  exact (balanced_chain_forced_site p hp i E T (fun Z hz => (mem_filter.mp hz).2.1) incl).trans
    (mul_le_mul_of_nonneg_left (balanced_chain_toggle_mass p hp t tp small large
      (A \ W) room F T arrow).2 (by norm_num))
