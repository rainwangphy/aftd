import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassSpanning
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cycle_power_dyadic_neighbourhood_compress_three

Topic: combinatorics   Node: d3aba1b4ca99

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Compression step of cycle_power_dyadic_optimal_count_no_middle_island_of_dyadic_neighbourhood.

Let j ≥ 1. In a tight, exactly dyadically covered, fully covered integer Boolean class model x at exponent j+3 (D = 2^(j+3), g = 2^j; x r a says that the class rooted at r contains offset a) with exactly j+4 classes through every vertex, suppose that every root r with |r - p| ≤ 7g has the canonical 2-adic shape (two end blocks [0, 2^v) ∪ [D - 2^v, D) when r - p has 2-adic valuation v < j; a union of whole g-blocks when g divides r - p). Then y(q, b) = x(p + g·q, g·b) is a local model at exponent 3: the classes y q with |q| ≤ 7 are tight at exponent 3; for -1 ≤ v ≤ 5 every rank i < 3 (distance 8 - 2^i) is covered exactly once at v; for v ≤ 5 and 1 ≤ v + d every distance d in [1, 8) is covered at v; and for 1 ≤ v ≤ 5 exactly 4 classes of y contain v.
-/

theorem cpc_sum_mul (f : ℕ → ℕ) (G : ℕ) : ∀ n : ℕ, (Finset.range (G*n)).sum f =
    (Finset.range n).sum (fun b => (Finset.range G).sum (fun u => f (G*b+u)))
  | 0 => by simp
  | n+1 => by rw [Nat.mul_succ, Finset.sum_range_add, cpc_sum_mul f G n, Finset.sum_range_succ]

theorem cpc_val (j G : ℕ) (hG : G = 2^j) (a : ℕ) (ha0 : 0 < a) (haG : ¬ G ∣ a) :
    ∃ w < j, ∃ s : ℕ, a = 2^w * (2*s+1) := by
  obtain ⟨w, t, ⟨s, hs⟩, hat⟩ := Nat.exists_eq_two_pow_mul_odd (n := a) (by omega)
  refine ⟨w, ?_, s, by rw [hat, hs]⟩
  by_contra h
  push_neg at h
  apply haG
  rw [hG, hat]
  exact Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 h) t

theorem cpc_mod (j G w s : ℕ) (hG : G = 2^j) (hw : w < j) (c : ℤ) :
    ((G:ℤ)*c - ((2^w*(2*s+1) : ℕ) : ℤ)) % 2^(w+1) = 2^w := by
  have hGs : (G:ℤ) = 2^(w+1) * 2^(j-w-1) := by
    rw [hG, ← pow_add]; push_cast; congr 1; omega
  have key : (G:ℤ)*c - ((2^w*(2*s+1) : ℕ) : ℤ) = 2^w + 2^(w+1) * (2^(j-w-1)*c - s - 1) := by
    rw [hGs]; push_cast; ring
  rw [key, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))

theorem cpc_mod_add (j G w : ℕ) (hG : G = 2^j) (hw : w < j) (c : ℤ) :
    ((G:ℤ)*c + 2^w) % 2^(w+1) = 2^w := by
  have hGs : (G:ℤ) = 2^(w+1) * 2^(j-w-1) := by
    rw [hG, ← pow_add]; push_cast; congr 1; omega
  rw [hGs, add_comm, mul_assoc, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))

theorem cpc_geom (j : ℕ) (hj : 1 ≤ j) :
    (Finset.range j).sum (fun i => if i = 0 then 0 else 2^i) + 2 = 2^j := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_range_succ, if_neg (by omega), pow_succ]
    omega

theorem cycle_power_dyadic_neighbourhood_compress_three (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true)
    (hcount : ∀ v : ℤ, (Finset.range (2^(j+3))).sum (fun a =>
      (x (v-(a : ℤ)) a).toNat) = (j+3)+1)
    (p : ℤ)
    (hend : (∀ v < j, ∀ r : ℤ, p - 7*2^j ≤ r → r ≤ p + 7*2^j → (r - p) % 2^(v+1) = 2^v →
        ∀ a < 2^(j+3), x r a = (decide (a < 2^v) || decide (2^(j+3) - 2^v ≤ a))))
    (hblock : (∀ r : ℤ, p - 7*2^j ≤ r → r ≤ p + 7*2^j → (r - p) % 2^j = 0 →
        ∀ a < 2^(j+3), x r a = x r (2^j * (a / 2^j))))
    (y : ℤ → ℕ → Bool) (hy : ∀ q b, y q b = x (p + 2^j * q) (2^j * b)) :
    (∀ q : ℤ, -7 ≤ q → q ≤ 7 → cycle_power_dyadic_class_weight 3 (y q) =
        (Finset.range 8).sum (fun a => (y q a).toNat)) ∧
      (∀ i < 3, ∀ v : ℤ, -1 ≤ v → v ≤ 5 → (Finset.range (2^i)).sum (fun a =>
        (y (v-(a : ℤ)) a && y (v-(a : ℤ)) (a+8-2^i)).toNat) = 1) ∧
      (∀ d : ℕ, 1 ≤ d → d < 8 → ∀ v : ℤ, 1 ≤ v + d → v ≤ 5 →
        ∃ a : ℕ, a < 8-d ∧ y (v-(a : ℤ)) a = true ∧ y (v-(a : ℤ)) (a+d) = true) ∧
      (∀ v : ℤ, 1 ≤ v → v ≤ 5 →
        (Finset.range 8).sum (fun a => (y (v-(a : ℤ)) a).toNat) = 4) := by
  obtain ⟨G, hG⟩ : ∃ G : ℕ, G = 2^j := ⟨_, rfl⟩
  have hGpos : 0 < G := by rw [hG]; positivity
  have hG2 : 2 ≤ G := by
    rw [hG]; calc 2 = 2^1 := by norm_num
      _ ≤ 2^j := Nat.pow_le_pow_right (by norm_num) hj
  have hD : (2:ℕ)^(j+3) = 8*G := by rw [hG, pow_add]; norm_num; ring
  have hGz : ((2:ℤ))^j = (G:ℤ) := by rw [hG]; push_cast; rfl
  have hend' : ∀ w < j, ∀ r : ℤ, p - 7*G ≤ r → r ≤ p + 7*G → (r - p) % 2^(w+1) = 2^w →
      ∀ a < 8*G, x r a = (decide (a < 2^w) || decide (8*G - 2^w ≤ a)) := by
    intro w hw r h1 h2 h3 a ha
    have := hend w hw r (by rw [hGz]; exact h1) (by rw [hGz]; exact h2) h3 a (by rw [hD]; exact ha)
    rwa [hD] at this
  have hblock' : ∀ r : ℤ, p - 7*G ≤ r → r ≤ p + 7*G → (r - p) % G = 0 →
      ∀ a < 8*G, x r a = x r (G * (a / G)) := by
    intro r h1 h2 h3 a ha
    have := hblock r (by rw [hGz]; exact h1) (by rw [hGz]; exact h2) (by rw [hGz]; exact h3) a
      (by rw [hD]; exact ha)
    rwa [← hG] at this
  have hy' : ∀ q b, y q b = x (p + (G:ℤ) * q) (G * b) := by
    intro q b; rw [hy, hGz, hG]
  -- key fact: a non-multiple offset a of a root at offset -a from a multiple of G
  have KX : ∀ (c : ℤ) (a : ℕ), 0 < a → ¬ G ∣ a → a < 8*G →
      p - 7*G ≤ p + G*c - a → p + G*c - a ≤ p + 7*G →
      ∃ w < j, 2^w ≤ a ∧ 2^(w+1) ≤ G ∧ x (p + G*c - a) a = decide (8*G - 2^w ≤ a) ∧
        ∃ s : ℕ, a = 2^w * (2*s+1) := by
    intro c a ha0 haG haD h1 h2
    obtain ⟨w, hw, s, rfl⟩ := cpc_val j G hG a ha0 haG
    have hmod := cpc_mod j G w s hG hw c
    have hx := hend' w hw (p + G*c - ((2^w*(2*s+1) : ℕ) : ℤ)) h1 h2
      (by rw [show p + G*c - ((2^w*(2*s+1) : ℕ) : ℤ) - p = (G:ℤ)*c - ((2^w*(2*s+1) : ℕ) : ℤ) by ring]
          exact hmod) _ haD
    have hle : 2^w ≤ 2^w*(2*s+1) := Nat.le_mul_of_pos_right _ (by omega)
    refine ⟨w, hw, hle, ?_, ?_, s, rfl⟩
    · rw [hG]; exact Nat.pow_le_pow_right (by norm_num) hw
    · rw [hx]; simp only [Bool.or_eq_right_iff_imp]
      intro h; simp at h <;> omega
  have KX0 : ∀ (c : ℤ) (a : ℕ), ¬ G ∣ a → a + G ≤ 8*G →
      p - 7*G ≤ p + G*c - a → p + G*c - a ≤ p + 7*G → x (p + G*c - a) a = false := by
    intro c a haG haD h1 h2
    have ha0 : 0 < a := by rcases Nat.eq_zero_or_pos a with h | h
                           · subst h; exact absurd (dvd_zero G) haG
                           · exact h
    obtain ⟨w, hw, h2w, hwG, hx, -⟩ := KX c a ha0 haG (by omega) h1 h2
    rw [hx]; simp only [decide_eq_false_iff_not, not_le]
    have : 2^w < 2^(w+1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- tightness
    intro q hq1 hq2
    set r : ℤ := p + (G:ℤ)*q with hr
    have hq1' : -(7*(G:ℤ)) ≤ (G:ℤ)*q := by nlinarith
    have hq2' : (G:ℤ)*q ≤ 7*G := by nlinarith
    have hr1 : p - 7*G ≤ r := by rw [hr]; linarith
    have hr2 : r ≤ p + 7*G := by rw [hr]; linarith
    have hrm : (r - p) % G = 0 := by rw [hr]; simp
    have hbl : ∀ b < 8, ∀ u < G, x r (G*b+u) = y q b := by
      intro b hb u hu
      rw [hblock' r hr1 hr2 hrm (G*b+u) (by nlinarith), hy']
      congr 2
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hGpos, Nat.div_eq_of_lt hu, Nat.zero_add]
    have hE0 := hexact 0 (by omega) r
    rw [hD] at hE0
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, sub_zero, Nat.zero_add] at hE0
    have h07 : (x r 0 && x r (8*G - 1)) = true := by
      revert hE0; generalize x r 0 = c0; generalize x r (8*G - 1) = c7; revert c0 c7; decide
    have he0 : x r 0 = true := by
      revert h07; generalize x r 0 = c0; generalize x r (8*G - 1) = c7; revert c0 c7; decide
    have he7 : x r (8*G - 1) = true := by
      revert h07; generalize x r 0 = c0; generalize x r (8*G - 1) = c7; revert c0 c7; decide
    have hy0 : y q 0 = true := by rw [← hbl 0 (by norm_num) 0 hGpos]; simpa using he0
    have hy7 : y q 7 = true := by
      rw [← hbl 7 (by norm_num) (G-1) (by omega)]
      rw [show G*7 + (G-1) = 8*G - 1 by omega]; exact he7
    have hT := htight r
    rw [hD, show 8*G = G*8 by ring, cpc_sum_mul] at hT
    unfold cycle_power_dyadic_class_weight at hT
    rw [show j + 3 = j + 3 from rfl, Finset.sum_range_add] at hT
    -- low ranks
    have hlow : (Finset.range j).sum (fun i => if i = 0 then 0 else
        (Finset.range (2^i)).sum (fun a => (x r a && x r (a + 2^(j+3) - 2^i)).toNat)) =
        (Finset.range j).sum (fun i => if i = 0 then 0 else 2^i) := by
      apply Finset.sum_congr rfl
      intro i hi; rw [Finset.mem_range] at hi
      split_ifs with h0
      · rfl
      · have hiG : 2^i < G := by rw [hG]; exact Nat.pow_lt_pow_right (by norm_num) hi
        rw [Finset.sum_congr rfl (g := fun _ => 1)]
        · simp
        intro a ha; rw [Finset.mem_range] at ha
        have h1 : x r a = true := by
          rw [show a = G*0 + a by ring, hbl 0 (by norm_num) a (by omega), hy0]
        have h2 : x r (a + 2^(j+3) - 2^i) = true := by
          rw [hD, show a + 8*G - 2^i = G*7 + (G - 2^i + a) by omega,
            hbl 7 (by norm_num) _ (by omega), hy7]
        rw [h1, h2]; rfl
    have hhigh : ∀ i < 3, (Finset.range (2^(j+i))).sum (fun a => (x r a && x r (a + 2^(j+3) - 2^(j+i))).toNat) =
        G * (Finset.range (2^i)).sum (fun b => (y q b && y q (b + 8 - 2^i)).toNat) := by
      intro i hi
      have h2i : 2^i ≤ 4 := by
        calc 2^i ≤ 2^2 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 4 := by norm_num
      rw [show (2:ℕ)^(j+i) = G * 2^i by rw [hG, pow_add], cpc_sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb; rw [Finset.mem_range] at hb
      rw [Finset.sum_congr rfl (g := fun _ => (y q b && y q (b + 8 - 2^i)).toNat)]
      · simp
      intro u hu; rw [Finset.mem_range] at hu
      obtain ⟨c, hc⟩ : ∃ c, 2^i + c = 8 := ⟨8 - 2^i, by omega⟩
      have e1 : G*b + u + 2^(j+3) - G*2^i = G*(b + 8 - 2^i) + u := by
        have : 8*G = G*2^i + G*c := by rw [← hc]; ring
        rw [hD, this, show b + 8 - 2^i = b + c by omega, mul_add]
        omega
      rw [e1, hbl b (by omega) u hu, hbl (b + 8 - 2^i) (by omega) u hu]
    rw [hlow, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hT
    rw [show j + 0 = j from rfl] at hT
    have e0 := hhigh 0 (by norm_num)
    have e1 := hhigh 1 (by norm_num)
    have e2 := hhigh 2 (by norm_num)
    simp only [Nat.add_zero] at e0
    rw [e0, e1, e2] at hT
    have hsz : (Finset.range 8).sum (fun b => (Finset.range G).sum (fun u => (x r (G*b+u)).toNat)) =
        G * (Finset.range 8).sum (fun b => (y q b).toNat) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb; rw [Finset.mem_range] at hb
      rw [Finset.sum_congr rfl (g := fun _ => (y q b).toNat)]
      · simp
      intro u hu; rw [Finset.mem_range] at hu; rw [hbl b hb u hu]
    rw [hsz, hD] at hT
    have hg := cpc_geom j hj
    rw [← hG] at hg
    rw [h07] at hT
    have hS0 : (Finset.range (2^0)).sum (fun b => (y q b && y q (b + 8 - 2^0)).toNat) = 1 := by
      simp [hy0, hy7]
    rw [hS0, Bool.toNat_true] at hT
    have hmain : G * (2 + (Finset.range (2^1)).sum (fun b => (y q b && y q (b + 8 - 2^1)).toNat) +
        (Finset.range (2^2)).sum (fun b => (y q b && y q (b + 8 - 2^2)).toNat)) =
        G * (Finset.range 8).sum (fun b => (y q b).toNat) := by
      rw [mul_add, mul_add]; omega
    have hfin := Nat.eq_of_mul_eq_mul_left hGpos hmain
    rw [← hfin]
    unfold cycle_power_dyadic_class_weight
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, if_pos rfl,
      if_neg one_ne_zero, if_neg two_ne_zero, show (2:ℕ)^3 = 8 from rfl, show (8:ℕ) - 1 = 7 from rfl,
      hy0, hy7]
    simp only [Bool.and_self, Bool.toNat_true]
    omega
  · -- exactness
    intro i hi v hv1 hv2
    have hE := hexact (i+j) (by omega) (p + (G:ℤ)*v)
    have h2i : 2^i ≤ 4 := by
      calc 2^i ≤ 2^2 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 4 := by norm_num
    rw [show (2:ℕ)^(i+j) = G * 2^i by rw [hG, pow_add, mul_comm], hD, cpc_sum_mul] at hE
    rw [← hE]
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.mem_range] at hb
    have hbG : G*b + G ≤ 4*G := by nlinarith
    have hv1' : -(G:ℤ) ≤ (G:ℤ)*v := by nlinarith
    have hv2' : (G:ℤ)*v ≤ 5*G := by nlinarith
    rw [Finset.sum_eq_single 0]
    · obtain ⟨c, hc⟩ : ∃ c, 2^i + c = 8 := ⟨8 - 2^i, by omega⟩
      have e1 : G*b + 0 + 8*G - G*2^i = G*(b + 8 - 2^i) := by
        have : 8*G = G*2^i + G*c := by rw [← hc]; ring
        rw [this, show b + 8 - 2^i = b + c by omega, Nat.add_zero, mul_add]
        omega
      rw [hy', hy', e1]
      congr 2 <;> push_cast <;> ring
    · intro u hu hu0
      rw [Finset.mem_range] at hu
      have hnd : ¬ G ∣ G*b + u := by
        intro h; have := (Nat.dvd_add_right (Dvd.intro b rfl)).mp h
        exact hu0 (Nat.eq_zero_of_dvd_of_lt this hu)
      have := KX0 v (G*b+u) hnd (by nlinarith) (by push_cast; nlinarith) (by push_cast; nlinarith)
      rw [show p + (G:ℤ)*v - ((G*b+u : ℕ) : ℤ) = p + G*v - ((G*b+u : ℕ) : ℤ) by rfl, this]
      rfl
    · intro h; exact absurd (Finset.mem_range.mpr hGpos) h
  · -- cover
    intro d hd1 hd2 v hvd hv5
    obtain ⟨a, ha, h1, h2⟩ := hcover (G*d) (by nlinarith) (by rw [hD]; nlinarith) (p + (G:ℤ)*v)
    rw [hD] at ha
    have hvd' : (G:ℤ)*(1 - d) ≤ (G:ℤ)*v := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); push_cast; omega
    have hv5' : (G:ℤ)*v ≤ 5*G := by nlinarith
    have hGd : G * d + a < 8 * G := by omega
    have hdvd : G ∣ a := by
      by_contra hnd
      have := KX0 v a hnd (by nlinarith) (by push_cast at hvd' ⊢; nlinarith) (by push_cast; nlinarith)
      rw [this] at h1; exact absurd h1 (by decide)
    obtain ⟨b, rfl⟩ := hdvd
    refine ⟨b, ?_, ?_, ?_⟩
    · have h8 : G * (d + b) < G * 8 := by rw [mul_add]; omega
      have := Nat.lt_of_mul_lt_mul_left h8
      omega
    · rw [hy']; convert h1 using 2; push_cast; ring
    · rw [hy']; convert h2 using 2
      · push_cast; ring
      · ring
  · -- count
    intro v hv1 hv5
    have hv1' : (G:ℤ) ≤ (G:ℤ)*v := by nlinarith
    have hv5' : (G:ℤ)*v ≤ 5*G := by nlinarith
    have hC := hcount (p + (G:ℤ)*v)
    rw [hD, show 8*G = G*8 by ring, cpc_sum_mul] at hC
    have hin : ∀ b < 7, (Finset.range G).sum (fun u => (x (p + G*v - ((G*b+u : ℕ) : ℤ)) (G*b+u)).toNat) =
        (y (v - (b:ℤ)) b).toNat := by
      intro b hb
      rw [Finset.sum_eq_single 0]
      · rw [hy']; congr 2
        push_cast; ring
      · intro u hu hu0
        rw [Finset.mem_range] at hu
        have hnd : ¬ G ∣ G*b + u := by
          intro h; have := (Nat.dvd_add_right (Dvd.intro b rfl)).mp h
          exact hu0 (Nat.eq_zero_of_dvd_of_lt this hu)
        have hb6 : G*b ≤ G*6 := Nat.mul_le_mul_left G (by omega)
        have hb6z : (G:ℤ)*(b:ℤ) ≤ (G:ℤ)*6 := by exact_mod_cast hb6
        have huz : (u:ℤ) < (G:ℤ) := by exact_mod_cast hu
        have hbz : (0:ℤ) ≤ (G:ℤ)*(b:ℤ) := by positivity
        rw [KX0 v (G*b+u) hnd (by omega) (by push_cast; linarith only [hv1', hb6z, huz])
          (by push_cast; linarith only [hv5', hbz, huz])]; rfl
      · intro h; exact absurd (Finset.mem_range.mpr hGpos) h
    set T := (Finset.range j).image (fun w => G - 2^w) with hTdef
    have hTsub : ∀ u ∈ T, 0 < u ∧ u < G := by
      intro u hu; rw [hTdef, Finset.mem_image] at hu
      obtain ⟨w, hw, rfl⟩ := hu; rw [Finset.mem_range] at hw
      have : 2^w < G := by rw [hG]; exact Nat.pow_lt_pow_right (by norm_num) hw
      have : 0 < 2^w := by positivity
      omega
    have hTcard : T.card = j := by
      rw [hTdef, Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb hab
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      have ha' : 2^a < G := by rw [hG]; exact Nat.pow_lt_pow_right (by norm_num) ha
      have hb' : 2^b < G := by rw [hG]; exact Nat.pow_lt_pow_right (by norm_num) hb
      have : 2^a = 2^b := by simp only at hab; omega
      exact Nat.pow_right_injective (le_refl 2) this
    have hpt : ∀ u < G, (x (p + G*v - ((G*7+u : ℕ) : ℤ)) (G*7+u)).toNat =
        (if u = 0 then (y (v - ((7:ℕ):ℤ)) 7).toNat else 0) + (if u ∈ T then 1 else 0) := by
      intro u hu
      by_cases hu0 : u = 0
      · subst hu0
        have : (0:ℕ) ∉ T := fun h => absurd (hTsub 0 h).1 (lt_irrefl 0)
        rw [if_pos rfl, if_neg this, hy']; simp only [Nat.add_zero]
        congr 2
        push_cast; ring
      rw [if_neg hu0, Nat.zero_add]
      have hnd : ¬ G ∣ G*7 + u := by
        intro h; have := (Nat.dvd_add_right (Dvd.intro 7 rfl)).mp h
        exact hu0 (Nat.eq_zero_of_dvd_of_lt this hu)
      have huz : (u:ℤ) < (G:ℤ) := by exact_mod_cast hu
      have hu0z : (0:ℤ) ≤ (u:ℤ) := by positivity
      have hb1 : p - 7*G ≤ p + G*v - ((G*7+u : ℕ) : ℤ) := by push_cast; linarith only [hv1', huz]
      have hb2 : p + G*v - ((G*7+u : ℕ) : ℤ) ≤ p + 7*G := by push_cast; linarith only [hv5', hu0z]
      by_cases hT : u ∈ T
      · rw [if_pos hT]
        have hT' := hT
        rw [hTdef, Finset.mem_image] at hT'
        obtain ⟨w, hw, hwu⟩ := hT'; rw [Finset.mem_range] at hw
        have h2w : 2^w < G := by rw [hG]; exact Nat.pow_lt_pow_right (by norm_num) hw
        have hmod : (p + G*v - ((G*7+u : ℕ) : ℤ) - p) % 2^(w+1) = 2^w := by
          rw [show p + G*v - ((G*7+u : ℕ) : ℤ) - p = (G:ℤ)*(v-8) + 2^w by
            rw [← hwu]; push_cast [Nat.cast_sub h2w.le]; ring]
          exact cpc_mod_add j G w hG hw (v-8)
        rw [hend' w hw _ hb1 hb2 hmod (G*7+u) (by omega)]
        simp only [Bool.toNat_eq_one, Bool.or_eq_true, decide_eq_true_eq]
        right; omega
      · rw [if_neg hT]
        obtain ⟨w, hw, -, hwG, hx, s, hs⟩ := KX v (G*7+u) (by omega) hnd (by omega) hb1 hb2
        rw [hx]
        simp only [Bool.toNat_eq_zero, decide_eq_false_iff_not, not_le]
        by_contra hge; push_neg at hge
        apply hT
        rw [hTdef, Finset.mem_image]
        refine ⟨w, Finset.mem_range.mpr hw, ?_⟩
        show G - 2^w = u
        -- G = 2^(w+1) * t, and G*7+u = 2^w*(2s+1) lies in [8G - 2^w, 8G)
        obtain ⟨t, ht⟩ : ∃ t, G = 2^(w+1) * t := ⟨2^(j-w-1), by rw [hG, ← pow_add]; congr 1; omega⟩
        set P := 2^w with hP
        have hPpos : 0 < P := by positivity
        have hG2P : G = 2*(P*t) := by rw [ht, pow_succ]; ring
        have hPt : P*(16*t) = 16*(P*t) := by ring
        have hlo : P * (16*t - 1) ≤ P * (2*s+1) := by
          rw [Nat.mul_sub, mul_one, ← hs, hPt, hG2P]; rw [hG2P] at hge; omega
        have hhi : P * (2*s+1) < P * (16*t) := by
          rw [← hs, hPt, hG2P]; rw [hG2P] at hu; omega
        have h1 := Nat.le_of_mul_le_mul_left hlo hPpos
        have h2 := Nat.lt_of_mul_lt_mul_left hhi
        have h3 : 2*s+1 = 16*t - 1 := by omega
        rw [h3, Nat.mul_sub, mul_one] at hs
        rw [hPt] at hs
        rw [hG2P] at hs hu ⊢
        omega
    have hin7 : (Finset.range G).sum (fun u => (x (p + G*v - ((G*7+u : ℕ) : ℤ)) (G*7+u)).toNat) =
        (y (v - ((7:ℕ):ℤ)) 7).toNat + j := by
      rw [Finset.sum_congr rfl (fun u hu => hpt u (Finset.mem_range.mp hu)), Finset.sum_add_distrib,
        Finset.sum_ite_eq' (Finset.range G) 0, if_pos (Finset.mem_range.mpr hGpos)]
      congr 1
      have hsub : T ⊆ Finset.range G := fun u hu => Finset.mem_range.mpr (hTsub u hu).2
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, ← Finset.card_eq_sum_ones, hTcard]
    have key : (Finset.range 8).sum (fun b => (Finset.range G).sum
        (fun u => (x (p + G*v - ((G*b+u : ℕ) : ℤ)) (G*b+u)).toNat)) =
        (Finset.range 8).sum (fun a => (y (v - (a:ℤ)) a).toNat) + j := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ (fun a => (y (v - (a:ℤ)) a).toNat), hin7, ← add_assoc]
      congr 2
      apply Finset.sum_congr rfl
      intro b hb; exact hin b (Finset.mem_range.mp hb)
    rw [key] at hC
    omega
