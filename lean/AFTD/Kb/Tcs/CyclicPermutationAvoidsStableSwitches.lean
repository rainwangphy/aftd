import AFTD.Prelude
import AFTD.Kb.Tcs.PermutationHitBoundWithForbiddenPositions
import AFTD.Kb.Tcs.PermutationHitTailFromSubsetBound
import AFTD.Kb.Tcs.CyclicBinaryRunWeightBound
import AFTD.Kb.Tcs.C

/-!
# cyclic_permutation_avoids_stable_switches

Topic: graphs   Node: bece2f19df25

Provenance: helper lemma. Helper for the lower bound in OP-4039, proposed here after the existence theorem in arXiv:2612.24444, Theorem 1.12.

Let 1 ≤ k ≤ L and m ≥ k exp(1000000 L/k). On a set of size m+6k forbid at most 6k entries per row and column. For each binary cyclic word w of length m write t for its number of ones and j for the number of ones preceded by zero. Prescribe subsets D,I,T depending on w with |D| ≤ 2j+6k, |I|+j=t and |T|=t+6k. Some permutation avoids all forbidden entries and for every w with 2t ≤ m and j ≤ L that sends at least j+k elements of D into T it sends fewer than |I|−L elements of I into T (as an integer inequality).
-/

open Finset
open Real
namespace ProfileRates

lemma power_exp (a x : ℝ) (ha : 0 ≤ a) (h : a ≤ exp x) (n : ℕ) :
    a^n ≤ exp (x*n) := by
  rw [mul_comm, exp_nat_mul]
  exact pow_le_pow_left₀ ha h n

lemma exp_power (a x : ℝ) (h : exp x ≤ a) (n : ℕ) :
    exp (x*n) ≤ a^n := by
  rw [mul_comm, exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le h n

lemma small_base (k L m : ℝ) (hk : 0 < k) (hl : k ≤ L)
    (hm : k * exp (1000000*(L/k)) ≤ m) :
    (131072*L/m) ≤ exp (-800000*(L/k)) := by
  have hm' := lt_of_lt_of_le (by positivity : 0 < k * exp (1000000*(L/k))) hm
  apply (div_le_iff₀ hm').mpr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (exp_pos _).le)
  rw [← mul_assoc, mul_comm (exp _), mul_assoc, ← exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hk.le)
  field_simp
  nlinarith

lemma scale {m k L : ℕ} (hk : 1 ≤ k) (hl : k ≤ L)
    (hm : (k : ℝ) * exp (1000000*((L : ℝ)/k)) ≤ m) : 1000000*L ≤ m := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (1000000*((L : ℝ)/k))) hp.le
  have : (1000000 : ℝ)*L ≤ m := by
    refine le_trans ?_ (h.trans hm)
    field_simp
    nlinarith
  exact_mod_cast this

lemma small_estimate {m k L t j d : ℕ} (hk : 1 ≤ k) (hl : k ≤ L)
    (hm : (k : ℝ) * exp (1000000*((L : ℝ)/k)) ≤ m)
    (ht : t ≤ 1024*L) (hd : d ≤ 2*j+6*k) :
    (1+(1:ℝ))^d / (1:ℝ)^(j+k) * (2048*(L:ℝ)/m)^(j+k) ≤
      exp (-32790*(L:ℝ)) * ((4/5:ℝ)^t * (8192*(L:ℝ)/m)^j) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hl' : (k:ℝ) ≤ L := by exact_mod_cast hl
  have ht' : (t:ℝ) ≤ 1024*L := by exact_mod_cast ht
  have hbase := power_exp _ _ (by positivity) (small_base _ _ _ hk' hl' hm) k
  have hw := exp_power (4/5) (-1) (by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [add_one_le_exp 1]) t
  rw [one_pow, div_one]
  calc
    _ ≤ (1+1:ℝ)^(2*j+6*k) * (2048*(L:ℝ)/m)^(j+k) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd) (by positivity)
    _ = (131072*(L:ℝ)/m)^k * (8192*(L:ℝ)/m)^j := by
      rw [pow_add, pow_mul,pow_mul,pow_add, mul_mul_mul_comm, ← mul_pow, ← mul_pow, mul_comm]
      congr 2 <;> ring
    _ ≤ exp (-32790*(L:ℝ)) * (4/5:ℝ)^t * (8192*(L:ℝ)/m)^j := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine hbase.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hw (exp_pos _).le))
      rw [← exp_add, exp_le_exp]
      field_simp
      linarith
    _ = _ := mul_assoc _ _ _


lemma large_estimate {m k L t j d : ℕ} (hk : 1 ≤ k) (hl : k ≤ L)
    (hm : 1000000*L ≤ m) (ht : 1024*L < t) (ht' : 2*t ≤ m)
    (hj : j ≤ L) (hd : d+j = t) :
    (1+(16:ℝ))^d / (16:ℝ)^(d-L) * (((t:ℝ)+6*k)/(m-6*(k:ℝ)))^(d-L) ≤
      exp (-24*(L:ℝ)) * ((4/5:ℝ)^t * ((L:ℝ)/m)^j) := by
  let p := ((t:ℝ)+6*k)/(m-6*(k:ℝ))
  let z := (L:ℝ)/m
  have hl' : (k:ℝ) ≤ L := by exact_mod_cast hl
  have hm' : 1000000*(L:ℝ) ≤ m := by exact_mod_cast hm
  have ht₁ : 1024*(L:ℝ) < t := by exact_mod_cast ht
  have ht₂ : 2*(t:ℝ) ≤ m := by exact_mod_cast ht'
  have l0 : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have m0 : (0:ℝ) < m := by linarith
  have den : 0 < (m:ℝ) - 6*k := by linarith
  have p0 : 0 ≤ p := by unfold p; positivity
  have z0 : 0 ≤ z := by unfold z; positivity
  have p1 : p ≤ 52/100 := (div_le_iff₀ den).mpr (by linarith)
  have z1 : z ≤ 1 := (div_le_iff₀ m0).mpr (by linarith)
  have pexp : p ≤ exp (-48/100) := p1.trans (by linarith [add_one_le_exp (-48/100)])
  have pz : p ≤ 32 * exp ((t:ℝ)/(16*L)) * z := by
    calc
      p ≤ 2*(t:ℝ)/m := by
        apply (div_le_div_iff₀ den m0).mpr
        nlinarith [mul_le_mul_of_nonneg_right hl' m0.le,
          mul_le_mul_of_nonneg_right ht₂ (Nat.cast_nonneg (α:=ℝ) k),
          mul_le_mul_of_nonneg_right ht₁.le m0.le]
      _ = 32 * ((t:ℝ)/(16*L)) * z := by unfold z; field_simp; ring
      _ ≤ _ := by gcongr; linarith [add_one_le_exp ((t:ℝ)/(16*L))]
  have pL : p^L ≤ exp (32*L+(t:ℝ)/16)*z^j := by
    refine (pow_le_pow_left₀ p0 pz L).trans ?_
    rw [mul_pow, mul_pow]
    apply mul_le_mul _ (pow_le_pow_of_le_one z0 z1 hj) (by positivity) (exp_pos _).le
    rw [exp_add]
    apply mul_le_mul (power_exp 32 32 (by norm_num) (by linarith [add_one_le_exp 32]) L)
      _ (by positivity) (exp_pos _).le
    rw [← exp_nat_mul]
    exact le_of_eq (by congr 1; field_simp)
  have pRest : p^(d-L-L) ≤ exp ((-48/100)*((t:ℝ)-3*L)) := by
    refine (power_exp _ _ p0 pexp _).trans (exp_le_exp.mpr ?_)
    have hh : t ≤ d-L-L+3*L := by omega
    have h' : (t:ℝ) ≤ ((d-L-L:ℕ):ℝ)+3*(L:ℝ) := by exact_mod_cast hh
    linarith
  have front : (1+(16:ℝ))^d / (16:ℝ)^(d-L) ≤ exp ((1/16)*(t:ℝ)+16*L) := by
    calc
      _ = ((1+16:ℝ)/16)^d * 16^L := by
        rw [div_pow, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity),
          mul_assoc,← pow_add, Nat.add_sub_of_le (show L ≤ d by omega)]
      _ ≤ ((1+16:ℝ)/16)^t * 16^L := by gcongr <;> norm_num <;> omega
      _ ≤ _ := by
        rw [exp_add]
        exact mul_le_mul
          (power_exp _ _ (by norm_num) (by linarith [add_one_le_exp (1/16)]) t)
          (power_exp _ _ (by norm_num) (by linarith [add_one_le_exp 16]) L)
          (by positivity) (exp_pos _).le
  have hw := exp_power (4/5) (-1/4) (by
    rw [show (-1:ℝ)/4 = -(1/4) by ring, exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [add_one_le_exp (1/4)]) t
  have fac : p^(d-L) = p^(d-L-L)*p^L := by
    rw [← pow_add, Nat.sub_add_cancel (show L ≤ d-L by omega)]
  change _ * p^(d-L) ≤ _ * (_ * z^j)
  rw [fac]
  refine (mul_le_mul front (mul_le_mul pRest pL (by positivity) (exp_pos _).le)
    (by positivity) (exp_pos _).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hw (pow_nonneg z0 j)) (exp_pos _).le)
  simp only [← mul_assoc, ← exp_add]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (pow_nonneg z0 j)

end ProfileRates

set_option maxHeartbeats 1800000
open Finset Real
namespace ProfileAvoid

variable {m k L : ℕ}
abbrev sizeW (w : Fin m → Bool) := (univ.filter fun i => w i = true).card
abbrev runs (w : Fin m → Bool) :=
  (univ.filter fun i => w i = true ∧ w ((finRotate m).symm i) = false).card

noncomputable def env (L : ℕ) (a b : ℝ) (w : Fin m → Bool) :=
  exp (-a*(L:ℝ)) * ((4/5:ℝ)^sizeW w * (b*(L:ℝ)/m)^runs w)

lemma total (hL : 1 ≤ L) (hm : 1000000*L ≤ m)
    {a b : ℝ} (hb : 0 < b) (hb' : b ≤ 1000000) (ha : 4*b+20 ≤ a) :
    (∑ w : Fin m → Bool, env L a b w) ≤ 1/4 := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hm' : 1000000*(L:ℝ) ≤ m := by exact_mod_cast hm
  have mp : 0 < (m:ℝ) := by linarith
  have h : b*(L:ℝ)/m ≤ 1 := (div_le_iff₀ mp).mpr (by nlinarith)
  unfold env
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (cyclic_binary_run_weight_bound _ _ (by positivity) h)
    (exp_pos _).le).trans ?_
  rw [mul_left_comm,← exp_add]
  have hv : -a*L + 4*(b*L/m)*m ≤ -20 := by
    rw [mul_assoc, div_mul_cancel₀ _ mp.ne']
    nlinarith [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) L)]
  have he : exp (-20) ≤ 1/20 := by
    rw [exp_neg,one_div]
    exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp 20])
  linarith [(exp_le_exp.mpr hv).trans he]

open BisectionPerm BisectionTail ProfileRates
variable {α : Type} [Fintype α] [DecidableEq α]

lemma one (hk : 1 ≤ k) (hl : k ≤ L)
    (hm : (k : ℝ) * exp (1000000*((L : ℝ)/k)) ≤ m)
    (R : α → α → Prop) [DecidableRel R]
    (row : ∀ a, (univ.filter (R a)).card ≤ 6*k)
    (col : ∀ c, (univ.filter fun b => R b c).card ≤ 6*k)
    (hc : Fintype.card α = m + 6*k) (w : Fin m → Bool)
    (D I T : Finset α) (hd : D.card ≤ 2*runs w + 6*k)
    (hi : I.card + runs w = sizeW w) (ht : T.card = sizeW w + 6*k)
    (hw : 2*sizeW w ≤ m) (hj : runs w ≤ L) :
    (((event (legal R) D T (runs w + k) ∩ event (legal R) I T (I.card-L)).card : ℕ) : ℝ)
      ≤ (legal R).card * (env L 32790 8192 w + env L 24 1 w) := by
  have m0 := scale hk hl hm
  let p := ((sizeW w:ℝ)+6*k)/((m:ℝ)-6*k)
  have den : 0 < (m:ℝ)-6*k := sub_pos.mpr (by exact_mod_cast (show 6*k < m by omega))
  have hp : 0 ≤ p := by unfold p; positivity
  have hh (a : ℕ) (S : Finset α) (hs : S.card = a) :
      (( (legal R).filter fun σ => ∀ b ∈ S, σ b ∈ T).card : ℝ) ≤
      (legal R).card * p^a := by
    have b := (permutation_hit_bound_with_forbidden_positions R (6*k) row col
      (by omega) S T).2
    rw [hc,ht,hs] at b
    push_cast at b
    rw [show (m:ℝ)+6*k-2*(6*k) = m-6*(k:ℝ) by ring] at b
    exact b
  by_cases small : sizeW w ≤ 1024*L
  · let q := 2048*(L:ℝ)/m
    have pq : p ≤ q := by
      have mp : 0 < (m:ℝ) := by linarith
      apply (div_le_div_iff₀ den mp).mpr
      have h₁ : (sizeW w:ℝ) ≤ 1024*L := by exact_mod_cast small
      have h₂ : (k:ℝ) ≤ L := by exact_mod_cast hl
      have h₃ : 1000000*(L:ℝ) ≤ m := by exact_mod_cast m0
      nlinarith [mul_le_mul_of_nonneg_right h₁ mp.le, mul_le_mul_of_nonneg_right h₂ mp.le,
        mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) L),
        mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) L)]
    have hcard := permutation_hit_tail_from_subset_bound (legal R) D T (runs w+k)
      q 1 (hp.trans pq) (by norm_num) (fun S h => (hh _ S h).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp pq _) (by positivity)))
    refine (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans (hcard.trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (small_estimate hk hl hm small hd).trans (le_add_of_nonneg_right (by unfold env; positivity))
  · have hcard := permutation_hit_tail_from_subset_bound (legal R) I T (I.card-L)
      p 16 hp (by norm_num) (hh _)
    refine (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans (hcard.trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans ?_ (le_add_of_nonneg_left (by unfold env; positivity))
    unfold env
    rw [one_mul]
    exact large_estimate hk hl m0 (lt_of_not_ge small) hw hj hi

end ProfileAvoid

open BisectionPerm BisectionTail ProfileAvoid in
theorem cyclic_permutation_avoids_stable_switches
    {m k L : ℕ} (hk : 1 ≤ k) (hl : k ≤ L)
    (hm : (k : ℝ) * exp (1000000*((L : ℝ)/k)) ≤ m)
    {α : Type} [Fintype α] [DecidableEq α]
    (R : α → α → Prop) [DecidableRel R]
    (row : ∀ a, (univ.filter (R a)).card ≤ 6*k)
    (col : ∀ c, (univ.filter fun b => R b c).card ≤ 6*k)
    (hc : Fintype.card α = m + 6*k)
    (D I T : (Fin m → Bool) → Finset α)
    (hd : ∀ w, (D w).card ≤ 2*runs w + 6*k)
    (hi : ∀ w, (I w).card + runs w = sizeW w)
    (ht : ∀ w, (T w).card = sizeW w + 6*k) :
    ∃ σ : Equiv.Perm α, (∀ b, ¬ R b (σ b)) ∧
      ∀ w, 2*sizeW w ≤ m → runs w ≤ L →
        runs w + k ≤ ((D w).filter fun i => σ i ∈ T w).card →
        ((I w).filter fun i => σ i ∈ T w).card + L < (I w).card := by
  classical
  let A := legal R
  let W := univ.filter fun w : Fin m → Bool => 2*sizeW w ≤ m ∧ runs w ≤ L
  let B := fun w => event A (D w) (T w) (runs w+k) ∩ event A (I w) (T w) ((I w).card-L)
  let f := fun w : Fin m → Bool => env L 32790 8192 w + env L 24 1 w
  have hm' := ProfileRates.scale hk hl hm
  have hA : 0 < (A.card:ℝ) := by
    exact_mod_cast card_pos.mpr (exists_legal R row col (by omega))
  have sm : (∑ w ∈ W, f w) < 1 := by
    refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (subset_univ W)
      (f:=f) (fun _ _ _ => by unfold f env; positivity)) ?_
    unfold f
    rw [sum_add_distrib]
    have h₁ := total (hk.trans hl) hm' (a:=32790) (b:=8192) (by norm_num) (by norm_num) (by norm_num)
    have h₂ := total (hk.trans hl) hm' (a:=24) (b:=1) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have cardlt : (W.biUnion B).card < A.card := by
    have bound : (∑ w ∈ W, ((B w).card : ℝ)) ≤ A.card * ∑ w ∈ W, f w := by
      rw [mul_sum]
      apply sum_le_sum
      intro w hw
      obtain ⟨_,h1,h2⟩ := mem_filter.mp hw
      exact one hk hl hm R row col hc w _ _ _ (hd w) (hi w) (ht w) h1 h2
    have hh := bound.trans_lt (mul_lt_of_lt_one_right hA sm)
    rw [← Nat.cast_sum] at hh
    exact card_biUnion_le.trans_lt (Nat.cast_lt.mp hh)
  obtain ⟨σ,hσ,hno⟩ := exists_mem_notMem_of_card_lt_card cardlt
  refine ⟨σ,(mem_filter.mp hσ).2,?_⟩
  intro w hw hj hhit
  by_contra! hn
  exact hno (mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,hw,hj⟩,
    mem_inter.mpr ⟨mem_filter.mpr ⟨hσ,hhit⟩,mem_filter.mpr ⟨hσ,Nat.sub_le_iff_le_add.mpr hn⟩⟩⟩)
