import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainEditTransfer

/-!
# balanced_chain_local_law

Topic: combinatorics   Node: 3a5fbd40cd3e

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444. The size gap in §7 of arXiv:2612.39219. Finite sign edits and counts of paths through central even layers.

Fix natural C,D,J,P and a positive error ε. For all sufficiently large d, write n=2d. Take product weights with probabilities in [1/4,3/4] whose total u on the half slice satisfies Dnu≥1. Let G consist of at most Cn² even sets in the middle half of the ranks. At each set record an integer between zero and P depending on the signs of at most P designated sites. For every integer j of absolute value at most J, the weighted sum on the half slice of these statistics over sets with positive count exceeding half the rank by j is at most twice the corresponding weighted sum at height zero plus εnu.
-/

/-
Informal. In a product law with all site probabilities in [1/4,3/4],
restrict to the slice of d positive sites out of n = 2d. Fix a set of
size 2s in the middle half of the ranks. For an integer statistic in
[0,P] determined by at most n/8 designated sites, compare its
unnormalized integrals at intersection sizes s and s+j. Assuming
|j| ≤ J and (1+512t)^(2J) ≤ 2, either integral is at most twice the
other plus 16JP exp(−t²n), with 1/n ≤ t ≤ 1/256.

Approach. Write F as a sum of P indicators of trace lists. On the
half slice, the intersection count k forces the complementary count
d-k. Apply balanced_chain_level_shift to the two counts and sum over
the indicators. In iterating the comparison, move the target one step
towards the source. The old power of the multiplier on each new error
is at most two.
-/

set_option maxHeartbeats 700000 in
theorem balanced_chain_level_steps (d J : ℕ) (M : ℕ → ℝ)
    (mn : ∀ k, 0 ≤ M k) (v e : ℝ) (hv : 1 ≤ v)
    (he : 0 ≤ e) (cap : v^J ≤ 2)
    (adj : ∀ k < d, M k ≤ v*M (k+1)+e ∧ M (k+1) ≤ v*M k+e)
    (a b : ℕ) (ha : a ≤ d) (hb : b ≤ d) (ab : a ≤ b+J) (ba : b ≤ a+J) :
    M a ≤ 2*M b + 2*(J:ℝ)*e := by
  have non : 0 ≤ v := zero_le_one.trans hv
  have iter (r : ℕ) (hr : r ≤ J) :
      ∀ x y : ℕ, x ≤ d → y ≤ d → x ≤ y+r → y ≤ x+r →
        M x ≤ v^r*M y + 2*(r:ℝ)*e := by
    induction r with
    | zero =>
      intro x y hx hy xy yx
      have eq : x = y := by omega
      simp [eq]
    | succ r ih =>
      intro x y hx hy xy yx
      obtain ⟨z,hz,xz,zx,step⟩ :
          ∃ z : ℕ, z ≤ d ∧ x ≤ z+r ∧ z ≤ x+r ∧ M z ≤ v*M y+e := by
        rcases lt_trichotomy x y with h|h|h
        · refine ⟨y-1,by omega,by omega,by omega,?_⟩
          have l := (adj (y-1) (by omega)).1
          rw [show y-1+1 = y by omega] at l
          exact l
        · refine ⟨y,hy,by omega,by omega,?_⟩
          exact (le_mul_of_one_le_left (mn y) hv).trans (le_add_of_nonneg_right he)
        · exact ⟨y+1,by omega,by omega,by omega,(adj y (by omega)).2⟩
      have bound : v^r ≤ 2 := (pow_le_pow_right₀ hv (by omega : r ≤ J)).trans cap
      calc
        M x ≤ v^r*M z + 2*(r:ℝ)*e := ih (by omega) x z hx hz xz zx
        _ ≤ v^r*(v*M y+e) + 2*(r:ℝ)*e :=
          add_le_add (mul_le_mul_of_nonneg_left step (pow_nonneg non r)) le_rfl
        _ = v^r*v*M y + v^r*e + 2*(r:ℝ)*e := by ring
        _ ≤ v^r*v*M y + 2*e + 2*(r:ℝ)*e :=
          add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right bound he)) le_rfl
        _ = v^(r+1)*M y + 2*((r+1:ℕ):ℝ)*e := by
          rw [pow_succ, Nat.cast_add, Nat.cast_one]
          ring
  exact (iter J le_rfl a b ha hb ab ba).trans
    (add_le_add (mul_le_mul_of_nonneg_right cap (mn b)) le_rfl)

open Finset in
set_option maxHeartbeats 2000000 in
theorem balanced_chain_uniform_levels {n d s J P : ℕ} (hd : n = 2*d)
    (p : Fin n → ℝ) (hp : ∀ i, 1/4 ≤ p i ∧ p i ≤ 3/4)
    (t : ℝ) (tp : 0 < t) (small : t ≤ 1/256) (large : 1 ≤ t*n)
    (cap : (1+512*t)^(2*J) ≤ 2)
    (A W : Finset (Fin n)) (hA : A.card = 2*s)
    (lo : d ≤ 4*s) (hi : 4*s ≤ 3*d) (hW : W.card*8 ≤ n)
    (F : Finset (Fin n) → ℕ) (bound : ∀ Z, F Z ≤ P)
    (locality : ∀ X Y, X ∩ W = Y ∩ W → F X = F Y)
    (j : ℤ) (hj : |j| ≤ (J : ℤ)) (jl : J ≤ s) (jr : J+s ≤ d) :
    let m := fun Z : Finset (Fin n) => ∏ i, if i ∈ Z then p i else 1-p i
    let M := fun h : ℤ => ∑ Z ∈ univ.filter (fun Z : Finset (Fin n) =>
      Z.card = d ∧ ((A ∩ Z).card : ℤ) = (s : ℤ) + h), m Z * (F Z : ℝ)
    M j ≤ 2*M 0 + 16*(J:ℝ)*(P:ℝ)*Real.exp (-(t^2)*n) ∧
    M 0 ≤ 2*M j + 16*(J:ℝ)*(P:ℝ)*Real.exp (-(t^2)*n) := by
  intro m M
  let Y := fun a : ℕ => ∑ Z ∈ univ.filter (fun Z : Finset (Fin n) =>
    Z.card = d ∧ (A ∩ Z).card = a), m Z * (F Z : ℝ)
  have yn (a) : 0 ≤ Y a := by
    refine sum_nonneg fun Z _ => mul_nonneg ?_ (Nat.cast_nonneg _)
    refine prod_nonneg fun i _ => ?_
    split <;> linarith only [(hp i).1, (hp i).2]
  let L := fun q : ℕ => univ.filter (fun T : Finset (Fin n) => q < F T)
  let B := fun a q : ℕ => ∑ Z ∈ univ.filter (fun Z : Finset (Fin n) =>
    Z ∩ W ∈ L q ∧ Z.card = d ∧ (A ∩ Z).card = a), m Z
  have obs (Z) (q) : Z ∩ W ∈ L q ↔ q < F Z := by
    have h := locality (Z ∩ W) Z (by rw [inter_assoc,inter_self])
    simp only [L, mem_filter, mem_univ, true_and, h]
  have decomp (a) : Y a = ∑ q ∈ range P, B a q := by
    unfold Y B
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro Z _
    by_cases h : Z.card = d ∧ (A ∩ Z).card = a
    · simp only [obs, h, if_true, and_true]
      have cut : (range P).filter (fun q => q < F Z) = range (F Z) := by
        ext q
        simp only [mem_filter, mem_range]
        have := bound Z
        omega
      rw [← sum_filter, cut, sum_const, card_range, nsmul_eq_mul, mul_comm]
    · simp only [obs, h, and_false, if_false, sum_const_zero]
  let E := fun a b q : ℕ => ∑ Z ∈ univ.filter (fun Z : Finset (Fin n) =>
    Z ∩ W ∈ L q ∧ (A ∩ Z).card = a ∧ (Aᶜ ∩ Z).card = b), m Z
  have joint (a b q : ℕ) (tot : a+b = d) : E a b q = B a q := by
    unfold E B
    refine sum_congr ?_ (fun _ _ => rfl)
    ext Z
    simp only [mem_filter, mem_univ, true_and]
    refine and_congr_right fun _ => ?_
    have eq := card_inter_add_card_sdiff Z A
    rw [sdiff_eq_inter_compl, inter_comm Z A, inter_comm Z Aᶜ] at eq
    omega
  let u := 1+512*t
  let e := Real.exp (-(t^2)*n)
  have en : 0 ≤ e := (Real.exp_pos _).le
  have h1 : 1 ≤ u := by unfold u; linarith only [tp]
  have h2 : 1+u ≤ 4 := by unfold u; linarith only [small]
  have hA' : n ≤ 4*A.card := by omega
  have hC : n ≤ 4*(Aᶜ).card := by rw [card_compl,Fintype.card_fin]; omega
  have total (X R : ℕ → ℝ)
      (h : ∀ q, X q ≤ u^2 * R q + (1+u)*(2*e)) :
      (∑ q ∈ range P, X q) ≤ u^2 * (∑ q ∈ range P, R q) + 8*(P:ℝ)*e := by
    calc
      _ ≤ ∑ q ∈ range P, (u^2 * R q + 4*(2*e)) := by
        refine sum_le_sum fun q _ => (h q).trans ?_
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h2 (by positivity))
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
        ring
  have adjacent (k) (hk : k < d) :
      Y k ≤ u^2*Y (k+1) + 8*(P:ℝ)*e ∧ Y (k+1) ≤ u^2*Y k + 8*(P:ℝ)*e := by
    let l := d-(k+1)
    have pair (q : ℕ) : B k q ≤ u^2 * B (k+1) q + (1+u)*(2*e) ∧
        B (k+1) q ≤ u^2 * B k q + (1+u)*(2*e) := by
      have h := balanced_chain_level_shift p hp t tp small large A W hA' hC hW (L q) k l
      change E k (l+1) q ≤ u^2 * E (k+1) l q + (1+u)*(2*e) ∧
        E (k+1) l q ≤ u^2 * E k (l+1) q + (1+u)*(2*e) at h
      rw [joint k (l+1) q (by unfold l; omega), joint (k+1) l q (by unfold l; omega)] at h
      exact h
    rw [decomp k, decomp (k+1)]
    exact ⟨total (B k) (B (k+1)) (fun q => (pair q).1),
      total (B (k+1)) (B k) (fun q => (pair q).2)⟩
  have cmp (a b : ℕ) (ha : a ≤ d) (hb : b ≤ d) (ab : a ≤ b+J) (ba : b ≤ a+J) :
      Y a ≤ 2*Y b + 16*(J:ℝ)*(P:ℝ)*e := by
    have c : (u^2)^J ≤ 2 := by rw [← pow_mul]; exact cap
    calc
      Y a ≤ 2*Y b + 2*(J:ℝ)*(8*(P:ℝ)*e) :=
        balanced_chain_level_steps d J Y yn (u^2) (8*(P:ℝ)*e)
          (one_le_pow₀ h1) (by positivity) c adjacent a b ha hb ab ba
      _ = _ := by ring
  have cv (h : ℤ) (a : ℕ) (ha : (s:ℤ)+h = (a:ℤ)) : M h = Y a := by
    unfold M Y
    refine sum_congr ?_ (fun _ _ => rfl)
    ext Z
    simp only [mem_filter, mem_univ, true_and, ha, Int.ofNat_inj]
  have hh := abs_le.mp hj
  let z := ((s:ℤ)+j).toNat
  have hz : (s:ℤ)+j = (z:ℤ) := by unfold z; omega
  rw [cv j z hz, cv 0 s (by omega)]
  exact ⟨cmp z s (by omega) (by omega) (by omega) (by omega),
    cmp s z (by omega) (by omega) (by omega) (by omega)⟩

namespace BCWindow
open Finset
variable {n : ℕ}
abbrev Face (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (Face n)

def time (A : Face n) : ℤ := (A.card / 2 : ℕ)
def ht (Z A : Face n) : ℤ := ((A ∩ Z).card : ℤ) - time A
def dist (A B : Face n) : ℕ := (A \ B).card + (B \ A).card
def mass (p : Fin n → ℝ) (Z : Face n) : ℝ :=
  ∏ i, if i ∈ Z then p i else 1-p i
def slice (n d : ℕ) : Family n := univ.filter fun Z : Face n => Z.card = d
def sumP (p : Fin n → ℝ) (d : ℕ) (F : Face n → ℝ) : ℝ :=
  ∑ Z ∈ slice n d, mass p Z * F Z
def pop (G : Family n) (Z : Face n) (j : ℤ) := G.filter (fun y => ht Z y = j)
def stat (G : Family n) (Z : Face n) (j : ℤ) (F : Face n → Face n → ℕ) : ℕ :=
  ∑ y ∈ pop G Z j, F y Z
def central (d : ℕ) (G : Family n) : Prop :=
  ∀ A ∈ G, A.card % 2 = 0 ∧ d ≤ 4*(A.card/2) ∧ 4*(A.card/2) ≤ 3*d

lemma transpose (p : Fin n → ℝ) (d : ℕ) (G : Family n) (F : Face n → Face n → ℕ) (j : ℤ) :
    sumP p d (fun Z => stat G Z j F) =
      ∑ A ∈ G, ∑ Z ∈ univ.filter (fun Z : Face n =>
        Z.card = d ∧ ((A ∩ Z).card : ℤ) = time A + j), mass p Z * (F A Z : ℝ) := by
  unfold sumP stat pop
  simp only [sum_filter,Nat.cast_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  unfold slice
  rw [sum_filter]
  apply sum_congr rfl
  intro Z _
  have e : ht Z A = j ↔ ((A ∩ Z).card : ℤ) = time A + j := by
    unfold ht
    omega
  simp [e,ite_and]

lemma nonneg (p : Fin n → ℝ) (hp : ∀ i, 1/4 ≤ p i ∧ p i ≤ 3/4) (Z : Face n) :
    0 ≤ mass p Z := by
  apply prod_nonneg
  intro i _
  split <;> linarith [hp i]

lemma width (G : Family n) (Z : Face n) (j : ℤ) :
    stat G Z j (fun _ _ => 1) = (pop G Z j).card := by simp [stat]

end BCWindow

open Finset BCWindow in
set_option maxHeartbeats 1700000 in
theorem balanced_chain_height_test {n d J P : ℕ} (hd : n = 2*d)
    (p : Fin n → ℝ) (hp : ∀ i, 1/4 ≤ p i ∧ p i ≤ 3/4)
    (t : ℝ) (tp : 0 < t) (small : t ≤ 1/256) (large : 1 ≤ t*n)
    (cap : (1+512*t)^(2*J) ≤ 2) (margin : 4*J ≤ d)
    (G : Family n) (mid : central d G)
    (F : Face n → Face n → ℕ) (bound : ∀ A ∈ G, ∀ Z, F A Z ≤ P)
    (locality : ∀ A ∈ G, ∃ W : Face n, W.card*8 ≤ n ∧
      ∀ X Y, X ∩ W = Y ∩ W → F A X = F A Y)
    (j : ℤ) (hj : |j| ≤ (J : ℤ)) :
    sumP p d (fun Z => stat G Z j F) ≤ 2 * sumP p d (fun Z => stat G Z 0 F) +
      G.card * (16*(J:ℝ)*(P:ℝ)*Real.exp (-(t^2)*n)) := by
  rw [transpose,transpose, mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  apply sum_le_sum
  intro A ha
  obtain ⟨even,lo,hi⟩ := mid A ha
  obtain ⟨W,hw,loc⟩ := locality A ha
  exact (balanced_chain_uniform_levels (s := A.card/2) hd p hp t tp small large cap
    A W (by omega) lo hi hw (F A) (bound A ha) loc j hj (by omega) (by omega)).1

open Finset BCWindow Filter Topology in
set_option maxHeartbeats 1500000 in
theorem balanced_chain_local_law (C D J P : ℕ) (ε : ℝ) (ep : 0 < ε) :
    ∃ N : ℕ, ∀ d ≥ N, ∀ (p : Fin (2*d) → ℝ), (∀ i, 1/4 ≤ p i ∧ p i ≤ 3/4) →
      ∀ G : Family (2*d), central d G → G.card ≤ C*(2*d)^2 →
      let u := ∑ Z ∈ BCWindow.slice (2*d) d, mass p Z
      1 ≤ (D:ℝ)*(2*d:ℕ)*u →
      ∀ F : Face (2*d) → Face (2*d) → ℕ, (∀ A ∈ G, ∀ Z, F A Z ≤ P) →
        (∀ A ∈ G, ∃ W : Face (2*d), W.card ≤ P ∧ ∀ X Y, X ∩ W = Y ∩ W → F A X = F A Y) →
        ∀ j : ℤ, |j| ≤ (J : ℤ) →
          sumP p d (fun Z => stat G Z j F) ≤ 2 * sumP p d (fun Z => stat G Z 0 F) +
            ε * (2*d:ℕ) * u := by
  have lim : Tendsto (fun t : ℝ => (1+512*t)^(2*J)) (𝓝[>] 0) (𝓝 1) := by
    have h : ContinuousAt (fun t : ℝ => (1+512*t)^(2*J)) 0 := by fun_prop
    simpa using h.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  have sm : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1/256 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/256 by norm_num))
  obtain ⟨t,hcap,ht,tp⟩ := ((lim.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))).and
    (sm.and self_mem_nhdsWithin)).exists
  change 0 < t at tp
  let r := Real.exp (-(t^2))
  have er : |r| < 1 := by
    unfold r
    rw [abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff]
    exact neg_neg_of_pos (sq_pos_of_pos tp)
  have van := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 er).const_mul
    ((D:ℝ)*C*(16*J*P))
  rw [mul_zero] at van
  obtain ⟨n₀,cheap⟩ := eventually_atTop.1 (van.eventually (gt_mem_nhds ep))
  obtain ⟨n₁,large⟩ := exists_nat_gt (1/t)
  refine ⟨4*J+8*P+n₀+n₁,?_⟩
  intro d dn p hp G mid card u den F bound loc j hj
  let n := 2*d
  have lt : 1 ≤ t*(n:ℝ) := by
    rw [mul_comm,← div_le_iff₀ tp]
    exact large.le.trans (Nat.cast_le.mpr (by dsimp [n]; omega))
  have test := balanced_chain_height_test (n := n) (J := J) (P := P) (d := d)
    rfl p hp t tp ht.le lt hcap.le (by omega) G mid F bound
    (fun A hA => by
      obtain ⟨W,ws,l⟩ := loc A hA
      exact ⟨W,by dsimp [n]; omega,l⟩) j hj
  refine test.trans (add_le_add le_rfl ?_)
  let e := 16*(J:ℝ)*(P:ℝ)*Real.exp (-(t^2)*n)
  have pos : 0 ≤ e := by dsimp [e]; positivity
  have cu : (G.card:ℝ) ≤ C*(n:ℝ)^2 := by exact_mod_cast card
  have ce : (D:ℝ)*((G.card:ℝ)*e) ≤ ε := by
    calc
      _ ≤ (D:ℝ)*(C*(n:ℝ)^2*e) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right cu pos) (by positivity)
      _ = (D:ℝ)*C*(16*J*P)*((n:ℝ)^2*r^n) := by
        unfold r e
        rw [mul_comm (-(t^2)),Real.exp_nat_mul]
        ring
      _ ≤ _ := (cheap n (by dsimp [n]; omega)).le
  have un : 0 ≤ u := sum_nonneg fun Z _ => BCWindow.nonneg p hp Z
  change (G.card:ℝ)*e ≤ ε * (n:ℝ) * u
  calc
    _ ≤ (G.card:ℝ)*e*((D:ℝ)*(n:ℝ)*u) := le_mul_of_one_le_right (by positivity) den
    _ = (D:ℝ)*((G.card:ℝ)*e)*(n:ℝ)*u := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ce (by positivity)) un
