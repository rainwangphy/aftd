import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainArithmeticGeometricComparison
import AFTD.Kb.Physics.SymmetricSpringChainFirstGapInstability
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainFromSpectralCuts
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G

/-!
# spring_chain_spectral_phase_bound

Topic: classical_mechanics   Node: fe2a7c4eb1cf

Provenance: helper lemma. AFTD lemma for the quadratic log deficit in OP-3551 on arXiv:2008.01685, Sections III–V. Uses the endpoint spectral weights, compliance formula and path identities proved for the spring-chain comparison.

For n ≥ 1 consider a symmetric spring chain with spectral data V, strictly increasing squared frequencies x from x₀ = 0 to xₙ < 4, and xⱼ = 2 − 2 cos θⱼ. Write N = n + 1 and qⱼ for the last component of mode j (normalized at the first mass) times cos(Nθⱼ). If every qⱼ ≥ 1/2 and (1 − qⱼ)(4 − xⱼ) ≤ E with 0 ≤ E ≤ 1, then the product of the nonzero squared frequencies plus total mass times total compliance is at most (1+E)N².
-/

namespace CradleWave
open CradleCuts Finset
noncomputable section

variable {n : ℕ} {x m : Vec n} {k : Fin n → ℝ}
def P (x : Vec n) := ∏ j ∈ univ.erase 0, x j
def w (V : Spectral x m k) (j : Fin (n+1)) := V.p j / V.p 0
def s (V : Spectral x m k) (j : Fin (n+1)) := V.v (Fin.last n) j
def A (V : Spectral x m k) (I : Finset (Fin (n+1))) (f : Vec n) :=
  ∑ j, w V j * s V j * factors x I j * f j

theorem wp (V : Spectral x m k) (j) : 0 < w V j := div_pos (V.pp j) (V.pp 0)
theorem sp (V : Spectral x m k) (j) : s V j ^ 2 = 1 := by
  rw [← sq_abs, s, V.last, one_pow]
theorem pp (hx : StrictMono x) (h0 : x 0 = 0) : 0 < P x :=
  prod_pos fun j hj => h0 ▸ hx (Fin.pos_of_ne_zero (mem_erase.mp hj).1)

theorem zero (V : Spectral x m k) (I : Finset (Fin (n+1))) (hi : I.card < n) :
    A V I (fun _ => 1) = 0 := by
  have e := annihilate V I 0 (by simpa)
  simp only [V.init,mul_one] at e
  unfold A w s
  simp only [mul_one,div_mul_eq_mul_div,← sum_div,e,zero_div]

theorem full (V : Spectral x m k) (h0 : x 0 = 0) (f : Vec n) :
    A V (univ.erase 0) f = P x * f 0 := by
  unfold A
  rw [sum_eq_single 0]
  · simp [w,s,V.dc,div_self (V.pp _).ne',factors,h0,P]
  · intro j _ hj
    rw [factors,prod_eq_zero (show j ∈ univ.erase 0 by simp [hj]) (by simp),mul_zero,zero_mul]
  · simp

theorem move (V : Spectral x m k) (I : Finset (Fin (n+1))) (f : Vec n)
    (a : Fin (n+1)) (ha : a ∉ I) (b : ℝ) :
    A V I (fun j => (b-x j)*f j) =
      (b-x a)*A V I f + A V (insert a I) f := by
  unfold A
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [factors, factors,prod_insert ha]
  ring

def C (θ : Vec n) (r : ℕ) (j : Fin (n+1)) := Real.cos (r * θ j)

theorem cm (V : Spectral x m k) (h0 : x 0 = 0) (θ : Vec n)
    (ht : ∀ j, x j = 2-2*Real.cos (θ j)) (r : ℕ)
    (I : Finset (Fin (n+1))) (hi : I ⊆ univ.erase 0) (bound : I.card + r ≤ n) :
    (if r = 0 then 1 else 2:ℝ) * A V I (C θ r) =
       if I.card + r = n then P x else 0 := by
  induction r using Nat.strong_induction_on generalizing I with
  | h r ih =>
    have cc : (univ.erase (0 : Fin (n+1))).card = n := by simp [card_erase_of_mem]
    cases r with
    | zero =>
      rw [show C θ 0 = fun _ => 1 by funext j; simp [C]]
      simp only [add_zero,↓reduceIte,one_mul]
      split
      · next e =>
        rw [eq_of_subset_of_card_le hi (by omega),full V h0,mul_one]
      · next e => exact zero V I (by omega)
    | succ r =>
      obtain ⟨a,ha,na⟩ := exists_mem_notMem_of_card_lt_card
        (show I.card < (univ.erase (0 : Fin (n+1))).card by omega)
      have h := ih r (by omega) (insert a I) (insert_subset ha hi)
        (by rw [card_insert_of_notMem na]; omega)
      rw [card_insert_of_notMem na,show I.card+1+r = I.card+r.succ by omega] at h
      have b (l : ℕ) (hl : l ≤ r) : A V I (C θ l) = 0 := by
        have u := ih l (by omega) I hi (by omega)
        rw [if_neg (show I.card+l ≠ n by omega)] at u
        split at u <;> linarith
      have d := move V I (C θ r) a na 2
      rw [b r le_rfl,mul_zero,zero_add] at d
      simp only [Nat.succ_ne_zero,↓reduceIte]
      cases r with
      | zero =>
        rw [← h,← d]
        simp only [↓reduceIte,one_mul,A,C,Nat.cast_zero,Nat.cast_succ,zero_add,one_mul,
          zero_mul,Real.cos_zero,mul_one,mul_sum]
        exact sum_congr rfl fun j _ => by rw [ht]; ring
      | succ r =>
        have eq : A V I (C θ (r+2)) + A V I (C θ r) =
            A V I (fun j => (2-x j)*C θ (r+1) j) := by
          unfold A C
          rw [← sum_add_distrib]
          refine sum_congr rfl fun j _ => ?_
          simp only [← mul_add, ht]
          push_cast
          rw [show ((r:ℝ)+2)*θ j = ((r:ℝ)+1)*θ j + θ j by ring,
              show (r:ℝ)*θ j = ((r:ℝ)+1)*θ j - θ j by ring,
              Real.cos_add, Real.cos_sub]
          ring
        rw [b r (by omega),add_zero] at eq
        rw [eq,d]
        simpa using h
def Q (θ : Vec n) (a : ℝ) (r : ℕ) (j : Fin (n+1)) := a^r * C θ r j
def G (y θ : Vec n) (a : ℝ) (r : ℕ) (j : Fin (n+1)) :=
  if y j = 0 then (r:ℝ)^2 else 2*(1-Q θ a r j)/y j

theorem gs (y θ : Vec n) (a : ℝ) (ha : a^2=1)
    (hy : ∀ j, y j = 2-2*a*Real.cos (θ j)) (r : ℕ) (j : Fin (n+1)) :
    G y θ a (r+2) j = 2*G y θ a (r+1) j - G y θ a r j + 2*Q θ a (r+1) j := by
  have cv (l : ℕ) : Q θ a (l+2) j + Q θ a l j = (2-y j)*Q θ a (l+1) j := by
    unfold Q C
    rw [hy,pow_add,ha,pow_succ]
    push_cast
    rw [show ((l:ℝ)+2)*θ j = ((l:ℝ)+1)*θ j + θ j by ring,
        show (l:ℝ)*θ j = ((l:ℝ)+1)*θ j - θ j by ring, Real.cos_add,Real.cos_sub]
    ring_nf
    rw [ha];ring
  unfold G
  by_cases b : y j = 0
  · have h (l : ℕ) : Q θ a l j = 1 := by
      induction l using Nat.strong_induction_on with
      | h l ih =>
        match l with
        | 0 => simp [Q,C]
        | 1 => simp [Q,C]; linarith [hy j]
        | l+2 => have e := cv l; rw [b,ih l (by omega),ih (l+1) (by omega)] at e; linarith
    simp only [b,↓reduceIte,h]
    push_cast
    ring
  · simp only [if_neg b]
    field_simp
    linarith [cv r]

theorem gm (V : Spectral x m k) (hn : 0 < n) (h0 : x 0 = 0) (θ : Vec n)
    (ht : ∀ j, x j = 2-2*Real.cos (θ j)) (y : Vec n) (a : ℝ) (ha : a^2=1)
    (hy : ∀ j, y j = 2-2*a*Real.cos (θ j)) (r : ℕ) (hr : r ≤ n+1) :
    A V ∅ (G y θ a r) = if r = n+1 then a^n * P x else 0 := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 =>
      have z : G y θ a 0 = fun _ => 0 := by funext j; simp [G,Q,C]
      simp [z,A]
    | 1 =>
      have e : G y θ a 1 = fun _ => 1 := by
        funext j
        simp only [G,Q,C,Nat.cast_one,one_pow,pow_one,one_mul]
        split
        · rfl
        · next ne => rw [div_eq_iff ne,hy]; ring
      rw [e,zero V _ (by simpa),if_neg (by omega)]
    | l+2 =>
      have eq : A V ∅ (G y θ a (l+2)) =
          2*A V ∅ (G y θ a (l+1)) - A V ∅ (G y θ a l) +
          a^(l+1)*(2*A V ∅ (C θ (l+1))) := by
        unfold A
        rw [mul_sum,mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
        exact sum_congr rfl fun j _ => by rw [gs y θ a ha hy,Q]; ring
      have b := cm V h0 θ ht (l+1) ∅ (empty_subset _) (by simpa using (show l+1 ≤ n by omega))
      simp only [Nat.succ_ne_zero,↓reduceIte,card_empty,zero_add] at b
      rw [eq,ih (l+1) (by omega) (by omega),if_neg (by omega),
        ih l (by omega) (by omega),if_neg (by omega),b]
      split
      · next e => rw [e,if_pos (by omega)]; ring
      · next e => rw [if_neg (by omega)]; ring

theorem inv_at (V : Spectral x m k) (h0 : x 0 = 0) (b : ℝ) (hb : ∀ i, b ≠ x i) :
    A V ∅ (fun j => 1/(b-x j)) * (∏ i ∈ univ.erase 0, (x i-b)) = P x / b := by
  let f := fun j => 1/(b-x j)
  have e (I : Finset (Fin (n+1))) (hi : I ⊆ univ.erase 0) :
      A V ∅ f * (∏ i ∈ I, (x i-b)) = A V I f := by
    induction I using Finset.induction_on with
    | empty => simp
    | @insert a I ha ih =>
      have c : I.card < n := by
        have t := card_le_card hi
        rw [card_insert_of_notMem ha,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at t
        omega
      have v := move V I f a ha b
      have ge : (fun j => (b-x j)*f j) = fun _ => 1 := by
        funext j; unfold f; field_simp [sub_ne_zero.mpr (hb j)]
      rw [ge,zero V I c] at v
      rw [prod_insert ha,mul_left_comm,ih (subset_trans (subset_insert _ _) hi)]
      linarith
  rw [e (univ.erase 0) (Subset.refl _),full V h0]
  simp [f,h0,div_eq_mul_inv]

theorem low_sign (V : Spectral x m k) (h0 : x 0 = 0) (hx : StrictMono x) :
    A V ∅ (fun j => 1/x j) ≤ 0 := by
  let f := fun j => 1/x j
  have e (I : Finset (Fin (n+1))) (hi : I ⊆ univ.erase 0) :
      A V ∅ f * (∏ i ∈ I, x i) ≤ A V I f := by
    induction I using Finset.induction_on with
    | empty => simp
    | @insert a I ha ih =>
      obtain ⟨ua,ui⟩ := insert_subset_iff.mp hi
      have c : I.card < n := by
        have t := card_le_card hi
        rw [card_insert_of_notMem ha,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at t
        omega
      have v := move V I f a ha 0
      have ge : A V I (fun j => (0-x j)*f j) + A V I (fun _ => 1) =
          ∏ i ∈ I, x i := by
        unfold A
        rw [←sum_add_distrib,sum_eq_single 0]
        · simp [h0,f,w,s,V.dc,div_self (V.pp _).ne',factors]
        · intro j _ ne
          have p : 0 < x j := h0 ▸ hx (Fin.pos_of_ne_zero ne)
          unfold f
          field_simp
          ring
        · simp
      rw [zero V I c,add_zero,v] at ge
      have pa : 0 < x a := h0 ▸ hx (Fin.pos_of_ne_zero (mem_erase.mp ua).1)
      have pi : 0 ≤ ∏ i ∈ I, x i := prod_nonneg fun i _ => h0 ▸ hx.monotone (Fin.zero_le i)
      rw [prod_insert ha,mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (ih ui) pa.le).trans (by linarith)
  have d := e (univ.erase 0) (Subset.refl _)
  rw [full V h0,show f 0 = 0 by simp [f,h0],mul_zero] at d
  exact nonpos_of_mul_nonpos_left d (pp hx h0)

theorem parity (V : Spectral x m k) (hx : StrictMono x) (j : Fin (n+1)) :
    s V j = (-1:ℝ)^j.val := by
  let I := (univ : Finset (Fin (n+1))).erase j
  have b := CradleMean.path V 0 I (by simp [I,card_erase_of_mem])
  have e : CradleMean.F V I 0 = V.p j * s V j * factors x I j := by
    unfold CradleMean.F
    rw [sum_eq_single j]
    · simp [V.init,s]
    · intro i _ ne
      rw [factors,prod_eq_zero (show i ∈ I by simp [I,ne]) (by simp),mul_zero]
    · simp
  rw [e,Fin.val_zero] at b
  have pm : 0 < CradleMean.tailP m 0 := prod_pos fun i _ => V.hm i
  have pk : 0 < CradleMean.tailP k 0 := prod_pos fun i _ => V.hk i
  have p : 0 < s V j * factors x I j := by
    rw [← b,mul_assoc (V.p _)] at pk
    exact pos_of_mul_pos_right (pos_of_mul_pos_left pk pm.le) (V.pp _).le
  have r : {i ∈ I | i < j} = Iio j := by
    ext i; simp only [mem_filter,I,mem_erase,mem_univ,and_true,mem_Iio]
    exact and_iff_right_of_imp fun h => h.ne
  have eq : factors x I j = (-1:ℝ)^j.val * ∏ i ∈ I, |x i - x j| := by
    nth_rw 1 [← Fin.card_Iio j,←r,← prod_const]
    rw [prod_filter]
    unfold factors
    rw [←prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    rcases lt_or_gt_of_ne (mem_erase.mp hi).1 with h|h
    · rw [if_pos h,abs_of_neg (sub_neg.mpr (hx h))]; ring
    · rw [if_neg h.not_gt,abs_of_pos (sub_pos.mpr (hx h)),one_mul]
  rw [eq,←mul_assoc] at p
  have pp' := pos_of_mul_pos_left p (prod_nonneg fun i _ => abs_nonneg _)
  have q : ((-1:ℝ)^j.val)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  have t : s V j * (-1:ℝ)^j.val = 1 := by
    have d : (s V j * (-1:ℝ)^j.val)^2 = 1 := by rw [mul_pow,sp,q,one_mul]
    nlinarith
  nlinarith [sp V j,sq_nonneg (s V j - (-1:ℝ)^j.val)]


def R (m : Vec n) (k : Fin n → ℝ) := (∑ i, m i) * (∑ i, (k i)⁻¹)
def phase (V : Spectral x m k) (θ : Vec n) (j : Fin (n+1)) :=
  s V j * C θ (n+1) j

theorem with_zero (V : Spectral x m k) (f : Vec n) :
    A V ∅ f = ∑ j, w V j * s V j * f j := by simp [A,factors]

theorem lo (V : Spectral x m k) (hx : StrictMono x) (h0 : x 0 = 0) :
    2 * (∑ j, w V j / x j) ≤ R m k := by
  have b := low_sign V h0 hx
  rw [with_zero] at b
  unfold R
  rw [CradleMean.compliance V hx h0]
  have c : 2 * (∑ j, w V j / x j) ≤ 2 * (∑ j, w V j / x j) -
      2 * (∑ j, w V j * s V j * (1 / x j)) := by linarith
  refine c.trans ?_
  rw [mul_sum,mul_sum,←sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  change _ ≤ w V j * (s V j - 1)^2 / x j
  have d := sp V j
  apply le_of_eq
  rw [sub_sq,d]
  ring

theorem identity (V : Spectral x m k) (hn : 0 < n) (hx : StrictMono x) (h0 : x 0 = 0)
    (θ : Vec n) (ht : ∀ j, x j = 2-2*Real.cos (θ j)) :
    P x + R m k - ((n:ℝ)+1)^2 =
      ∑ j, 2 * w V j * (1 - phase V θ j) / x j := by
  have b := gm V hn h0 θ ht x 1 (by norm_num) (by simpa using ht) (n+1) le_rfl
  rw [with_zero,if_pos rfl,one_pow,one_mul,← sum_erase_add _ _ (mem_univ 0)] at b
  have t : w V 0 * s V 0 * G x θ 1 (n+1) 0 = ((n:ℝ)+1)^2 := by
    simp [G,h0,w,s,V.dc,div_self (V.pp _).ne']
  rw [t] at b
  unfold R
  rw [←b,CradleMean.compliance V hx h0,←sum_erase_add _ _ (mem_univ 0),
    ←sum_erase_add _ (fun j => 2 * w V j * (1 - phase V θ j) / x j) (mem_univ 0)]
  simp only [h0,div_zero,add_zero,add_right_comm _ (((n:ℝ)+1)^2) _,add_sub_cancel_right]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have p : 0 < x j := h0 ▸ hx (Fin.pos_of_ne_zero (mem_erase.mp hj).1)
  change w V j * s V j * G x θ 1 (n+1) j + w V j * (s V j-1)^2 / x j = _
  rw [G,if_neg p.ne',Q,one_pow,one_mul,phase,sub_sq,sp]
  ring

theorem up_sign (V : Spectral x m k) (hx : StrictMono x) (h0 : x 0 = 0)
    (hu : ∀ j, x j < 4) :
    0 ≤ (-1:ℝ)^n * A V ∅ (fun j => 1/(4-x j)) := by
  have b := inv_at V h0 4 fun j => (hu j).ne'
  have e : (∏ i ∈ univ.erase 0, (x i-4)) =
      (-1:ℝ)^n * ∏ i ∈ univ.erase 0, (4-x i) := by
    have e : (-1:ℝ)^n = ∏ _i ∈ (univ.erase (0 : Fin (n+1))), (-1:ℝ) := by
      simp [card_erase_of_mem]
    rw [e]
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by ring
  rw [e, ← mul_assoc,mul_comm _ ((-1:ℝ)^n)] at b
  have u := pp hx h0
  exact (pos_of_mul_pos_left (b.symm ▸ (show 0 < P x / 4 by positivity))
    (prod_nonneg fun i _ => (sub_pos.mpr (hu i)).le)).le

theorem high (V : Spectral x m k) (hn : 0 < n) (hx : StrictMono x) (h0 : x 0 = 0)
    (θ : Vec n) (ht : ∀ j, x j = 2-2*Real.cos (θ j)) (hu : ∀ j, x j < 4)
    (hc : ∀ j, 1/2 ≤ phase V θ j) :
    (∑ j, w V j / (4-x j)) ≤ P x := by
  have b := gm V hn h0 θ ht (fun j => 4-x j) (-1) (by norm_num)
    (fun j => by rw [ht]; ring) (n+1) le_rfl
  rw [with_zero,if_pos rfl] at b
  have e := congrArg (((-1:ℝ)^n) * ·) b
  have q : (-1:ℝ)^n * (-1:ℝ)^n = 1 := by rw [←mul_pow]; norm_num
  rw [←mul_assoc _ _ (P x),q,one_mul] at e
  have c := up_sign V hx h0 hu
  rw [with_zero] at c
  rw [←e]
  refine le_trans ?_ (sub_le_self _ (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) c))
  simp only [mul_sum,←sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  have g : 0 < 4-x j := sub_pos.mpr (hu j)
  have p := mul_le_mul_of_nonneg_left (hc j) (wp V j).le
  change w V j / (4 - x j) ≤ (-1:ℝ)^n * (w V j * s V j * G _ _ _ _ _) - _
  rw [G,if_neg g.ne',Q,pow_succ]
  unfold phase at p
  field_simp
  have zz := congrArg (fun t : ℝ => t * (w V j * s V j * C θ (n+1) j)) q
  linarith only [zz,p]


theorem weighted (V : Spectral x m k) (hn : 0 < n) (hx : StrictMono x) (h0 : x 0 = 0)
    (θ : Vec n) (ht : ∀ j, x j = 2-2*Real.cos (θ j)) (hu : ∀ j, x j < 4)
    (hc : ∀ j, 1/2 ≤ phase V θ j) {E : ℝ} (ep : 0 ≤ E) (es : E ≤ 1)
    (he : ∀ j, (1 - phase V θ j) * (4 - x j) ≤ E) :
    P x + R m k ≤ (1 + E) * ((n:ℝ)+1)^2 := by
  have b : P x + R m k - ((n:ℝ)+1)^2 ≤
      E/2 * (∑ j, (w V j / x j + w V j / (4-x j))) := by
    rw [identity V hn hx h0 θ ht,mul_sum]
    refine sum_le_sum fun j _ => ?_
    have g := wp V j
    have r : 0 < 4-x j := sub_pos.mpr (hu j)
    by_cases hj : j = 0
    · subst j; rw [h0]; simp only [div_zero,zero_add]; positivity
    have p : 0 < x j := h0 ▸ hx (Fin.pos_of_ne_zero hj)
    field_simp
    linarith only [he j]
  rw [sum_add_distrib] at b
  have d := high V hn hx h0 θ ht hu hc
  have l := lo V hx h0
  have t : (∑ j, w V j / x j) + (∑ j, w V j / (4-x j)) ≤ P x + R m k := by
    have p : 0 ≤ ∑ j, w V j / x j :=
      sum_nonneg fun j _ => div_nonneg (wp V j).le (h0 ▸ hx.monotone (Fin.zero_le j))
    linarith
  have v := b.trans (mul_le_mul_of_nonneg_left t (by positivity))
  have z : P x + R m k ≤ 2 * ((n:ℝ)+1)^2 := by
    have r : 0 ≤ R m k := mul_nonneg (sum_nonneg fun i _ => (V.hm i).le)
      (sum_nonneg fun i _ => (inv_pos.mpr (V.hk i)).le)
    nlinarith only [v, mul_le_mul_of_nonneg_right es (add_nonneg (pp hx h0).le r)]
  linarith only [v,mul_le_mul_of_nonneg_left z ep]

end
end CradleWave

theorem spring_chain_spectral_phase_bound {n : ℕ} {x m : Fin (n+1) → ℝ} {k : Fin n → ℝ}
    (V : CradleCuts.Spectral x m k) (hn : 0 < n) (hx : StrictMono x) (h0 : x 0 = 0)
    (θ : Fin (n+1) → ℝ) (ht : ∀ j, x j = 2-2*Real.cos (θ j)) (hu : ∀ j, x j < 4)
    (hc : ∀ j, 1/2 ≤ V.v (Fin.last n) j * Real.cos (((n+1:ℕ):ℝ)*θ j))
    {E : ℝ} (ep : 0 ≤ E) (es : E ≤ 1)
    (he : ∀ j, (1 - V.v (Fin.last n) j * Real.cos (((n+1:ℕ):ℝ)*θ j)) * (4-x j) ≤ E) :
    (∏ j ∈ Finset.univ.erase 0, x j) + (∑ i, m i)*(∑ i, (k i)⁻¹) ≤
      (1 + E) * ((n:ℝ)+1)^2 := by
  exact CradleWave.weighted V hn hx h0 θ ht hu hc ep es he
