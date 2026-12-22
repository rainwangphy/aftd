import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.Op4040OddOrderLift
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# op4040_endpoint_positive

Topic: combinatorics   Node: ce9503789577

Provenance: original. Related work: OP-4040, IN-2573. Toward unrestricted transfer of the ordinary spherical design LP of arXiv:2612.00830 to the question in arXiv:2612.17520. Endpoint case of the test function problem at even strength, compare https://pure.tue.nl/ws/portalfiles/portal/2152866/200210490.pdf sections 3.5 and 3.8, and https://www.math.vanderbilt.edu/saffeb/texts/253.pdf Conjecture 4.8 and Theorem 4.11. Experiments 73726–73738 and 73891.

For positive integer n and integer dimension d≥1024 n², let any finite family of nodes in [−1,1] with nonnegative weights summing to one be supported where the normalized spherical zonal terms Z_{n+1} and Z_n in dimension d agree. Assume the weighted mean of every Z_k with 1≤k≤2n vanishes. Then for every integer k>2n the weighted mean of Z_k is strictly positive.
-/

open Finset ZonalShift
namespace DesignEndpoint
set_option maxHeartbeats 2300000
set_option maxRecDepth 4600

lemma frac (d i : ℕ) (hd : 2 ≤ d) :
    0 ≤ 1-up d i ∧ 1-up d i ≤ (i:ℝ)/d ∧ (0 < i → 1/((i:ℝ)*2+d) ≤ 1-up d i) := by
  have dr : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have dp : 0 < (d:ℝ) := by linarith
  rcases i with _|i
  · simp [up]
  have ir : 1 ≤ ((i+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ i+1 by omega)
  have dn : 0 < 2*((i+1:ℕ):ℝ)+d-2 := by linarith
  have e : 1-up d (i+1) = ((i+1:ℕ):ℝ)/(2*((i+1:ℕ):ℝ)+d-2) := by
    rw [up,if_neg (by omega : i+1 ≠ 0)]
    rw [sub_eq_iff_eq_add,← add_div,eq_div_iff dn.ne']
    ring
  rw [e]
  refine ⟨by positivity,div_le_div_of_nonneg_left (by positivity) dp (by linarith),fun _ => ?_⟩
  exact div_le_div₀ (by positivity) ir dn (by linarith)

lemma large (d n : ℕ) (h : 1024*n^2 ≤ d) (hn : 1 ≤ n) :
    2 ≤ d ∧ 2*n ≤ d ∧ 1024*(n:ℝ)^2 ≤ d := by
  have e : n ≤ n^2 := by nlinarith
  exact ⟨by omega,by omega,by exact_mod_cast h⟩

lemma small (d n k : ℕ) (h : 1024*n^2 ≤ d) (hn : 1 ≤ n) (hk : k ≤ 8*n) :
    1-up d k ≤ 1/(128*(n:ℝ)) ∧ 3/4 ≤ up d k := by
  obtain ⟨hd,_,dr⟩ := large d n h hn
  have nr : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have kp : (k:ℝ) ≤ 8*n := by exact_mod_cast hk
  have b : 1-up d k ≤ 1/(128*(n:ℝ)) := by
    apply (frac d k hd).2.1.trans
    rw [div_le_div_iff₀ dp (by positivity)]
    nlinarith only [dr,mul_le_mul_of_nonneg_right kp (Nat.cast_nonneg (α:=ℝ) n),sq_nonneg (n:ℝ)]
  have v : 1/(128*(n:ℝ)) ≤ 1/4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  exact ⟨b,by linarith⟩

noncomputable def pair {α : Type*} (d : ℕ) (s : Finset α) (w z : α → ℝ) (k i : ℕ) :=
  ∑ a ∈ s, w a * (spherical_zonal_term d k (z a)*spherical_zonal_term d i (z a))

lemma exchange {α : Type*} (d : ℕ) (hd : 2 ≤ d) (s : Finset α) (w z : α → ℝ) (k i : ℕ) :
    up d k*pair d s w z (k+1) i + (1-up d k)*pair d s w z (k-1) i =
      up d i*pair d s w z k (i+1) + (1-up d i)*pair d s w z k (i-1) := by
  simp only [pair,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  linear_combination w a * spherical_zonal_term d k (z a) * mulZ d i hd (z a)
    - w a * spherical_zonal_term d i (z a) * mulZ d k hd (z a)

lemma start {α : Type*} (d n : ℕ) (hn : 1 ≤ n) (h : 1024*n^2 ≤ d)
    (s : Finset α) (w z : α → ℝ) (hw : ∑ a ∈ s, w a=1)
    (hu : ∀ k : ℕ, 1 ≤ k → k ≤ 2*n → (∑ a ∈ s, w a*spherical_zonal_term d k (z a))=0) :
    (∀ i k : ℕ, i < k → k+i ≤ 2*n → pair d s w z k i=0) ∧
    (1/(2*(d:ℝ)))^n ≤ pair d s w z n n := by
  obtain ⟨hd,h2,_⟩ := large d n h hn
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have orth : ∀ i k : ℕ, i < k → k+i ≤ 2*n → pair d s w z k i=0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro k ki kn
      cases i with
      | zero =>
        simpa [pair,(spherical_zonal_term_one d 0 hd).2] using hu k ki (by omega)
      | succ i =>
        have v := exchange d hd s w z k i
        rw [ih i (by omega) (k+1) (by omega) (by omega),
          ih i (by omega) (k-1) (by omega) (by omega),
          ih (i-1) (by omega) k (by omega) (by omega)] at v
        exact (mul_eq_zero.mp (show up d i *pair d s w z k (i+1) = 0 by linarith only [v])).resolve_left
          (ups d i hd).1.ne'
  refine ⟨orth,?_⟩
  suffices ∀ j : ℕ, j ≤ n → (1/(2*(d:ℝ)))^j ≤ pair d s w z j j from this n le_rfl
  intro j
  induction j with
  | zero => intro; simp [pair,(spherical_zonal_term_one d 0 hd).2,hw]
  | succ i ih =>
    intro hi
    have t := exchange d hd s w z (i+1) i
    rw [orth i (i+1+1) (by omega) (by omega),Nat.add_sub_cancel,
      orth (i-1) (i+1) (by omega) (by omega)] at t
    have dd : (2:ℝ)*((i+1:ℕ):ℝ) ≤ d := by exact_mod_cast (show 2*(i+1)≤d by omega)
    have b : 1/(2*(d:ℝ)) ≤ 1-up d (i+1) := by
      apply le_trans _ ((frac d (i+1) hd).2.2 (by omega))
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    rw [pow_succ]
    apply le_of_mul_le_mul_left _ (ups d i hd).1
    have v := mul_le_mul (ih (by omega)) b (by positivity) (by exact (show 0 ≤ (1/(2*(d:ℝ)))^i by positivity).trans (ih (by omega)))
    linarith only [t,v,mul_le_mul_of_nonneg_right (ups d i hd).2
      (show 0 ≤ (1/(2*(d:ℝ)))^i*(1/(2*(d:ℝ))) by positivity)]
end DesignEndpoint

open Finset ZonalShift
namespace DesignEndpoint
set_option maxHeartbeats 2400000

lemma perturb (A B D C x y u E h : ℝ) (hd : 0 < D)
    (hc : 0 ≤ C ∧ C ≤ D) (ha : 3/4 ≤ A) (ha1 : A ≤ 1) (hb : 0 ≤ B) (hh : 0 ≤ h)
    (ha' : 1-A ≤ h/8) (hb' : B ≤ h/8) (he : E ≤ 1/2)
    (hx : |x-C| ≤ E*D) (hy : -D/2 ≤ y ∧ y ≤ 3*D/2)
    (hu : -D/2 ≤ u ∧ u ≤ 3*D/2) :
    |(1-B)*x + B*y - (1-A)*u - A*C| ≤ A*((E+h)*D) := by
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  have hy1 : -2*D ≤ y-x := by linarith only [hy.1,h2,hc.2,mul_le_mul_of_nonneg_right he hd.le]
  have hy2 : y-x ≤ 2*D := by linarith only [hy.2,h1,hc.1,mul_le_mul_of_nonneg_right he hd.le]
  have hu1 : -2*D ≤ x-u := by linarith only [hu.2,h1,hc.1,mul_le_mul_of_nonneg_right he hd.le]
  have hu2 : x-u ≤ 2*D := by linarith only [hu.1,h2,hc.2,mul_le_mul_of_nonneg_right he hd.le]
  have hs : 0 ≤ 1-A := by linarith
  have s : (B+(1-A))*(2*D) ≤ A*(h*D) := by
    apply le_trans (b:=3/4*(h*D)) _ (mul_le_mul_of_nonneg_right ha (by positivity))
    linarith only [mul_nonneg hh hd.le,mul_le_mul_of_nonneg_right ha' hd.le,mul_le_mul_of_nonneg_right hb' hd.le]
  apply abs_le.mpr
  constructor
  · linarith only [s,mul_le_mul_of_nonneg_left h1 (show 0≤A by linarith),
      mul_le_mul_of_nonneg_left hy1 hb,mul_le_mul_of_nonneg_left hu1 hs]
  · linarith only [s,mul_le_mul_of_nonneg_left h2 (show 0≤A by linarith),
      mul_le_mul_of_nonneg_left hy2 hb,mul_le_mul_of_nonneg_left hu2 hs]

noncomputable def wave (n k i : ℕ) (D : ℝ) :=
  if 2*n+1 ≤ k+i ∨ k=n ∧ i=n then D else 0

lemma transport {α : Type*} (d n : ℕ) (hn : 1 ≤ n) (h : 1024*n^2 ≤ d)
    (s : Finset α) (w z : α → ℝ)
    (hz : ∀ a ∈ s, spherical_zonal_term d (n+1) (z a)=spherical_zonal_term d n (z a))
    (orth : ∀ i k : ℕ, i < k → k+i ≤ 2*n → pair d s w z k i=0)
    (D : ℝ) (hd : 0 < D) (eq : pair d s w z n n=D)
    (k : ℕ) (kn : n ≤ k) (km : k ≤ 8*n) (i : ℕ) (hi : i ≤ n) :
    |pair d s w z k i-wave n k i D| ≤ (((k:ℝ)-n)*(1/(16*(n:ℝ))))*D := by
  have hd' := (large d n h hn).1
  have nr : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have row (j) : pair d s w z (n+1) j=pair d s w z n j := by
    refine sum_congr rfl fun a ha => ?_
    rw [hz _ ha]
  have col (j) : pair d s w z j (n+1)=pair d s w z j n := by
    refine sum_congr rfl fun a ha => ?_
    rw [hz _ ha]
  induction k using Nat.strong_induction_on generalizing i with
  | h k ih =>
    have kr : (n:ℝ) ≤ k := by exact_mod_cast kn
    have base : 0 ≤ ((k:ℝ)-n)*(1/(16*(n:ℝ)))*D := by
      have := sub_nonneg.mpr kr
      positivity
    rcases eq_or_lt_of_le kn with rfl|kn'
    · rcases eq_or_lt_of_le hi with rfl|hi
      · simpa [wave,eq] using base
      · rw [orth _ _ hi (by omega),wave,if_neg (by omega),sub_zero,abs_zero];exact base
    by_cases ke : k=n+1
    · rw [ke,row]
      rcases eq_or_lt_of_le hi with ie|ie
      · rw [ie,eq,wave,if_pos (by omega),sub_self,abs_zero]
        rwa [ke] at base
      · rw [orth _ _ ie (by omega),wave,if_neg (by omega),sub_zero,abs_zero]
        rwa [ke] at base
    have half (j : ℕ) (j8 : j ≤ 8*n) : ((j:ℝ)-n)*(1/(16*(n:ℝ))) ≤ 1/2 := by
      rw [←mul_div_assoc,div_le_iff₀ (by positivity)] <;> linarith [show (j:ℝ) ≤ 8*n by exact_mod_cast j8]
    have bd (j l : ℕ) (jn : n ≤ j) (jk : j < k) (ln : l ≤ n) :
        -D/2 ≤ pair d s w z j l ∧ pair d s w z j l ≤ 3*D/2 := by
      obtain ⟨p,q⟩ := abs_le.mp (ih j jk jn (by omega) l ln)
      have b := mul_le_mul_of_nonneg_right (half j (by omega)) hd.le
      unfold wave at p q
      split at p <;> split at q <;> constructor <;> linarith
    cases k with
    | zero => omega
    | succ k =>
      let j := min (i+1) n
      have jj : j ≤ n := min_le_right _ _
      have je : pair d s w z k (i+1)=pair d s w z k j := by
        rcases eq_or_lt_of_le hi with rfl|hi
        · rw [col];simp [j]
        · rw [show j=i+1 from min_eq_left (by omega)]
      have wv : wave n k j D=wave n (k+1) i D := by
        unfold wave j
        split <;> split <;> first | rfl | omega
      have bv : 1/(128*(n:ℝ))=1/(16*(n:ℝ))/8 := by field_simp <;> ring
      have hx := ih k (by omega) (by omega) (by omega) j jj
      rw [wv] at hx
      have su := small d n k h hn (by omega)
      have si := small d n i h hn (by omega)
      have v := perturb (up d k) (1-up d i) D (wave n (k+1) i D) _ _ _ _ (1/(16*(n:ℝ)))
        hd (by unfold wave;split <;> constructor <;> linarith) su.2 (ups d k hd').2 (frac d i hd').1
        (by positivity) (su.1.trans_eq bv) (si.1.trans_eq bv) (half k (by omega)) hx
        (bd k (i-1) (by omega) (by omega) (by omega)) (bd (k-1) i (by omega) (by omega) hi)
      have ev := exchange d hd' s w z k i
      rw [je] at ev
      rw [show 1-(1-up d i)=up d i by ring,←ev,add_sub_cancel_right,←mul_sub,abs_mul,
        abs_of_pos (ups d k hd').1] at v
      push_cast
      rw [show ((k:ℝ)+1-n)*(1/(16*(n:ℝ)))=((k:ℝ)-n)*(1/(16*(n:ℝ)))+1/(16*(n:ℝ)) by ring]
      exact le_of_mul_le_mul_left v (ups d k hd').1
end DesignEndpoint

open Finset ZonalShift
namespace DesignEndpoint
set_option maxHeartbeats 2400000
set_option maxRecDepth 4600

lemma outside (d n : ℕ) (hn : 1 ≤ n) (h : 1024*n^2 ≤ d)
    (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1/4) (hr2 : r^2=64*(n:ℝ)/d)
    (z : ℝ) (hz : r/2 ≤ z) (hz' : z < 1) :
    0 < spherical_zonal_term d (n+1) z ∧
      spherical_zonal_term d (n+1) z < spherical_zonal_term d n z := by
  obtain ⟨hd,_,_⟩ := large d n h hn
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have step (i : ℕ) (hi : i ≤ n)
      (p : 0 < spherical_zonal_term d i z)
      (q : r/4*spherical_zonal_term d (i-1) z ≤ spherical_zonal_term d i z)
      (s : spherical_zonal_term d i z ≤ spherical_zonal_term d (i-1) z) :
      0 < spherical_zonal_term d (i+1) z ∧
      r/4*spherical_zonal_term d i z ≤ spherical_zonal_term d (i+1) z ∧
      spherical_zonal_term d (i+1) z < spherical_zonal_term d i z := by
    have b : 1-up d i ≤ r^2/64 := by
      rw [hr2,show 64*(n:ℝ)/d/64=n/(d:ℝ) by field_simp]
      exact (frac d i hd).2.1.trans (div_le_div_of_nonneg_right (by exact_mod_cast hi) dp.le)
    have u := mul_le_mul_of_nonneg_right b (p.le.trans s)
    have t := mul_le_mul_of_nonneg_left q hr.le
    have l : r/4*spherical_zonal_term d i z ≤ spherical_zonal_term d (i+1) z := by
      apply le_of_mul_le_mul_left _ (ups d i hd).1
      linarith only [u,t,mulZ d i hd z,mul_le_mul_of_nonneg_right hz p.le,
        mul_le_mul_of_nonneg_right (ups d i hd).2 (show 0 ≤ r/4*spherical_zonal_term d i z by positivity),
        mul_pos hr p]
    refine ⟨lt_of_lt_of_le (by positivity) l,l,?_⟩
    apply lt_of_mul_lt_mul_left _ (ups d i hd).1.le
    linarith only [mulZ d i hd z,mul_le_mul_of_nonneg_left s (frac d i hd).1,
      mul_lt_mul_of_pos_right hz' p]
  have v (i : ℕ) (hi : i ≤ n) :
      0 < spherical_zonal_term d i z ∧
      r/4*spherical_zonal_term d (i-1) z ≤ spherical_zonal_term d i z ∧
      spherical_zonal_term d i z ≤ spherical_zonal_term d (i-1) z := by
    induction i with
    | zero =>
      simp [(spherical_zonal_term_one d 0 hd).2];linarith
    | succ i ih =>
      obtain ⟨p,q,s⟩ := ih (by omega)
      obtain ⟨p',q',s'⟩ := step i (by omega) p q s
      exact ⟨p',q',s'.le⟩
  obtain ⟨p,q,s⟩ := v n le_rfl
  obtain ⟨p',_,s'⟩ := step n le_rfl p q s
  exact ⟨p',s'⟩

lemma location (d n : ℕ) (hn : 1 ≤ n) (h : 1024*n^2 ≤ d)
    (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1/4) (hr2 : r^2=64*(n:ℝ)/d)
    (z : ℝ) (hz : |z| ≤ 1) (he : spherical_zonal_term d (n+1) z=spherical_zonal_term d n z) :
    z=1 ∨ |z| ≤ r/2 := by
  have hd := (large d n h hn).1
  by_cases e : z=1
  · exact .inl e
  right
  by_contra! big
  rcases lt_or_ge z 0 with zn|zp
  · rw [abs_of_neg zn] at big
    have pos : 0 < spherical_zonal_term d (n+1) (-z) ∧ 0 < spherical_zonal_term d n (-z) := by
      rcases (show -z ≤ 1 by linarith [(abs_le.mp hz).1]).eq_or_lt with hl|hl
      · rw [hl,(spherical_zonal_term_one d (n+1) hd).1,(spherical_zonal_term_one d n hd).1]
        norm_num
      obtain ⟨a,b⟩ := outside d n hn h r hr hr' hr2 (-z) big.le hl
      exact ⟨a,a.trans b⟩
    have ea := parity d (n+1) hd z
    have eb := parity d n hd z
    rw [he] at ea
    split at ea <;> split at eb <;> first | omega | linarith
  rw [abs_of_nonneg zp] at big
  exact (outside d n hn h r hr hr' hr2 z big.le (lt_of_le_of_ne (abs_le.mp hz).2 e)).2.ne he
end DesignEndpoint

open Finset ZonalShift
namespace DesignEndpoint
set_option maxHeartbeats 2400000
set_option maxRecDepth 4600

lemma decay (d n : ℕ) (hn : 1 ≤ n) (h : 1024*n^2 ≤ d)
    (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1/4) (hr2 : r^2=64*(n:ℝ)/d)
    (z : ℝ) (hz : |z| ≤ r/2) (k : ℕ) (hk : k ≤ 8*n+1) :
    |spherical_zonal_term d k z| ≤ r^k := by
  obtain ⟨hd,_,_⟩ := large d n h hn
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0<d by omega)
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [(spherical_zonal_term_one d 0 hd).2]
    | succ i =>
      have b : 1-up d i ≤ r^2/8 := by
        rw [hr2,show 64*(n:ℝ)/d/8=8*n/(d:ℝ) by field_simp <;> ring]
        exact (frac d i hd).2.1.trans (div_le_div_of_nonneg_right
          (by exact_mod_cast (show i ≤ 8*n by omega)) dp.le)
      have t : (1-up d i)* |spherical_zonal_term d (i-1) z| ≤ r^(i+1)/8 := by
        by_cases ie : i=0
        · simp [ie,up];positivity
        apply (mul_le_mul b (ih (i-1) (by omega) (by omega)) (abs_nonneg _) (by positivity)).trans
        rw [show i+1=2+(i-1) by omega,pow_add]
        exact le_of_eq (by ring)
      have q : |z*spherical_zonal_term d i z| ≤ r^(i+1)/2 := by
        rw [abs_mul,pow_succ]
        exact (mul_le_mul hz (ih i (by omega) (by omega)) (abs_nonneg _) (by positivity)).trans_eq
          (by ring)
      have u := abs_sub (z*spherical_zonal_term d i z) ((1-up d i)*spherical_zonal_term d (i-1) z)
      rw [sub_eq_of_eq_add (mulZ d i hd z),abs_mul,abs_of_pos (ups d i hd).1,
        abs_mul (1-up d i),abs_of_nonneg (frac d i hd).1] at u
      apply le_of_mul_le_mul_left _ (ups d i hd).1
      linarith only [u,t,q,mul_le_mul_of_nonneg_right (small d n i h hn (by omega)).2
        (show 0 ≤ r^(i+1) by positivity),show 0 < r^(i+1) by positivity]

lemma tail (d n : ℕ) (hn : 1 ≤ n) (h : 1024*n^2 ≤ d)
    (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1/4) (hr2 : r^2=64*(n:ℝ)/d)
    (z : ℝ) (hz : |z| ≤ r/2) (k : ℕ) (hk : 8*n ≤ k) :
    |spherical_zonal_term d k z| ≤ 4*r^(8*n) := by
  have hd := (large d n h hn).1
  let Z := fun i => spherical_zonal_term d i z
  let E := fun i : ℕ => (1-z^2)*Z (i+1)^2+(Z i-z*Z (i+1))^2
  let R := r^(8*n)
  have rp : 0 < R := by unfold R; positivity
  have mono : Antitone E := by
    apply antitone_nat_of_succ_le
    intro i
    let j := i+1
    have hj : 1-up d j ≤ up d j := by
      rw [up,if_neg (by unfold j;omega : j ≠ 0)]
      have dr : 2 ≤ (d:ℝ) := by exact_mod_cast hd
      have jr : 0 < (j:ℝ) := by unfold j; positivity
      have v := (le_div_iff₀ (show 0 < 2*(j:ℝ)+d-2 by linarith)).mpr
        (show 1/2*(2*(j:ℝ)+d-2) ≤ (j:ℝ)+d-2 by linarith)
      linarith only [v]
    have eq : up d j * (Z (j+1)-z*Z j) = -(1-up d j)*(Z i-z*Z j) := by
      have f := mulZ d (i+1) hd z
      rw [Nat.add_sub_cancel] at f
      unfold Z j
      linear_combination -f
    have e : |Z (j+1)-z*Z j| ≤ |Z i-z*Z j| := by
      apply le_of_mul_le_mul_left _ (ups d j hd).1
      have v := congrArg abs eq
      rw [abs_mul,abs_of_pos (ups d j hd).1,abs_mul,abs_neg,abs_of_nonneg (frac d j hd).1] at v
      rw [v]
      exact mul_le_mul_of_nonneg_right hj (abs_nonneg _)
    change (1-z^2)*Z (j+1)^2+(Z j-z*Z (j+1))^2 ≤ (1-z^2)*Z j^2+(Z i-z*Z j)^2
    linarith only [sq_le_sq.mpr e]
  have b : |Z (8*n)| ≤ R := decay d n hn h r hr hr' hr2 z hz _ (by omega)
  have a : |Z (8*n+1)| ≤ R := by
    refine (decay d n hn h r hr hr' hr2 z hz _ le_rfl).trans ?_
    rw [pow_succ]
    change R*r ≤ R
    nlinarith only [rp,hr']
  have c : |z*Z (8*n+1)| ≤ R := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul (show |z| ≤ 1 by linarith) a (abs_nonneg _) zero_le_one
  have e0 : E (8*n) ≤ 5*R^2 := by
    unfold E
    have v : |Z (8*n)-z*Z (8*n+1)| ≤ 2*R := (abs_sub _ _).trans (by linarith)
    have a2 := sq_le_sq.mpr (a.trans (le_abs_self R))
    have v2 := sq_le_sq.mpr (v.trans (le_abs_self (2*R)))
    linarith only [a2,v2,mul_nonneg (sq_nonneg z) (sq_nonneg (Z (8*n+1)))]
  rcases eq_or_lt_of_le hk with h0|h0
  · rw [←h0]; exact b.trans (by linarith)
  cases k with
  | zero => omega
  | succ k =>
    have t := (mono (show 8*n ≤ k by omega)).trans e0
    have z2 : z^2 ≤ 1/2 := by
      nlinarith only [sq_le_sq.mpr (show |z| ≤ |(1/4:ℝ)| from le_trans (by linarith) (le_abs_self _))]
    change |Z (k+1)| ≤ 4*R
    rw [←abs_of_pos (show 0 < 4*R by positivity),←sq_le_sq]
    unfold E at t
    linarith only [t,sq_nonneg (Z k-z*Z (k+1)),mul_le_mul_of_nonneg_right z2
      (sq_nonneg (Z (k+1))),sq_nonneg R]
end DesignEndpoint

open Finset ZonalShift
namespace DesignEndpoint
set_option maxHeartbeats 2600000

lemma size (d n : ℕ) (hn : 1 ≤ n) (h : 1024*n^2 ≤ d) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/4 ∧ r^2=64*(n:ℝ)/d ∧ 32*r^(8*n) ≤ (1/(2*(d:ℝ)))^n := by
  obtain ⟨hd,_,dr⟩ := large d n h hn
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have nr : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  let r := Real.sqrt (64*(n:ℝ)/d)
  have hr : 0 < r := by unfold r; positivity
  have sq : r^2=64*(n:ℝ)/d := Real.sq_sqrt (by positivity)
  have small : r ≤ 1/4 := by
    have q : 64*(n:ℝ)/d ≤ 1/16 := (div_le_iff₀ dp).mpr (by nlinarith only [dr,nr])
    nlinarith only [q,sq]
  have rr : r^8 = (64*(n:ℝ)/d)^4 := by rw [←sq];ring
  have power : 32*r^8 ≤ 1/(2*(d:ℝ)) := by
    rw [rr]
    have cub := pow_le_pow_left₀ (show 0 ≤ 1024*(n:ℝ)^2 by positivity) dr 3
    have pn : (n:ℝ)^4 ≤ n^6 := pow_le_pow_right₀ nr (by norm_num)
    field_simp
    linarith only [cub,pn,show 0 < (n:ℝ)^4 by positivity]
  refine ⟨r,hr,small,sq,?_⟩
  apply le_trans _ (pow_le_pow_left₀ (by positivity) power n)
  rw [pow_mul,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ) ≤ 32 by norm_num) hn

lemma early {α : Type*} (d n : ℕ) (hn : 1 ≤ n) (h : 1024*n^2 ≤ d)
    (s : Finset α) (w z : α → ℝ) (hw : ∑ a ∈ s, w a=1)
    (hz : ∀ a ∈ s, spherical_zonal_term d (n+1) (z a)=spherical_zonal_term d n (z a))
    (hu : ∀ k : ℕ, 1 ≤ k → k ≤ 2*n → (∑ a ∈ s, w a*spherical_zonal_term d k (z a))=0)
    (k : ℕ) (hk : 2*n < k) (km : k ≤ 8*n) :
    (1/(2*(d:ℝ)))^n /2 ≤ ∑ a ∈ s, w a*spherical_zonal_term d k (z a) := by
  have hd := (large d n h hn).1
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have nr : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨orth,dd⟩ := start d n hn h s w z hw hu
  have pos := lt_of_lt_of_le (by positivity) dd
  have v := transport d n hn h s w z hz orth _ pos rfl k (by omega) km 0 (by omega)
  rw [wave,if_pos (by omega)] at v
  have e : pair d s w z k 0=∑ a ∈ s, w a*spherical_zonal_term d k (z a) := by
    simp [pair,(spherical_zonal_term_one d 0 hd).2]
  rw [e] at v
  have q : ((k:ℝ)-n)*(1/(16*(n:ℝ))) ≤ 1/2 := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [show (k:ℝ) ≤ 8*n by exact_mod_cast km]
  linarith only [dd,(abs_le.mp v).1,mul_le_mul_of_nonneg_right q pos.le]
end DesignEndpoint

open Finset in
theorem op4040_endpoint_positive {α : Type*} (d n : ℕ) (hn : 1 ≤ n) (h : 1024*n^2 ≤ d)
    (s : Finset α) (w z : α → ℝ) (hw : ∑ a ∈ s, w a=1)
    (hp : ∀ a ∈ s, 0 ≤ w a ∧ |z a| ≤ 1)
    (hz : ∀ a ∈ s, spherical_zonal_term d (n+1) (z a)=spherical_zonal_term d n (z a))
    (hu : ∀ k : ℕ, 1 ≤ k → k ≤ 2*n → (∑ a ∈ s, w a*spherical_zonal_term d k (z a))=0)
    (k : ℕ) (hk : 2*n < k) :
    0 < ∑ a ∈ s, w a*spherical_zonal_term d k (z a) := by
  classical
  have hd := (DesignEndpoint.large d n h hn).1
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0<d by omega)
  rcases le_or_gt k (8*n) with km|km
  · exact lt_of_lt_of_le (by positivity) (DesignEndpoint.early d n hn h s w z hw hz hu k hk km)
  obtain ⟨r,hr,hr',sq,low⟩ := DesignEndpoint.size d n hn h
  have gap : ∑ a ∈ s, w a*spherical_zonal_term d (8*n) (z a) ≤
      ∑ a ∈ s, w a*spherical_zonal_term d k (z a) + 8*r^(8*n) := by
    nth_rw 1 [show 8*r^(8*n) = ∑ a ∈ s, w a*(8*r^(8*n)) by rw [←sum_mul,hw,one_mul]]
    rw [←sum_add_distrib]
    refine sum_le_sum fun a ha => ?_
    rw [←mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hp a ha).1
    rcases DesignEndpoint.location d n hn h r hr hr' sq _ (hp a ha).2 (hz a ha) with e|b
    · rw [e,(spherical_zonal_term_one d _ hd).1,(spherical_zonal_term_one d _ hd).1]
      exact le_add_of_nonneg_right (by positivity)
    have L := DesignEndpoint.tail d n hn h r hr hr' sq (z a) b
    linarith only [(abs_le.mp (L k km.le)).1,(abs_le.mp (L (8*n) le_rfl)).2]
  linarith only [DesignEndpoint.early d n hn h s w z hw hz hu (8*n) (by omega) le_rfl,
    gap,low,show 0 < r^(8*n) by positivity]
