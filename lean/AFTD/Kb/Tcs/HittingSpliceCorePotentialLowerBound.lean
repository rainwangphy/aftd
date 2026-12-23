import AFTD.Prelude
import AFTD.Kb.Tcs.HittingSpliceDenseCorePotentialBound
import AFTD.Kb.Tcs.HittingSpliceCorePotentialLowerBoundSmallCore

/-!
# hitting_splice_core_potential_lower_bound

Topic: graphs   Node: 954a9baa6ea6

Provenance: helper lemma. Arithmetic step toward the pendant-arm splice for OP-2435, arXiv:2611.34295, Section 3.

Let positive integers a ≤ b and m0 be given. Put t=a+b and M=m0+t. For s and i natural, write Q_s(i)=(i+1)(M−2s+i+1), and for rational x put C(x)=Mab+∑_{0≤i<t}|x−Q_t(i)|−∑_{0≤i<a}|x−Q_a(i)|−∑_{0≤i<b}|x−Q_b(i)|. If t<m0 or the rational z is nonnegative, then C(z) is at least the smaller of C(0) and ab(2t+1).
-/

open Finset
set_option maxHeartbeats 1400000

namespace SplicePrefix

private def offset (c : ℚ) (i : ℕ) : ℚ := ((i:ℚ)+1)*(c+((i:ℚ)+1))

private lemma total (c : ℚ) (n : ℕ) :
    ∑ i ∈ range n, offset c i =
      c*n*((n:ℚ)+1)/2 + (n:ℚ)*(n+1)*(2*n+1)/6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    unfold offset
    push_cast
    ring

private lemma absorb (k b x y : ℚ) (hk : 0 ≤ k) (hkb : k ≤ b)
    (hy : 0 ≤ y) (hyb : y ≤ b) (hx : k ≤ 2*x) :
    k^3/4 ≤ k*x*y + (b-y)*x^2 := by
  have h : k^2/4 ≤ x^2 := by nlinarith [sq_nonneg (2*x-k)]
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hyb),
    mul_le_mul_of_nonneg_left hx (mul_nonneg hk hy),
    mul_le_mul_of_nonneg_left hkb (sq_nonneg k),
    mul_nonneg (sq_nonneg k) hy]

-- The difference of the two old prefix sums and the signed new one.
-- One of the two prefix lengths is at least k/2.
private lemma surplus (k a b x y : ℚ) (hk : 0 ≤ k) (ha : k ≤ a) (hb : k ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxa : x ≤ a) (hyb : y ≤ b) (hd : k ≤ x+y) :
    k^3/4 ≤ (k+1)*x*y + (a-x)*y*(y+1) + (b-y)*x*(x+1) := by
  have ax := sub_nonneg.mpr hxa
  have by' := sub_nonneg.mpr hyb
  rcases le_total x y with h|h
  · linarith only [absorb k a y x hk ha hx hxa (by linarith),
      mul_nonneg hx hy, mul_nonneg ax hy, mul_nonneg by' (mul_nonneg hx (by linarith : 0 ≤ x+1))]
  · linarith only [absorb k b x y hk hb hy hyb (by linarith),
      mul_nonneg hx hy, mul_nonneg by' hx, mul_nonneg ax (mul_nonneg hy (by linarith : 0 ≤ y+1))]

private lemma prefix_bound (a b k x y : ℕ) (hka : k ≤ a) (hkb : k ≤ b)
    (hxa : x ≤ a) (hyb : y ≤ b) :
    (∑ i ∈ range (x+y), max (offset (-(k:ℚ)) i) 0) ≤
      (∑ i ∈ range x, offset (2*(b:ℚ)-k) i) + ∑ i ∈ range y, offset (2*(a:ℚ)-k) i := by
  have ka : (k:ℚ) ≤ a := by exact_mod_cast hka
  have kb : (k:ℚ) ≤ b := by exact_mod_cast hkb
  by_cases hd : x+y ≤ k
  · have e : (∑ i ∈ range (x+y), max (offset (-(k:ℚ)) i) 0) = 0 := by
      refine sum_eq_zero fun i hi => max_eq_right ?_
      have h : (i:ℚ)+1 ≤ k := by exact_mod_cast (mem_range.mp hi).trans_le hd
      unfold offset
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    rw [e]
    have l : 0 ≤ 2*(b:ℚ)-k := by linarith
    have r : 0 ≤ 2*(a:ℚ)-k := by linarith
    unfold offset
    positivity
  have hkd : k ≤ x+y := by omega
  -- At most k offsets need truncating, each at cost at most k^2/4.
  have cost : (∑ i ∈ range (x+y), max (offset (-(k:ℚ)) i) 0)
      ≤ (∑ i ∈ range (x+y), offset (-(k:ℚ)) i) + (k:ℚ)^3/4 := by
    let f := fun i => max (offset (-(k:ℚ)) i) 0 - offset (-(k:ℚ)) i
    have e : (∑ i ∈ range (x+y), f i) = ∑ i ∈ range k, f i := by
      symm
      apply sum_subset (range_mono hkd)
      intro i _ hi
      have h : (k:ℚ) ≤ i := by exact_mod_cast le_of_not_gt (fun h => hi (mem_range.mpr h))
      have hn : 0 ≤ offset (-(k:ℚ)) i := by
        unfold offset
        exact mul_nonneg (by positivity) (by linarith)
      simp [f,max_eq_left hn]
    have h : (∑ i ∈ range k, f i) ≤ ∑ _i ∈ range k, (k:ℚ)^2/4 := by
      refine sum_le_sum fun i _ => ?_
      dsimp [f,offset]
      rw [sub_le_iff_le_add]
      refine max_le (by nlinarith [sq_nonneg (k:ℚ)]) ?_
      nlinarith [sq_nonneg (2*((i:ℚ)+1)-k)]
    rw [← e,sum_const,card_range,nsmul_eq_mul] at h
    unfold f at h
    rw [sum_sub_distrib] at h
    linarith only [h]
  refine cost.trans ?_
  rw [total,total,total]
  push_cast
  have s := surplus k a b x y (by positivity) ka kb (by positivity) (by positivity)
    (by exact_mod_cast hxa) (by exact_mod_cast hyb) (by exact_mod_cast hkd)
  linarith only [s]

private def cap (z q : ℚ) := min z (max q 0)

private lemma split_old (c z : ℚ) (hc : 0 ≤ c) (n : ℕ) :
    ∃ x ≤ n, (∑ i ∈ range x, offset c i) + ((n:ℚ)-x)*z ≤
      ∑ i ∈ range n, cap z (offset c i) := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | succ n ih =>
    by_cases h : offset c n ≤ z
    · refine ⟨n+1,le_rfl,?_⟩
      rw [sub_self,zero_mul,add_zero]
      refine sum_le_sum fun i hi => le_min ?_ (le_max_left _ _)
      have hi' : (i:ℚ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
      exact le_trans (mul_le_mul (by linarith : (i:ℚ)+1 ≤ n+1)
        (by linarith : c+((i:ℚ)+1) ≤ c+(n+1)) (by positivity) (by positivity)) h
    obtain ⟨x,hx,e⟩ := ih
    refine ⟨x,by omega,?_⟩
    have ez : cap z (offset c n) = z := min_eq_left ((le_of_not_ge h).trans (le_max_left _ _))
    rw [sum_range_succ,ez]
    push_cast
    linarith only [e]

private lemma split_new (c z : ℚ) (n d : ℕ) (hd : d ≤ n) :
    (∑ i ∈ range n, cap z (offset c i)) ≤
      (∑ i ∈ range d, max (offset c i) 0) + ((n:ℚ)-d)*z := by
  conv_lhs => rw [← Nat.add_sub_of_le hd,sum_range_add]
  have e : ((n:ℚ)-d)*z = ∑ _i ∈ range (n-d), z := by
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hd]
  rw [e]
  exact add_le_add (sum_le_sum fun i _ => min_le_right _ _) (sum_le_sum fun i _ => min_le_left _ _)

private lemma difference (c z : ℚ) (hz : 0 ≤ z) (n : ℕ) :
    (∑ i ∈ range n, |z-offset c i|) =
      (∑ i ∈ range n, |0-offset c i|) + (n:ℚ)*z - 2*(∑ i ∈ range n, cap z (offset c i)) := by
  have e (q : ℚ) : |z-q| = |0-q| + z - 2*cap z q := by
    unfold cap
    rcases le_total q 0 with h|h
    · rw [max_eq_right h,min_eq_right hz,abs_of_nonneg (by linarith : 0 ≤ z-q),
        abs_of_nonneg (by linarith : 0 ≤ 0-q)]
      ring
    rw [max_eq_left h,abs_of_nonpos (by linarith : 0-q ≤ 0)]
    rcases le_total q z with g|g
    · rw [min_eq_right g,abs_of_nonneg (sub_nonneg.mpr g)]; ring
    · rw [min_eq_left g,abs_of_nonpos (sub_nonpos.mpr g)]; ring
  simp_rw [e]
  rw [sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]

end SplicePrefix
open SplicePrefix

theorem hitting_splice_core_potential_lower_bound
    (a b m0 : ℕ) (z : ℚ) (ha : 1 ≤ a) (hab : a ≤ b) (hm : 1 ≤ m0)
    (hz : a+b < m0 ∨ 0 ≤ z) :
    let t := a+b
    let M : ℚ := (m0+t : ℕ)
    let Q := fun s i : ℕ => ((i+1 : ℕ) : ℚ) * (M - 2*(s : ℚ) + ((i+1 : ℕ) : ℚ))
    let C := fun x : ℚ => M*(a : ℚ)*(b : ℚ)
      + ∑ i ∈ Finset.range t, |x-Q t i|
      - ∑ i ∈ Finset.range a, |x-Q a i|
      - ∑ i ∈ Finset.range b, |x-Q b i|
    min (C 0) ((a : ℚ)*(b : ℚ)*(2*(t : ℚ)+1)) ≤ C z := by
  intro t M Q C
  by_cases dense : a+b < m0
  · exact (min_le_right _ _).trans (hitting_splice_dense_core_potential_bound a b m0 z ha hab dense)
  by_cases small : m0 ≤ b
  · exact (min_le_left _ _).trans (hitting_splice_core_potential_lower_bound_small_core a b m0 z ha hab small (hz.resolve_left dense))
  have hz' := hz.resolve_left dense
  let k := a+b-m0
  have hka : k ≤ a := by unfold k; omega
  have hkb : k ≤ b := by omega
  have hk : (k:ℚ) = (a:ℚ)+b-m0 := by
    unfold k
    rw [Nat.cast_sub (le_of_not_gt dense),Nat.cast_add]
  have ea : Q a = offset (2*(b:ℚ)-k) := by
    funext i
    dsimp [Q,M,t,offset]
    push_cast
    rw [hk]
    ring
  have eb : Q b = offset (2*(a:ℚ)-k) := by
    funext i
    dsimp [Q,M,t,offset]
    push_cast
    rw [hk]
    ring
  have et : Q t = offset (-(k:ℚ)) := by
    funext i
    dsimp [Q,M,t,offset]
    push_cast
    rw [hk]
    ring
  obtain ⟨x,hx,ex⟩ := split_old (2*(b:ℚ)-k) z (by linarith [show (k:ℚ) ≤ b by exact_mod_cast hkb]) a
  obtain ⟨y,hy,ey⟩ := split_old (2*(a:ℚ)-k) z (by linarith [show (k:ℚ) ≤ a by exact_mod_cast hka]) b
  have cmp := SplicePrefix.prefix_bound a b k x y hka hkb hx hy
  have en := split_new (-(k:ℚ)) z t (x+y) (by dsimp [t]; omega)
  have ht : (t:ℚ) = (a:ℚ)+b := by simp [t]
  rw [ht,Nat.cast_add] at en
  refine (min_le_left _ _).trans ?_
  unfold C
  rw [ea,eb,et,difference _ z hz',difference _ z hz',difference _ z hz',ht]
  linarith only [en,ex,ey,cmp]
