import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileTwoListReduction
import AFTD.Kb.Tcs.ColoringProfileTwoListSuffices
import AFTD.Kb.Tcs.ColoringProfileAnchorCost
import AFTD.Kb.Tcs.ColoringProfileTwoListGain

/-!
# coloring_profile_two_list_rounding

Topic: information   Node: 9de8815edec6

Provenance: helper lemma. OP-4256, IN-2886. Unequal sizes, toward coloring_profile_nested_shared_optimum. Whole-row deletion at the first zero from OP-3937, motivated by arXiv:2612.27023 Theorem IV.13 and arXiv:2612.29650 Theorem 11. Lower the exceptional row's load by one of the two integers adjacent to X/z. The smaller reduction leaves space on every other nonanchor row. Each such row can then pay its own part of the rounding error by either keeping the old overlap or adding one slot. Combine all changes with the two-list gain and clear the private denominators. No bound on the ratio of a pair count to the product of private counts is needed.

Let h and l be distinct indices among t rows. The natural sizes s have a largest entry at h. Suppose z>0 and s h times z is below one, and natural data m,r,u,v satisfy ColoringDouble.feasible and ColoringDouble.test at these indices and sizes. Set d=ColoringDouble.factors s r u v z and X=ColoringMove.excess z d v. Suppose that for some natural M, r i+u i≤M for every i distinct from h,l, M z+X≤m z and the mass of the left list of length s h−m at factors d with loads u is at least (s h−m)z+X. Then some natural loads k satisfy ColoringAnchor.valid s k h and ColoringAnchor.cost s k h z≤0.
-/

namespace ColoringMove

set_option maxHeartbeats 800000 in
lemma rowChoice {z d U : ℝ} {n : ℕ} (zp : 0 < z) (big : (n:ℝ)*z < d)
    (top : d ≤ 1) (nn : 0 ≤ U) (b : ℕ) (hb : b ≤ 1) :
    ∃ e : ℕ, e ≤ b ∧ e ≤ n ∧
      (let f := d - ((n-e : ℕ):ℝ)*z
       (n:ℝ)*(z*d⁻¹)*U + (b:ℝ)*z*((n:ℝ)*(z*(d⁻¹-1))) ≤
         (d * f⁻¹ - 1)*U + (e:ℝ)*z*(f⁻¹-1)) := by
  let v := (n:ℝ)*z
  let p := 1-d
  have vp : 0 ≤ v := by unfold v; positivity
  have pp : 0 ≤ p := sub_nonneg.mpr top
  have dp : 0 < d := lt_of_le_of_lt vp big
  have fp : 0 < d-v := sub_pos.mpr big
  by_cases empty : n = 0
  · subst n
    exact ⟨0,Nat.zero_le _,le_rfl,by simp [mul_inv_cancel₀ dp.ne']⟩
  have one : 1 ≤ n := by omega
  have zv : z ≤ v := by
    have cast : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast one
    simpa only [one_mul] using mul_le_mul_of_nonneg_right cast zp.le
  have lhs : (n:ℝ)*(z*d⁻¹)*U + (b:ℝ)*z*((n:ℝ)*(z*(d⁻¹-1))) =
      v*d⁻¹*U + (b:ℝ)*z*(v*(d⁻¹-1)) := by unfold v; ring
  by_cases enough : (b:ℝ)*z*p*(d-v) ≤ v*U
  · refine ⟨0,Nat.zero_le _,Nat.zero_le _,?_⟩
    simp only [lhs,Nat.sub_zero,Nat.cast_zero,zero_mul,add_zero]
    change v*d⁻¹*U + (b:ℝ)*z*(v*(d⁻¹-1)) ≤ (d*(d-v)⁻¹-1)*U
    apply (mul_le_mul_iff_right₀ (mul_pos dp fp)).mp
    apply sub_nonneg.mp
    rw [← mul_sub]
    calc
      0 ≤ v*(v*U-(b:ℝ)*z*p*(d-v)) := mul_nonneg vp (sub_nonneg.mpr enough)
      _ = _ := by unfold p; field_simp <;> ring
  have b1 : b = 1 := by
    by_contra ne
    have bz : b = 0 := by omega
    apply enough
    simpa only [bz,Nat.cast_zero,zero_mul] using mul_nonneg vp nn
  have bound : U ≤ p*(d-v) := by
    apply (mul_le_mul_iff_right₀ zp).mp
    calc
      z*U ≤ v*U := mul_le_mul_of_nonneg_right zv nn
      _ ≤ (b:ℝ)*z*p*(d-v) := (lt_of_not_ge enough).le
      _ = z*(p*(d-v)) := by rw [b1,Nat.cast_one]; ring
  have gp : 0 < d-v+z := add_pos fp zp
  refine ⟨1,by omega,one,?_⟩
  dsimp only
  rw [lhs,b1,Nat.cast_sub one,Nat.cast_one,
    show d-((n:ℝ)-1)*z = d-v+z by unfold v; ring]
  simp only [one_mul]
  apply (mul_le_mul_iff_right₀ (mul_pos dp gp)).mp
  apply sub_nonneg.mp
  rw [← mul_sub]
  have vz := sub_nonneg.mpr zv
  have room := sub_nonneg.mpr bound
  calc
    0 ≤ U*v*(v-z) + z*(d*(p*(d-v)-U) + d*p^2 + (v-z)*(d+v*p)) := by positivity
    _ = _ := by unfold p; field_simp <;> ring

end ColoringMove

namespace ColoringMove

/-- A downshift of the common load to either neighbor of X suffices.
On the smaller downshift there is one spare position on every leaf. -/
lemma grid {a z H U V C X : ℝ} {m b M : ℕ}
    (zp : 0 < z) (mb : m ≤ b) (vx : V = ((b - m : ℕ):ℝ) * z + X)
    (xp : 0 ≤ X) (test : (1-U)*(1-V) ≤ H+C)
    (yx : a - (m:ℝ)*z + X ≤ U) (room : (M:ℝ)*z + X ≤ (m:ℝ)*z) :
    ∃ j w : ℕ, j ≤ m ∧ w ≤ 1 ∧ M+w ≤ j ∧
      (1 - ((b-j : ℕ):ℝ)*z)*(1 - a + (j:ℝ)*z) - (j:ℝ)*z ≤
        H+U+C+(w:ℝ)*z*X - a := by
  let s := 1 - a + (m:ℝ)*z - ((b:ℝ)-(m:ℝ))*z
  have vn : 0 ≤ V := by
    rw [vx]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) zp.le) xp
  have extra := mul_nonneg vn (sub_nonneg.mpr yx)
  rw [Nat.cast_sub mb] at vx
  rw [vx] at test extra
  suffices ∃ n w : ℕ, M+w+n ≤ m ∧ w ≤ 1 ∧
      0 ≤ (X-(n:ℝ)*z)*(X+(n:ℝ)*z-s)+(w:ℝ)*z*X by
    obtain ⟨n,w,fit,hw,pay⟩ := this
    refine ⟨m-n,w,Nat.sub_le _ _,hw,by omega,?_⟩
    rw [Nat.cast_sub (show m-n ≤ b by omega), Nat.cast_sub (show n ≤ m by omega)]
    unfold s at pay
    linarith only [test,extra,pay]
  let n := ⌊X/z⌋₊
  have lo : (n:ℝ)*z ≤ X :=
    (le_div_iff₀ zp).mp (Nat.floor_le (div_nonneg xp zp.le))
  have hi : X < ((n:ℝ)+1)*z := (div_lt_iff₀ zp).mp (Nat.lt_floor_add_one _)
  have fit : M+n ≤ m := by
    have h : ((M:ℝ)+(n:ℝ))*z ≤ (m:ℝ)*z := by linarith only [room,lo]
    exact_mod_cast (le_of_mul_le_mul_right h zp)
  rcases lo.eq_or_lt with eq|lt
  · refine ⟨n,0,by omega,by omega,?_⟩
    rw [eq,sub_self,Nat.cast_zero]
    simp
  have space : M+n < m := by
    have h : ((M:ℝ)+(n:ℝ))*z < (m:ℝ)*z := by linarith only [room,lt]
    exact_mod_cast (lt_of_mul_lt_mul_right h zp.le)
  by_cases h : X+((n:ℝ)+1)*z ≤ s
  · refine ⟨n+1,0,by omega,by omega,?_⟩
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_mul,zero_mul,add_zero]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hi.le) (sub_nonpos.mpr h)
  refine ⟨n,1,by omega,le_rfl,?_⟩
  rw [Nat.cast_one]
  have paid := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr (le_of_not_ge h))
  have spare : 0 ≤ (n:ℝ)*z*z :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) zp.le) zp.le
  linarith only [paid,spare]

end ColoringMove

namespace ColoringMove
open Finset ColoringDouble

set_option maxHeartbeats 900000 in
lemma close {t : ℕ} {h l : Fin t} {s k : Fin t → ℕ} {z : ℝ} {j : ℕ}
    (ne : h ≠ l) (top : ∀ i, s i ≤ s h) (zp : 0 < z) (lim : (s h:ℝ)*z < 1)
    (kh : k h = s h) (kl : k l = s l) (le : ∀ i, k i ≤ s i)
    (cap : ∀ i, i ≠ h → i ≠ l → k i ≤ j) (jl : j ≤ s l)
    (enough : (1 - ((s l-j : ℕ):ℝ)*z)*(1 - (s h:ℝ)*z + (j:ℝ)*z) - (j:ℝ)*z ≤
      mass z (fun i => 1-((s i-k i : ℕ):ℝ)*z) k (s h) - (s h:ℝ)*z) :
    ∃ f, ColoringAnchor.valid s f h ∧ ColoringAnchor.cost s f h z ≤ 0 := by
  let f (i : Fin t) := if i = l then j else k i
  have fs (i) : f i ≤ s i := by
    by_cases e : i = l
    · simpa [f,e] using jl
    simpa [f,e] using le i
  refine ⟨f, ⟨by simp [f,ne,kh], fun i => (fs i).trans (top i), fs⟩, ?_⟩
  let d (i : Fin t) := 1 - ((s i-k i : ℕ):ℝ)*z
  let e (i : Fin t) := 1 - ((s i-f i : ℕ):ℝ)*z
  let q := 1 - ((s l-j : ℕ):ℝ)*z
  let D := ∏ i, d i
  let g (x : Fin (s h)) := ∏ i, if x.val < k i then (d i)⁻¹ else 1
  have dp (i) : 0 < d i := by
    have b : ((s i-k i : ℕ):ℝ) ≤ (s h:ℝ) :=
      Nat.cast_le.mpr ((Nat.sub_le _ _).trans (top i))
    exact sub_pos.mpr ((mul_le_mul_of_nonneg_right b zp.le).trans_lt lim)
  have Dp : 0 < D := prod_pos fun i _ => dp i
  have tot : (∏ i, e i) = D*q := by
    have one : (∏ i : Fin t, if i = l then q else 1) = q := by simp
    calc
      _ = D * (∏ i : Fin t, if i = l then q else 1) := by
        unfold D
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun i _ => ?_
        by_cases a : i = l
        · subst i
          simp [e,f,d,kl,q]
        simp [e,f,d,a]
      _ = _ := by rw [one]
  have slot (x : Fin (s h)) (_ : x ∈ univ) :
      (∏ i, if x.val < f i then (1:ℝ) else e i) =
        D*g x + D*(q-1) - (if x.val < j then D*(q-1) else 0) := by
    by_cases a : x.val < j
    · rw [if_pos a, add_sub_cancel_right]
      unfold D g
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      by_cases b : i = l
      · subst i
        simp [f,a,d,kl]
      have fi : f i = k i := if_neg b
      have ei : e i = d i := by simp [e,d,fi]
      rw [fi,ei]
      by_cases c : x.val < k i
      · rw [if_pos c, if_pos c, mul_inv_cancel₀ (dp i).ne']
      rw [if_neg c, if_neg c, mul_one]
    have unit : g x = 1 := by
      refine prod_eq_one fun i _ => ?_
      by_cases b : i = h
      · subst i
        simp [d,kh]
      by_cases c : i = l
      · subst i
        simp [d,kl]
      exact if_neg (not_lt.mpr ((cap i b c).trans (not_lt.mp a)))
    have tail : (∏ i, if x.val < f i then (1:ℝ) else e i) = ∏ i, e i := by
      refine prod_congr rfl fun i _ => ?_
      by_cases b : i = h
      · subst i
        simp [e,f,ne,kh]
      by_cases c : i = l
      · subst i
        simp [f,a]
      have fi : f i = k i := if_neg c
      rw [fi, if_neg (not_lt.mpr ((cap i b c).trans (not_lt.mp a)))]
    rw [tail,tot,unit,if_neg a]
    ring
  have count : (∑ x : Fin (s h), if x.val < j then D*(q-1) else 0) =
      (j:ℝ) * (D*(q-1)) := by
    rw [← sum_filter, sum_const, Fin.card_filter_val_lt, min_eq_right (jl.trans (top l)),
      nsmul_eq_mul]
  change q*(1 - (s h:ℝ)*z + (j:ℝ)*z) - (j:ℝ)*z ≤ z * (∑ x, g x) - (s h:ℝ)*z at enough
  change (∏ i, e i) - z * (∑ x : Fin (s h), ∏ i, if x.val < f i then (1:ℝ) else e i) ≤ 0
  rw [tot, sum_congr rfl slot, sum_sub_distrib, sum_add_distrib, count, ← mul_sum,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    _ = D * ((q*(1 - (s h:ℝ)*z + (j:ℝ)*z) - (j:ℝ)*z) -
        (z * (∑ x, g x) - (s h:ℝ)*z)) := by ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos Dp.le (sub_nonpos.mpr enough)

end ColoringMove
namespace ColoringMove
open Finset ColoringDouble
noncomputable section
variable {t : ℕ} {s r u v : Fin t → ℕ} {h l : Fin t} {m : ℕ} {z : ℝ}

def excess (z : ℝ) (d : Fin t → ℝ) (v : Fin t → ℕ) :=
  ∑ i, (v i:ℝ) * (z * ((d i)⁻¹ - 1))

lemma bounds (top : ∀ i, s i ≤ s h) (zp : 0 < z) (lim : (s h:ℝ)*z < 1)
    (fe : feasible h l s m r u v) (i : Fin t) :
    (v i:ℝ)*z < factors s r u v z i ∧ factors s r u v z i ≤ 1 := by
  have sz := fe.2.2.2.2.2.2.2.2.2.1 i
  have lt : ((((s i - (r i + u i + v i)) + v i:ℕ):ℝ)*z) < 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (show s i - (r i + u i + v i) + v i ≤ s h from by have := top i; omega)) zp.le).trans_lt lim
  unfold factors
  rw [Nat.cast_add] at lt
  exact ⟨by linarith only [lt],sub_le_self _ (by positivity)⟩

set_option maxHeartbeats 1500000 in
lemma extra (top : ∀ i, s i ≤ s h) (zp : 0 < z) (lim : (s h:ℝ)*z < 1)
    (fe : feasible h l s m r u v) (b : ℕ) (hb : b ≤ 1) :
    let d := factors s r u v z
    ∃ k : Fin t → ℕ, k h = s h ∧ k l = s l ∧ (∀ i, k i ≤ s i) ∧
      (∀ i, i ≠ l → k i ≤ r i + u i + b) ∧
      mass z d r m + mass z d u (s h - m) + mixed z d u v + (b:ℝ)*z*excess z d v ≤
        mass z (fun i => 1-((s i-k i : ℕ):ℝ)*z) k (s h) := by
  intro d
  have big (i) : (v i:ℝ)*z < d i := (bounds top zp lim fe i).1
  have db (i) : d i ≤ 1 := (bounds top zp lim fe i).2
  have dp (i) : 0 < d i := lt_of_le_of_lt (by positivity) (big i)
  have pos (i) : 0 ≤ mass z d u (u i) := by
    unfold mass
    apply mul_nonneg zp.le
    refine sum_nonneg fun j _ => prod_nonneg fun k _ => ?_
    split
    · exact (inv_pos.mpr (dp k)).le
    exact zero_le_one
  obtain ⟨ml,rh,rl,uh,ul,vh,vl,hr,hu,sz,_⟩ := fe
  have mh := ml.trans (top l)
  have pick (i : Fin t) : ∃ e : ℕ, (i ≠ l → e ≤ b) ∧ e ≤ v i ∧ (i = l → e = v i) ∧
      (let f := d i - ((v i-e : ℕ):ℝ)*z
       (v i:ℝ)*(z*(d i)⁻¹)*mass z d u (u i) + (b:ℝ)*z*((v i:ℝ)*(z*((d i)⁻¹-1))) ≤
         (d i * f⁻¹ - 1)*mass z d u (u i) + (e:ℝ)*z*(f⁻¹-1)) := by
    by_cases il : i = l
    · subst i
      have dl : d l = 1 := by
        change factors s r u v z l = 1
        simp [factors,rl,ul,vl,Nat.add_sub_of_le ml]
      have mu : mass z d u (u l) = 0 := by rw [ul]; simp [mass]
      exact ⟨v l,by simp,le_rfl,fun _ => rfl,by simp [dl,mu]⟩
    obtain ⟨e,he,ev,good⟩ := rowChoice zp (big i) (db i) (pos i) b hb
    exact ⟨e,fun _ => he, ev,fun e => (il e).elim,good⟩
  choose e cap ev full pay using pick
  let k (i) := r i + u i + e i
  have le (i) : k i ≤ s i := (Nat.add_le_add_left (ev i) _).trans (sz i)
  have eh : e h = 0 := Nat.eq_zero_of_le_zero ((ev h).trans_eq vh)
  refine ⟨k, by simp [k,eh,rh,uh,Nat.add_sub_of_le mh],
    by simp [k,full l rfl,rl,ul,vl,Nat.add_sub_of_le ml],le,
    fun i il => Nat.add_le_add_left (cap i il) _,?_⟩
  let f (i) := 1 - ((s i - k i : ℕ):ℝ)*z
  have fd (i) : f i = d i - ((v i - e i:ℕ):ℝ)*z := by
    have eq : s i - k i = s i - (r i + u i + v i) + (v i - e i) := by
      have := sz i
      have := ev i
      unfold k
      omega
    dsimp only [f,d,factors]
    rw [eq,Nat.cast_add]
    ring
  have fb (i) : f i ≤ d i := by rw [fd]; exact sub_le_self _ (by positivity)
  have fp (i) : 0 < f i :=
    sub_pos.mpr ((mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((Nat.sub_le _ _).trans (top i))) zp.le).trans_lt lim)
  have lower := coloring_profile_two_list_gain mh hr hu
    (e := e) (fun i => (le i).trans (top i)) zp fp fb db
  apply le_trans _ lower
  rw [add_assoc (mass z d r m + mass z d u (s h-m))]
  unfold mixed excess
  rw [mul_sum,← sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
  rw [fd i]
  exact pay i

end
end ColoringMove

open Finset ColoringMove ColoringDouble in
theorem coloring_profile_two_list_rounding {t : ℕ}
    {h l : Fin t} {s r u v : Fin t → ℕ} {m M : ℕ} {z : ℝ}
    (ne : h ≠ l) (top : ∀ i, s i ≤ s h) (zp : 0 < z) (lim : (s h:ℝ)*z < 1)
    (fe : feasible h l s m r u v) (te : test h l s m r u v z)
    (loads : ∀ i, i ≠ h → i ≠ l → r i + u i ≤ M)
    (room : (M:ℝ)*z + excess z (factors s r u v z) v ≤ (m:ℝ)*z)
    (balance : (s h:ℝ)*z - (m:ℝ)*z + excess z (factors s r u v z) v ≤
       mass z (factors s r u v z) u (s h - m)) :
    ∃ k, ColoringAnchor.valid s k h ∧ ColoringAnchor.cost s k h z ≤ 0 := by
  let d := factors s r u v z
  have xp : 0 ≤ excess z d v := by
    refine sum_nonneg fun i _ => mul_nonneg (by positivity) (mul_nonneg zp.le ?_)
    obtain ⟨bi,db⟩ := bounds top zp lim fe i
    have dp : 0 < d i := lt_of_le_of_lt (by positivity) bi
    exact sub_nonneg.mpr ((one_le_inv₀ dp).mpr db)
  have vx : right z d v (s l - m) = ((s l - m:ℕ):ℝ)*z + excess z d v := rfl
  obtain ⟨j,w,jm,hw,fit,cost⟩ := grid zp fe.1 vx xp te.2 balance room
  obtain ⟨k,kh,kl,le,cap,credit⟩ := extra top zp lim fe w hw
  exact ColoringMove.close ne top zp lim kh kl le
    (fun i ih il => (cap i il).trans ((Nat.add_le_add_right (loads i ih il) w).trans fit))
    (jm.trans fe.1) (cost.trans (sub_le_sub credit le_rfl))
