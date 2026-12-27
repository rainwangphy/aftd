import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileTwoListGain
import AFTD.Kb.Tcs.ColoringProfileTwoListRounding
import AFTD.Kb.Tcs.ColoringProfileTwoListReduction
import AFTD.Kb.Tcs.ColoringProfileAnchorCost

/-!
# coloring_profile_two_list_coin

Topic: information   Node: a6877e5e52a1

Provenance: helper lemma. OP-4256, IN-2886. Unequal sizes, toward coloring_profile_nested_shared_optimum. Whole-row deletion at the first zero from OP-3937, motivated by arXiv:2612.27023 Theorem IV.13 and arXiv:2612.29650 Theorem 11. Compare two complete load vectors on the same exceptional prefix. Keep the common and left counts in both, and only in the second add the minimum of private and right counts to every other prefix. On each old left slot bound the sum of the two price multipliers by induction on its users. New slots give at least the right excess. The better vector earns at least half the excess difference in addition to the interaction term. This applies on both sides of the earlier balance condition.

Let h,l be distinct indices among t rows with sizes s and h largest. Suppose z>0 and s h times z is below one, and the counts m,r,u,v satisfy ColoringDouble.feasible and ColoringDouble.test. Suppose j≤s l and every other row i distinct from h,l has r i+u i+min(s i−(r i+u i+v i),v i)≤j. Take d=ColoringDouble.factors s r u v z, U the left mass, V the right mass, X=V−(s l−m)z, y=U−(s h−m)z and c=(s l−j)z. Suppose 2(1−U−c)(V−c)≤(1−2c)(X−y). Then some natural loads k are valid at h and give nonpositive anchor cost.
-/

namespace ColoringCoin
open Finset ColoringDouble ColoringMove
noncomputable section
variable {t : ℕ} {d v : Fin t → ℝ}

def small (d v : ℝ) := min (1-d) (v*d⁻¹)
def mulA (d v : ℝ) := d*(d-v)⁻¹
def mulB (d v : ℝ) := d*(d-v+min (1-d) v)⁻¹

set_option maxHeartbeats 700000 in
lemma one {d v : ℝ} (vn : 0 ≤ v) (lt : v < d) (db : d ≤ 1) :
    1+v*d⁻¹ ≤ mulA d v ∧ 1 ≤ mulB d v ∧
    2+2*(v*d⁻¹)-small d v ≤ mulA d v + mulB d v := by
  have dp := vn.trans_lt lt
  have dv := sub_pos.mpr lt
  have pp := sub_nonneg.mpr db
  have sp := add_pos_of_pos_of_nonneg dv (le_min pp vn)
  have L : 1+v*d⁻¹+(v*d⁻¹)^2 ≤ mulA d v := by
    unfold mulA
    apply sub_nonneg.mp
    apply (mul_le_mul_iff_right₀ dv).mp
    rw [mul_zero]
    calc
      0 ≤ v^3*(d⁻¹)^2 := by positivity
      _ = _ := by field_simp; ring
  have A : 1+v*d⁻¹ ≤ mulA d v := by linarith only [L,sq_nonneg (v*d⁻¹)]
  have B : 1 ≤ mulB d v := by
    unfold mulB
    rw [← div_eq_mul_inv]
    exact (one_le_div sp).mpr (by linarith only [min_le_right (1-d) v])
  refine ⟨A,B,?_⟩
  unfold small
  rcases min_choice (1-d) (v*d⁻¹) with eq | eq
  · rw [eq]
    have cmp : 1-d ≤ v*d⁻¹ := eq.symm.trans_le (min_le_right _ _)
    rcases le_total v (1-d) with u | u
    · have H : v*d⁻¹ ≤ (1-d)+(1-d)*(v*d⁻¹) := by
        field_simp
        nlinarith only [mul_le_mul_of_nonneg_right u dp.le]
      linarith only [H,L,B,mul_le_mul_of_nonneg_right cmp
        (show 0 ≤ v*d⁻¹ by positivity)]
    have xp : 0 < 1-v := by linarith
    have H : 1+(v-(1-d))*d⁻¹ ≤ mulB d v := by
      unfold mulB
      rw [min_eq_left u,show d-v+(1-d)=1-v by ring]
      field_simp
      nlinarith only [sq_nonneg (v-(1-d))]
    have sub : (1-d)*d⁻¹ - (1-d) ≤ (v*d⁻¹)^2 := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right db (sq_nonneg (1-d)),
        (sq_le_sq₀ pp vn).mpr u]
    linarith only [H,L,sub]
  · rw [eq]
    linarith only [A,B]

lemma joint (S : Finset (Fin t)) (vn : ∀ i, 0 ≤ v i)
    (lt : ∀ i, v i < d i) (db : ∀ i, d i ≤ 1) :
    1 + 2*(∑ i ∈ S, v i*(d i)⁻¹) + (∏ i ∈ S, d i) ≤
      (∏ i ∈ S, mulA (d i) (v i)) + ∏ i ∈ S, mulB (d i) (v i) := by
  let c (i) := small (d i) (v i)
  have dp (i) := (vn i).trans_lt (lt i)
  have cp (i) : 0 ≤ c i := le_min (sub_nonneg.mpr (db i))
    (mul_nonneg (vn i) (inv_pos.mpr (dp i)).le)
  have ct (i) : c i ≤ v i*(d i)⁻¹ := min_le_right _ _
  have cd (i) : d i ≤ 1-c i := le_sub_comm.mpr (min_le_left _ _)
  have a (i) := one (vn i) (lt i) (db i)
  have ind (T : Finset (Fin t)) :
      let A := ∏ i ∈ T, mulA (d i) (v i)
      let B := ∏ i ∈ T, mulB (d i) (v i)
      let D := ∏ i ∈ T, (1-c i)
      2-D ≤ A ∧ 1 + 2*(∑ i ∈ T, v i*(d i)⁻¹) + D ≤ A+B := by
    induction T using Finset.induction_on with
    | empty => norm_num
    | @insert i T hi ih =>
      dsimp only
      rw [prod_insert hi,prod_insert hi,prod_insert hi,sum_insert hi]
      let A := ∏ j ∈ T, mulA (d j) (v j)
      let B := ∏ j ∈ T, mulB (d j) (v j)
      let D := ∏ j ∈ T, (1-c j)
      have Da : 2-D ≤ A := ih.1
      have Db : D ≤ 1 := prod_le_one (fun j _ => (dp j).le.trans (cd j))
        (fun j _ => sub_le_self _ (cp j))
      have Ab : 1 ≤ A := by linarith only [Da,Db]
      have Bb : 1 ≤ B := one_le_prod fun j _ => (a j).2.1
      have ca : c i ≤ mulA (d i) (v i)-1 := by linarith only [ct i,(a i).1]
      have cb := sub_nonneg.mpr (a i).2.1
      have fa := mul_le_mul_of_nonneg_right ca (sub_nonneg.mpr Ab)
      have fc := mul_le_mul_of_nonneg_left Da (cp i)
      have fb := mul_nonneg cb (sub_nonneg.mpr Bb)
      have ia : 1 + 2*(∑ j ∈ T, v j*(d j)⁻¹) + D ≤ A+B := ih.2
      have extra : 2+2*(v i*(d i)⁻¹)-c i ≤ mulA (d i) (v i)+mulB (d i) (v i) :=
        (a i).2.2
      change 2-(1-c i)*D ≤ mulA (d i) (v i)*A ∧
        1+2*(v i*(d i)⁻¹+∑ j ∈ T, v j*(d j)⁻¹)+(1-c i)*D ≤
          mulA (d i) (v i)*A + mulB (d i) (v i)*B
      constructor
      · linarith only [Da,fa,fc,ca,cp i,mul_nonneg (cp i) (sub_nonneg.mpr Db)]
      · linarith only [ia,fa,fc,fb,extra]
  exact le_trans (add_le_add le_rfl (prod_le_prod (fun i _ => (dp i).le)
    (fun i _ => cd i))) (ind S).2

end
end ColoringCoin

open ColoringCoin Finset in
theorem coloring_profile_two_list_coin_product {t : ℕ} {d v : Fin t → ℝ}
    (S : Finset (Fin t)) (vn : ∀ i, 0 ≤ v i) (lt : ∀ i, v i < d i)
    (db : ∀ i, d i ≤ 1) :
    1 + 2*(∑ i ∈ S, v i*(d i)⁻¹) + (∏ i ∈ S, d i) ≤
      (∏ i ∈ S, d i*(d i-v i)⁻¹) +
      ∏ i ∈ S, d i*(d i-v i+min (1-d i) (v i))⁻¹ := by
  exact joint S vn lt db

namespace ColoringCoin
open Finset ColoringDouble ColoringMove
noncomputable section
variable {t n : ℕ} {u : Fin t → ℕ} {z : ℝ} {d f g v : Fin t → ℝ}

lemma column (vn : ∀ i, 0 ≤ v i) (lt : ∀ i, v i < d i) (db : ∀ i, d i ≤ 1)
    (ef : ∀ i, f i = d i - v i) (eg : ∀ i, g i = d i - v i + min (1-d i) (v i))
    (u : Fin t → ℕ) (j : ℕ) :
    col d u j + 1 + 2 * (∑ i, if j < u i then v i*(d i)⁻¹ * col d u j else 0) ≤
      col f u j + col g u j := by
  let T := univ.filter fun i => j < u i
  have eq (b : Fin t → ℝ) : col b u j = ∏ i ∈ T, (b i)⁻¹ := by
    simp only [T,col,prod_filter]
  let D := ∏ i ∈ T, d i
  have dp : 0 < D := prod_pos fun i _ => (vn i).trans_lt (lt i)
  have clear : col d u j * D = 1 := by
    rw [eq, prod_inv_distrib]
    exact inv_mul_cancel₀ dp.ne'
  have h := coloring_profile_two_list_coin_product T vn lt db
  rw [prod_mul_distrib,prod_mul_distrib] at h
  have norm : 1 + 2*(∑ i ∈ T, v i*(d i)⁻¹) + D ≤ D * col f u j + D * col g u j := by
    rw [eq f,eq g]
    simpa only [ef,eg] using h
  rw [← sum_filter,← sum_mul]
  apply (mul_le_mul_iff_left₀ dp).mp
  rw [add_mul,add_mul,add_mul,one_mul,clear,mul_assoc 2,mul_assoc _ (col d u j),
      clear,mul_one]
  change 1+D+2*(∑ i ∈ T, v i*(d i)⁻¹) ≤ _
  linarith only [norm]

lemma left (vn : ∀ i, 0 ≤ v i) (lt : ∀ i, v i < d i) (db : ∀ i, d i ≤ 1)
    (ef : ∀ i, f i = d i - v i) (eg : ∀ i, g i = d i - v i + min (1-d i) (v i))
    (hu : ∀ i, u i ≤ n) (zp : 0 < z) :
    mass z d u n + (n:ℝ)*z + 2 * (∑ i, v i*(d i)⁻¹ * mass z d u (u i)) ≤
      mass z f u n + mass z g u n := by
  have p := sum_le_sum (s := (univ : Finset (Fin n)))
    fun j _ => column vn lt db ef eg u j.val
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one,← mul_sum,
      sum_comm (f := fun j : Fin n => fun i =>
        if j.val < u i then v i*(d i)⁻¹ * col d u j.val else 0)] at p
  have single (i) (_ : i ∈ univ) :
      (∑ j : Fin n, if j.val < u i then v i*(d i)⁻¹ * col d u j.val else 0) =
        v i*(d i)⁻¹ * ∑ j : Fin (u i), col d u j.val := by
    rw [truncSum (hu i) (fun x => v i*(d i)⁻¹ * col d u x),mul_sum]
  rw [sum_congr rfl single] at p
  have expand :
      (∑ i, v i*(d i)⁻¹ * mass z d u (u i)) =
        z * (∑ i, v i*(d i)⁻¹ * ∑ j : Fin (u i), col d u j.val) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [expand]
  change z*(∑ j : Fin n, col d u j.val) + (n:ℝ)*z + 2*_ ≤
    z*(∑ j : Fin n, col f u j.val)+z*(∑ j : Fin n, col g u j.val)
  linarith only [mul_le_mul_of_nonneg_left p zp.le]

lemma credit {x d : ℝ} (xn : 0 ≤ x) (lt : x < d) (db : d ≤ 1) :
    x*(d⁻¹-1) ≤ min (1-d) x * ((d-x+min (1-d) x)⁻¹ - 1) := by
  rcases le_total x (1-d) with h|h
  · simp [min_eq_right h]
  rw [min_eq_left h,show d-x+(1-d) = 1-x by ring]
  have xd := xn.trans_lt lt
  have xp := sub_pos.mpr (lt.trans_le db)
  have pn := sub_nonneg.mpr db
  calc
    _ = x*(1-d)*d⁻¹ := by field_simp
    _ ≤ x*(1-d)*(1-x)⁻¹ := mul_le_mul_of_nonneg_left
      (by simpa only [one_div] using one_div_le_one_div_of_le xp (show 1-x ≤ d by linarith)) (mul_nonneg xn pn)
    _ = _ := by field_simp; ring

lemma common (fp : ∀ i, 0 < f i) (fd : ∀ i, f i ≤ d i)
    (zp : 0 < z) (r : Fin t → ℕ) (m : ℕ) :
    mass z d r m ≤ mass z f r m := by
  have dp (i) := (fp i).trans_le (fd i)
  unfold mass
  apply mul_le_mul_of_nonneg_left _ zp.le
  refine sum_le_sum fun j _ => prod_le_prod (fun i _ => ?_) fun i _ => ?_
  · split
    · exact (inv_pos.mpr (dp i)).le
    exact zero_le_one
  · split
    · simpa only [one_div] using one_div_le_one_div_of_le (fp i) (fd i)
    exact le_rfl

lemma boost {r e : Fin t → ℕ} {m : ℕ}
    (hm : m ≤ n) (hr : ∀ i, r i ≤ m) (hu : ∀ i, u i ≤ n-m)
    (space : ∀ i, r i + u i + e i ≤ n) (zp : 0 < z)
    (fp : ∀ i, 0 < f i) (fb : ∀ i, f i ≤ 1) :
    mass z f r m + mass z f u (n-m) +
        (∑ i, (e i:ℝ)*z*((f i)⁻¹-1)) ≤
      mass z f (fun i => r i + u i + e i) n := by
  have eq (i) : f i*(f i)⁻¹ = 1 := mul_inv_cancel₀ (fp i).ne'
  simpa only [eq,sub_self,zero_mul,zero_add] using
    coloring_profile_two_list_gain hm hr hu space zp fp (fun _ => le_rfl) fb

end
end ColoringCoin
namespace ColoringCoin
open Finset ColoringDouble ColoringMove
noncomputable section
variable {t : ℕ} {s r u v : Fin t → ℕ} {h l : Fin t} {m j : ℕ} {z : ℝ}

def step (s r u v : Fin t → ℕ) (i : Fin t) :=
  min (s i-(r i+u i+v i)) (v i)

def sumPrice (s k : Fin t → ℕ) (h : Fin t) (z : ℝ) :=
  mass z (fun i => 1-((s i-k i:ℕ):ℝ)*z) k (s h)

lemma setup (top : ∀ i, s i ≤ s h) (zp : 0 < z) (lim : (s h:ℝ)*z < 1)
    (fe : feasible h l s m r u v)
    (e : Fin t → ℕ) (ev : ∀ i, e i ≤ v i) (full : e l = v l) :
    let d := factors s r u v z
    let k := fun i => r i+u i+e i
    let f := fun i => d i - ((v i-e i:ℕ):ℝ)*z
    k h = s h ∧ k l = s l ∧ (∀ i, k i ≤ s i) ∧ (∀ i, 0 < f i) ∧
      (∀ i, f i ≤ d i) ∧
      mass z d r m + mass z f u (s h-m) + (∑ i, (e i:ℝ)*z*((f i)⁻¹-1)) ≤
        sumPrice s k h z := by
  intro d k f
  have db (i) : d i ≤ 1 := (bounds top zp lim fe i).2
  obtain ⟨ml,rh,rl,uh,ul,vh,vl,hr,hu,sz,_⟩ := fe
  have mh := ml.trans (top l)
  have eh : e h = 0 := Nat.eq_zero_of_le_zero ((ev h).trans_eq vh)
  have le (i) : k i ≤ s i := (Nat.add_le_add_left (ev i) _).trans (sz i)
  have eq (i) : f i = 1-((s i-k i:ℕ):ℝ)*z := by
    have sub : s i - k i = s i - (r i + u i + v i) + (v i - e i) := by
      have := sz i
      have := ev i
      unfold k
      omega
    unfold f d factors
    rw [sub,Nat.cast_add]
    ring
  have fd (i) : f i ≤ d i := sub_le_self _ (by positivity)
  have fp (i) : 0 < f i := by
    rw [eq]
    exact sub_pos.mpr ((mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((Nat.sub_le _ _).trans (top i))) zp.le).trans_lt lim)
  refine ⟨by simp [k,eh,rh,uh,Nat.add_sub_of_le mh],
    by simp [k,full,rl,ul,vl,Nat.add_sub_of_le ml],le,fp,fd,?_⟩
  unfold sumPrice
  rw [← funext eq]
  exact le_trans (add_le_add (add_le_add (common fp fd zp r m) le_rfl) le_rfl)
    (boost (e := e) mh hr hu (fun i => (le i).trans (top i)) zp fp
      (fun i => (fd i).trans (db i)))

def cover (s r u v : Fin t → ℕ) (h l : Fin t) (m j : ℕ) (z : ℝ) :=
  let d := factors s r u v z
  let X := excess z d v
  let U := mass z d u (s h - m)
  let y := U - ((s h-m:ℕ):ℝ)*z
  let V := right z d v (s l - m)
  let c := ((s l-j:ℕ):ℝ)*z
  2*((1-U)-c)*(V-c) ≤ (1-2*c)*(X-y)

lemma arithmetic {H C U X : ℝ} (mh : m ≤ s h) (ml : m ≤ s l) (jl : j ≤ s l)
    (tes : (1-U)*(1-(((s l-m:ℕ):ℝ)*z+X)) ≤ H+C)
    (cv : 2*((1-U)-((s l-j:ℕ):ℝ)*z)*((((s l-m:ℕ):ℝ)*z+X)-((s l-j:ℕ):ℝ)*z) ≤
      (1-2*(((s l-j:ℕ):ℝ)*z))*(X-(U-((s h-m:ℕ):ℝ)*z))) :
    2*(((1 - ((s l-j:ℕ):ℝ)*z)*(1 - (s h:ℝ)*z + (j:ℝ)*z) - (j:ℝ)*z)+(s h:ℝ)*z) ≤
      2*H + U + ((s h-m:ℕ):ℝ)*z + 2*C + X := by
  simp only [Nat.cast_sub mh,Nat.cast_sub ml,Nat.cast_sub jl] at *
  linarith only [tes,cv]

set_option maxHeartbeats 1700000 in
lemma combined (top : ∀ i, s i ≤ s h) (zp : 0 < z) (lim : (s h:ℝ)*z < 1)
    (fe : feasible h l s m r u v) :
    let d := factors s r u v z
    let X := excess z d v
    let U := mass z d u (s h - m)
    let H := mass z d r m
    let C := mixed z d u v
    ∃ k : Fin t → ℕ, k h = s h ∧ k l = s l ∧ (∀ i, k i ≤ s i) ∧
      (∀ i, i ≠ l → k i ≤ r i + u i + step s r u v i) ∧
      2*H + U + ((s h-m:ℕ):ℝ)*z + 2*C + X ≤ 2*sumPrice s k h z := by
  intro d X U H C
  let e (i) := if i = l then v i else 0
  let a (i) := if i = l then v i else step s r u v i
  have ev (i) : e i ≤ v i := by unfold e; split <;> simp
  have av (i) : a i ≤ v i := by unfold a; split; exact le_rfl; exact min_le_right _ _
  have db (i) : d i ≤ 1 := (bounds top zp lim fe i).2
  have big (i) : (v i:ℝ)*z < d i := (bounds top zp lim fe i).1
  have dp (i) : 0 < d i := lt_of_le_of_lt (by positivity) (big i)
  obtain ⟨eh,el,ek,fp,fd,ep⟩ := setup top zp lim fe e ev (by simp [e])
  obtain ⟨ah,al,ak,gp,gd,ap⟩ := setup top zp lim fe a av (by simp [a])
  obtain ⟨ml,rh,rl,uh,ul,vh,vl,hr,hu,sz,_⟩ := fe
  let V (i) := if i = l then 0 else (v i:ℝ)*z
  let f (i) := d i - ((v i-e i:ℕ):ℝ)*z
  let g (i) := d i - ((v i-a i:ℕ):ℝ)*z
  let k (i) := r i+u i+e i
  let L (i) := r i+u i+a i
  have vn (i) : 0 ≤ V i := by unfold V; split <;> positivity
  have lt (i) : V i < d i := by unfold V; split; exact dp i; exact big i
  have ef (i) : f i = d i - V i := by by_cases il : i = l <;> simp [f,e,V,il]
  have dl : d l = 1 := by simp [d,factors,rl,ul,vl,Nat.add_sub_of_le ml]
  have eq (i) (il : i ≠ l) : (a i:ℝ)*z = min (1-d i) ((v i:ℝ)*z) := by
    simp only [a,il,if_false,step,Nat.cast_min,d,factors,sub_sub_cancel]
    exact min_mul_of_nonneg _ _ zp.le
  have eg (i) : g i = d i - V i + min (1-d i) (V i) := by
    by_cases il : i = l
    · subst i
      simp [g,V,a,dl]
    unfold g
    rw [Nat.cast_sub (av i),sub_mul,eq i il]
    simp only [V,il,if_false]
    ring
  have identity : (∑ i, V i*(d i)⁻¹ * mass z d u (u i)) = C := by
    unfold C mixed
    refine sum_congr rfl fun i _ => ?_
    by_cases il : i = l
    · subst i
      have mu : mass z d u (u l) = 0 := by rw [ul]; simp [mass]
      simp [mu]
    simp [V,il,mul_assoc]
  have ma := left vn lt db ef eg hu zp
  rw [identity] at ma
  have fle (i) : f i ≤ 1 := (fd i).trans (db i)
  have addA : 0 ≤ ∑ i, (e i:ℝ)*z*((f i)⁻¹-1) := by
    refine sum_nonneg fun i _ => mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
    exact (one_le_inv₀ (fp i)).mpr (fle i)
  have addB : X ≤ ∑ i, (a i:ℝ)*z*((g i)⁻¹-1) := by
    refine sum_le_sum fun i _ => ?_
    by_cases il : i = l
    · subst i; simp [eg,dl,V]
    rw [eq i il,eg] 
    simpa only [V,il,if_false,mul_assoc] using credit (show 0 ≤ (v i:ℝ)*z by positivity)
      (big i) (db i)
  change H + mass z f u (s h-m) + (∑ i, (e i:ℝ)*z*((f i)⁻¹-1)) ≤ sumPrice s k h z at ep
  change H + mass z g u (s h-m) + (∑ i, (a i:ℝ)*z*((g i)⁻¹-1)) ≤ sumPrice s L h z at ap
  change U + ((s h-m:ℕ):ℝ)*z + 2*C ≤ mass z f u (s h-m) + mass z g u (s h-m) at ma
  rcases le_total (sumPrice s k h z) (sumPrice s L h z) with hx | hx
  · refine ⟨L,ah,al,ak,fun i il => by simp [L,a,il],?_⟩
    linarith only [ep,ap,ma,addA,addB,hx]
  refine ⟨k,eh,el,ek,fun i il => by simp [k,e,il],?_⟩
  linarith only [ep,ap,ma,addA,addB,hx]

end
end ColoringCoin

open ColoringCoin ColoringDouble in
theorem coloring_profile_two_list_coin {t : ℕ}
    {h l : Fin t} {s r u v : Fin t → ℕ} {m j : ℕ} {z : ℝ}
    (ne : h ≠ l) (top : ∀ i, s i ≤ s h) (zp : 0 < z) (lim : (s h:ℝ)*z < 1)
    (fe : feasible h l s m r u v) (te : test h l s m r u v z)
    (jl : j ≤ s l) (room : ∀ i, i ≠ h → i ≠ l → r i + u i + step s r u v i ≤ j)
    (budget : cover s r u v h l m j z) :
    ∃ k, ColoringAnchor.valid s k h ∧ ColoringAnchor.cost s k h z ≤ 0 := by
  obtain ⟨k,kh,kl,le,cap,paid⟩ := combined top zp lim fe
  simp only [cover,ColoringDouble.right,ColoringMove.excess] at budget
  have sufficient := arithmetic (s := s) (h := h) (l := l) (z := z) (fe.1.trans (top l)) fe.1 jl te.2 budget
  apply ColoringMove.close ne top zp lim kh kl le
    (fun i hi li => (cap i li).trans (room i hi li)) jl
  have p := sufficient.trans paid
  unfold sumPrice at p
  linarith only [p]
