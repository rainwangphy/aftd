import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFrequentSuborder
import AFTD.Kb.Tcs.UlamConditionedOrdersLoss
import AFTD.Kb.Tcs.UlamFixedRatioAnticode
import AFTD.Kb.Tcs.UlamSliceContraction
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamSpreadOrdersLoss
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamCommonOrderCore
import AFTD.Kb.Tcs.UlamSqrtConcentration
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_power_concentration

Topic: combinatorics   Node: de4e91ee19d3

Provenance: original. Related work: IN-3847, OP-4544. Two-sided comparison in state/campaigns/ulam_anticode_conjecture/coupling.md Sections 1–4, for arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2.

For natural numbers n,t,d,u,v,w with n=d+t, u ≥ 64, v ≥ 8, w ≥ 1, u ≤ 2^v, 16384wv ≤ u, 2^(6u) ≤ t ≤ 2^(8u), and n+2 ≤ 2^(8uw), put k = floor(t / 2^v) + 1 and M equal to the falling factorial n descending d. Let F be a finite set of permutations on Fin n, each mapping positions to symbols, with at least M members. Assume that any two members have a longest common subsequence of length at least n−d. There exist a subset C of F with 2^t times |F ∖ C| at most M, a set V of t symbols, and a permutation z on Fin n such that for every x in C the restricted Ulam distance UBound.dist z x V is at most 20k + 1 + 20k(8u). This distance is the fewest symbols one must delete from V for the relative orders to agree.
-/

set_option maxHeartbeats 1200000

namespace ULoad

private lemma choose_bound {a q v : ℕ} (qp : 0 < q) (cap : 3*a ≤ 2^(5*v)*q) :
    a.choose q ≤ 2^(5*v*q) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q^q by positivity)
  refine (UThick.quota_choose a q).trans ((Nat.pow_le_pow_left cap q).trans_eq ?_)
  rw [mul_pow, ← pow_mul]

private lemma capacities {t u v k : ℕ} (vp : 8 ≤ v) (kp : 0 < k)
    (uv : u ≤ 2^v) (tk : t ≤ 2^v*k) :
    3*(256*(16*u*t+1+1)) ≤ 2^(5*v)*k ∧
    3*(2*(t+16*u*t+1)+k) ≤ 2^(5*v)*k := by
  have small : k ≤ 2^v*k := Nat.le_mul_of_pos_left _ (by positivity)
  have big : 2^v*k ≤ 2^v*(2^v*k) := Nat.le_mul_of_pos_left _ (by positivity)
  have h := Nat.mul_le_mul uv tk
  have cap : 16384*(2^v*(2^v*k)) ≤ 2^(5*v)*k := by
    rw [show (16384:ℕ) = 2^14 by norm_num, ← mul_assoc (2^v) (2^v) k,
      ← mul_assoc _ _ k, ← pow_add, ← pow_add]
    exact Nat.mul_le_mul_right k (Nat.pow_le_pow_right (by decide) (by omega))
  rw [mul_assoc 16 u t]
  constructor <;> omega

lemma bill {t u v k w : ℕ} (_hu : 64 ≤ u) (vp : 8 ≤ v) (wp : 0 < w)
    (uv : u ≤ 2^v) (room : 16384*w*v ≤ u) (tk : t ≤ 2^v*k) (kl : 2^(4*u) ≤ k) :
    let J := 16*u*t
    let p := ((2:ℝ)^(u*k))⁻¹
    let s := 2 - 1/(256*(w:ℝ))
    16 * (((256*(J+1+1)).choose (2*k) : ℕ):ℝ) * p^(2/s-1) ≤ 1 := by
  intro J p s
  let H := 512*w
  let E := 32*v*k
  let R := (2:ℝ)^E
  have kp : 0 < k := lt_of_lt_of_le (by positivity) kl
  have h := (capacities vp kp uv tk).1
  have cap : 3*(256*(J+1+1)) ≤ 2^(5*v)*(2*k) :=
    h.trans (Nat.mul_le_mul_left _ (by omega))
  have count : 16 * (256*(J+1+1)).choose (2*k) ≤ 2^E := by
    have c := choose_bound (v:=v) (q:=2*k) (by positivity) cap
    calc
      _ ≤ 2^4 * 2^(5*v*(2*k)) := Nat.mul_le_mul (by norm_num) c
      _ = 2^(4+5*v*(2*k)) := (pow_add _ _ _).symm
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
        unfold E
        nlinarith only [show 1 ≤ v*k from Nat.mul_pos (by omega) kp]
  have billR : 16 * (((256*(J+1+1)).choose (2*k) : ℕ):ℝ) ≤ R := by
    unfold R
    exact_mod_cast count
  have hp : 0 < H := by unfold H; positivity
  have rp : 0 < R := by unfold R; positivity
  have pp : 0 < p := by unfold p; positivity
  have pu : p ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have ws : (0:ℝ) < w := by positivity
  have ww : (1:ℝ) ≤ w := by exact_mod_cast wp
  have sp : 0 < s := by
    have h1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (by linarith only [ww] : (1:ℝ) ≤ 256*w)
    unfold s
    linarith only [h1]
  have eta : (H:ℝ)⁻¹ ≤ 2/s-1 := by
    rw [le_sub_iff_add_le,le_div_iff₀ sp]
    unfold H s
    push_cast
    field_simp
    nlinarith
  have exp_le : E*H ≤ u*k := by
    rw [show E*H = 16384*w*v*k by unfold E H; ring]
    exact Nat.mul_le_mul_right _ room
  have prior : p ≤ (R^H)⁻¹ := by
    unfold p R
    rw [← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) exp_le)
  have cost : p^((H:ℝ)⁻¹) ≤ R⁻¹ := by
    refine (Real.rpow_le_rpow pp.le prior (inv_nonneg.mpr (Nat.cast_nonneg H))).trans_eq ?_
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul (by positivity),
      mul_inv_cancel₀ (by positivity), Real.rpow_one]
  refine (mul_le_mul billR ((Real.rpow_le_rpow_of_exponent_ge pp pu eta).trans cost)
    (by positivity) rp.le).trans ?_
  exact (mul_inv_cancel₀ rp.ne').le

private lemma factorial_lower {u k : ℕ} (hu : 64 ≤ u) (kl : 2^(4*u) ≤ k) :
    2^(u*k) ≤ k.factorial := by
  have power : k^k ≤ 3^k * k.factorial := by
    have e : Real.exp (k : ℝ) ≤ (3:ℝ)^k := by
      rw [← Real.exp_one_pow k]
      exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
    have ratio := (Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k).trans e
    have le := (div_le_iff₀ (show (0:ℝ) < k.factorial by positivity)).mp ratio
    exact_mod_cast le
  have base : 3*2^u ≤ k := by
    calc
      _ ≤ 2^2*2^u := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2^(2+u) := (pow_add _ _ _).symm
      _ ≤ _ := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 2+u ≤ 4*u)).trans kl
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^k by positivity)
  rw [pow_mul (2:ℕ) u k, ← mul_pow]
  exact (Nat.pow_le_pow_left base k).trans power

lemma rates {t u v k : ℕ} (hu : 64 ≤ u) (vp : 8 ≤ v) (uv : u ≤ 2^v)
    (room : 16384*v ≤ u) (tk : t ≤ 2^v*k) (kl : 2^(4*u) ≤ k) (kt : k ≤ t) :
    let J := 16*u*t
    let p := ((2:ℝ)^(u*k))⁻¹
    1 ≤ p*k.factorial ∧
      2*(((2*(t+J+1)+k).choose k : ℕ):ℝ) ≤ p*(↑(t/2) : ℝ)^k ∧
      ((J.choose k:ℕ):ℝ)*p ≤ 1 := by
  intro J p
  have kp : 0 < k := lt_of_lt_of_le (by positivity) kl
  have c : (2*(t+J+1)+k).choose k ≤ 2^(5*v*k) :=
    choose_bound kp (capacities vp kp uv tk).2
  have d : J.choose k ≤ 2^(u*k) := by
    refine (Nat.choose_le_choose k (show J ≤ 2*(t+J+1)+k by omega)).trans (c.trans ?_)
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right k (by omega : 5*v ≤ u))
  have base : 2^(u+1+5*v) ≤ t/2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2), ← pow_succ]
    exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (by omega : u+1+5*v+1 ≤ 4*u)).trans (kl.trans kt)
  have two : 2 ≤ 2^k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ k from kp)
  have cost : 2^(u*k) * (2 * (2*(t+J+1)+k).choose k) ≤ (t/2)^k := by
    calc
      _ ≤ 2^(u*k) * (2^k * 2^(5*v*k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul two c)
      _ = (2^(u+1+5*v))^k := by
        rw [← pow_add, ← pow_add, ← pow_mul]
        congr 1
        ring
      _ ≤ _ := Nat.pow_le_pow_left base _
  have pos : 0 < (2:ℝ)^(u*k) := by positivity
  unfold p
  refine ⟨?_,?_,?_⟩
  · rw [le_inv_mul_iff₀ pos, mul_one]
    exact_mod_cast factorial_lower hu kl
  · rw [le_inv_mul_iff₀ pos]
    exact_mod_cast cost
  · rw [← div_eq_mul_inv, div_le_iff₀ pos, one_mul]
    exact_mod_cast d

end ULoad


namespace ULoad
open Finset UBound USlice UFixed
open scoped Classical

lemma initial {n t : ℕ} (F : Fam n) (W : Pool n) (wt : W.card = t) :
    ∀ D ⊆ F, D.Nonempty → ∃ H ⊆ D, D.card ≤ (t+1)^t*H.card ∧ Uniform H W := by
  intro D _ dn
  have lt (a : Word n) (i) : rk a W i < t+1 := by
    unfold rk
    exact Nat.lt_succ_of_le (wt ▸ card_filter_le _ _)
  obtain ⟨H,hD,_,hs,hv⟩ := pinVals D dn W (fun a i => rk a W i)
    (fun _ => range (t+1)) (t+1) (fun a _ i _ => mem_range.mpr (lt a i))
    (by simp)
  rw [wt] at hs
  refine ⟨H,hD,hs,?_⟩
  intro a ha b hb x hx y hy
  rw [← rk_lt hx hy,← rk_lt hx hy,hv a ha b hb x hx,hv a ha b hb y hy]

lemma focusOrder {n t d r k J w : ℕ} (dn : n = d+t) (log : t ≤ 2^r)
    (width : 20*k ≤ t) (kp : 0 < k) (cost : 2592*(J+20*k) ≤ (10*k)*(10*k))
    (cheapn : n+1 ≤ 2^(10*k)) (F C : Fam n) (big : n.descFactorial d ≤ 2*C.card)
    (W : Pool n) (wt : W.card = t) (ready : ∀ a ∈ C, Strong F W t J w a)
    (pair : ∀ (A B : Pool n) (H I : Fam n) (a c : Word n), a ∈ H → c ∈ I →
        H ⊆ F → I ⊆ F → A.card ≤ t+J → B.card ≤ t+J → t ≤ (A ∩ B).card →
        Uniform H A → Uniform I B → Spread H A w → Spread I B w →
        n.descFactorial (n-A.card) ≤ 2^J * H.card →
        n.descFactorial (n-B.card) ≤ 2^J * I.card →
        ∃ L ⊆ A ∩ B, t ≤ L.card + 10*k ∧ Same a c L) :
    ∃ V : Pool n, V.card = t ∧ ∃ z : Word n, ∀ b ∈ C, UBound.dist z b V ≤ 20*k+1+20*k*r := by
  have val : 0 < n.descFactorial d := Nat.descFactorial_pos.mpr (by omega)
  have cn : C.Nonempty := card_pos.mp (by omega)
  let l := t-20*k
  have tl : t = l+20*k := by unfold l; omega
  obtain ⟨G,gc,gn,S,j,sz,uni,stop,high⟩ := focus (show l ≤ n by omega) cn
  obtain ⟨z,zg⟩ := gn
  have cover : UCost.Hit C l S z := by
    intro b hb
    obtain ⟨H,hf,bh,A,wa,ac,same,sp,mf⟩ := ready b hb
    refine secondhit (k := 10*k) A S G z b zg uni sz ac (by omega) (by omega)
      (by omega) cheapn stop ?_
    intro q hq
    obtain ⟨K,kf,qk,B,wb,bc,same',sp',mg⟩ := ready q (gc hq)
    have meet : t ≤ (A ∩ B).card := wt.symm.le.trans (card_le_card (subset_inter wa wb))
    obtain ⟨L, ls, large, agree⟩ := pair A B H K b q bh qk hf kf ac bc meet same same' sp sp' mf mg
    exact ⟨L, ls.trans inter_subset_left, large, agree⟩
  obtain ⟨V,vt,endbd⟩ := getorder dn log tl C C G (Subset.refl C)
    big S sz uni z cover high
  exact ⟨V,vt,z,endbd⟩
end ULoad


namespace ULoad
open Finset UBound USlice UFixed

lemma coreprice {n t u v w k : ℕ}
    (hu : 64 ≤ u) (vp : 8 ≤ v) (wp : 0 < w) (uv : u ≤ 2^v)
    (room : 16384*w*v ≤ u) (tk : t ≤ 2^v*k) (kl : 2^(4*u) ≤ k)
    (nn : n+2 ≤ 2^(8*u*w)) :
    let J := 16*u*t
    2^20*(J+1+1) ≤ (2*k)^2 ∧ 2592*(J+20*k) ≤ (10*k)*(10*k) ∧
    n+1 ≤ 2^(10*k) := by
  intro J
  have kp : 0 < k := lt_of_lt_of_le (by positivity) kl
  have vu : v ≤ u := by nlinarith
  have wu : w ≤ u := by nlinarith
  have f : 2^26 * (u * 2^v) ≤ k := by
    calc
      _ ≤ 2^26 * (2^v * 2^v) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ uv)
      _ = 2^(26+(v+v)) := by rw [pow_add,pow_add]
      _ ≤ _ := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 26+(v+v) ≤ 4*u)).trans kl
  have one : 1 ≤ u*2^v := Nat.mul_pos (by omega) (by positivity)
  have kk : (2^26*(u*2^v))*k ≤ k*k := Nat.mul_le_mul_right k f
  have z : k ≤ u * 2^v * k := Nat.le_mul_of_pos_left k one
  have price : J ≤ 16 * (u*2^v*k) := by
    unfold J
    nlinarith only [Nat.mul_le_mul_left (16*u) tk]
  refine ⟨by nlinarith only [price,z,kk,kp],by nlinarith only [price,z,kk],?_⟩
  have big : 64*u^2 ≤ k := (UFrequent.power hu).trans
    ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : u ≤ 4*u)).trans kl)
  refine le_trans (by omega : n+1 ≤ 2^(8*u*w)) ?_
  apply Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
  nlinarith [Nat.mul_le_mul_left u wu]

lemma scale {t u v : ℕ} (hu : 64 ≤ u) (vp : 8 ≤ v) (vu : v ≤ u)
    (tl : 2^(6*u) ≤ t) :
    let k := t / 2^v + 1
    t ≤ 2^v*k ∧ 20*k ≤ t ∧ 2^(4*u) ≤ k := by
  intro k
  have kl : 2^(4*u) ≤ t / 2^v := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^v)).mpr
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 4*u+v ≤ 6*u)).trans tl
  have kp : 0 < 2^(4*u) := by positivity
  have ge : 256 ≤ 2^v := (by decide : 256 ≤ (2:ℕ)^8).trans
    (Nat.pow_le_pow_right (by decide) vp)
  have e := Nat.mod_add_div t (2^v)
  have l := Nat.mod_lt t (by positivity : 0 < 2^v)
  have f := Nat.mul_le_mul_right (t / 2^v) ge
  unfold k
  rw [Nat.mul_add,Nat.mul_one]
  omega

lemma cheap {t u : ℕ} (hu : 64 ≤ u) (thi : t ≤ 2^(8*u)) :
    2^t*(t+1)^t ≤ 2^(16*u*t) := by
  rw [← mul_pow,pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  have a := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 8*u+2 ≤ 16*u)
  rw [pow_add] at a
  have e : 0 < (2:ℕ)^(8*u) := by positivity
  omega
end ULoad


open UBound USlice Finset

theorem ulam_power_concentration {n t d u v w : ℕ}
    (dn : n = d+t) (hu : 64 ≤ u) (vp : 8 ≤ v) (wp : 0 < w)
    (uv : u ≤ 2^v) (room : 16384*w*v ≤ u)
    (tl : 2^(6*u) ≤ t) (thi : t ≤ 2^(8*u)) (nn : n+2 ≤ 2^(8*u*w))
    (F : Fam n) (anti : Anti F d) (big : n.descFactorial d ≤ F.card) :
    let k := t/2^v+1
    ∃ C ⊆ F, 2^t * (F \ C).card ≤ n.descFactorial d ∧
      ∃ V : Pool n, V.card = t ∧ ∃ z : Word n,
        ∀ x ∈ C, UBound.dist z x V ≤ 20*k + 1 + 20*k*(8*u) := by
  classical
  intro k
  have vu : 16384*v ≤ u := by nlinarith
  have wu : w ≤ u := by nlinarith
  have tp : 0 < t := lt_of_lt_of_le (by positivity) tl
  obtain ⟨tk,width,kl⟩ := ULoad.scale hu vp (show v ≤ u by omega) tl
  have kp : 0 < k := lt_of_lt_of_le (by positivity) kl
  have kn : k ≤ t := by omega
  have wp' : 0 < t/2 := by omega
  obtain ⟨pay,cost,cheapn⟩ := ULoad.coreprice hu vp wp uv room tk kl nn
  have tn : t ≤ (univ : Pool n).card := by simpa using (show t ≤ n by omega)
  obtain ⟨W,_,wt⟩ := exists_subset_card_eq tn
  obtain ⟨C,cf,loss,ready⟩ := UFixed.strongCert dn F W wt wp' (by omega)
    (ULoad.cheap hu thi) (ULoad.initial F W wt)
  have large : n.descFactorial d ≤ 2*C.card := by
    have m : 2 ≤ 2^t := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ t from tp)
    have e := (Nat.mul_le_mul_right (F \ C).card m).trans loss
    rw [card_sdiff_of_subset cf] at e
    omega
  refine ⟨C,cf,loss,ULoad.focusOrder dn thi width kp cost cheapn F C large W wt ready ?_⟩
  intro A B H I a c ha hc hf ig ac bc meet fa gb sf sg mf mg
  have bp : 0 < ((2:ℝ)^u)⁻¹ := by positivity
  have bs : ((2:ℝ)^u)⁻¹ ≤ 1/20000 := by
    rw [← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    exact le_trans (by norm_num : (20000:ℝ) ≤ 2^64)
      (pow_le_pow_right₀ (by norm_num) hu)
  have pp : 0 < ((2:ℝ)^(u*k))⁻¹ := by positivity
  have pu : ((2:ℝ)^(u*k))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  obtain ⟨lo,hi,gain⟩ := UFrequent.gain hu wp nn
  obtain ⟨price,rate,bill⟩ := ULoad.rates hu vp uv vu tk kl kn
  have small := ULoad.bill hu vp wp uv room tk kl
  refine ulam_conditioned_orders_loss (by omega) rfl kp wp' pay bp bs
    (UFrequent.cost hu kl wu nn) lo hi gain pp pu small price rate bill A B H I a c ha hc
    ac bc meet fa gb sf sg mf mg ?_
  intro x hx y hy
  have := anti x (hf hx) y (ig hy)
  omega
