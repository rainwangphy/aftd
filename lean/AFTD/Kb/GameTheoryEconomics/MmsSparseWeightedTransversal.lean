import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsRobustProtectedLossCollision
import AFTD.Kb.GameTheoryEconomics.MmsForbiddenLightReveal
import AFTD.Kb.GameTheoryEconomics.MmsIntersectingWordGap
import AFTD.Kb.GameTheoryEconomics.MmsLargeProtectedLossCollision

/-!
# mms_sparse_weighted_transversal

Topic: fair_division   Node: 256176dd9d1f

Provenance: helper lemma. OP-4106, session 4 of subadditive_half_mms. Derived here for the protected loss argument in state/campaigns/subadditive_half_mms/session4.md. Compare arXiv:2612.31277 §4, arXiv:1904.02595 and arXiv:2610.29044 on direct products and arXiv:2203.13379 on spread families.

Let q ≥ 2000000, n ≤ q+1, and 128(D+1)log(q+1) ≤ q. At each of n positions choose one of q symbols. Suppose directed forbidden pairs of symbols at ordered pairs of positions number at most q²/4 incident to any one position, counting both incoming and outgoing and counting those at the same position twice. There are also n cost functions k, each a sum of nonnegative integer costs per position and symbol. Each summand is at most D and the sum of its table over all positions and symbols is at most qD for each cost function. There is a word avoiding all directed restrictions between distinct positions with every cost at most q/16.
-/

set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
namespace MmsLarge.Thin
noncomputable section
open Finset Classical
variable {I : Type} [Fintype I] [DecidableEq I] {r q : ℕ} [NeZero q] [NeZero r]

def count (R : Ban I q) (i j : I) := ∑ a, (R i j a).card
def cost (R : Ban I q) (i j : I) := count R i j + count R j i

def Light (r : ℕ) (R : Ban I q) (S : Finset I) :=
  ∀ i ∈ S, 4*(∑ j ∈ S, cost R i j) ≤ r^2

lemma less {R : Ban I q} {T S : Finset I} (thin : Light r R S) (s : T ⊆ S) :
    Light r R T :=
  fun i hi => le_trans (Nat.mul_le_mul_left 4
    (sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => Nat.zero_le _))) (thin i (s hi))

lemma ignore (v : I → Fin r → Fin q) (R : Ban I q) (T : Finset I)
    (i : I) (hi : i ∉ T) (z : X I r) (a : Fin r) :
    sat v R T (Function.update z i a) ↔ sat v R T z := by
  have eq (k : I) (hk : k ∈ T) : Function.update z i a k = z k :=
    Function.update_of_ne (fun e : k = i => hi (e ▸ hk)) _ _
  constructor
  · intro h k hk l hl ne
    simpa only [eq k hk,eq l hl] using h k hk l hl ne
  · intro h k hk l hl ne
    simpa only [eq k hk,eq l hl] using h k hk l hl ne

lemma rare (v : I → Fin r → Fin q) (R : Ban I q) (T : Finset I)
    (i j : I) (ij : i ≠ j) (hi : i ∉ T) (hj : j ∉ T)
    (ini : Function.Injective (v i)) (inj : Function.Injective (v j)) :
    av (fun z : X I r => flag (sat v R T z ∧ v j (z j) ∈ R i j (v i (z i)))) ≤
      ((count R i j:ℝ) / (r:ℝ)^2)*chance v R T := by
  let U (a : Fin r) := univ.filter fun b => v j b ∈ R i j (v i a)
  have half (a) :
      av (fun z => flag (sat v R T z ∧ v j (z j) ∈ R i j (v i a))) ≤
        ((R i j (v i a)).card:ℝ)/r*chance v R T := by
    unfold chance
    rw [refresh j,←scale]
    apply mono
    intro z
    by_cases hz : sat v R T z
    case neg => simp [ignore v R T j hj,hz,flag,zero]
    simp only [ignore v R T j hj,hz,true_and,Function.update_self,
      show flag True = 1 from if_pos trivial,mul_one]
    have le : (U a).card ≤ (R i j (v i a)).card :=
      card_le_card_of_injOn (v j) (fun b hb => (mem_filter.mp hb).2) inj.injOn
    have e : ∑ b, flag (v j b ∈ R i j (v i a)) = ((U a).card:ℝ) := by
      simp only [flag_eq,←sum_filter,sum_const,nsmul_eq_mul,mul_one,U]
    unfold av
    rw [e,Fintype.card_fin]
    exact div_le_div_of_nonneg_right (by exact_mod_cast le) (by positivity)
  have c : (∑ a, ((R i j (v i a)).card:ℝ)) ≤ count R i j := by
    have z := sum_le_sum_of_subset_of_nonneg (s:=univ.image (v i))
      (subset_univ _) (f:=fun a => (R i j a).card) (fun _ _ _ => Nat.zero_le _)
    rw [sum_image ini.injOn] at z
    unfold count
    exact_mod_cast z
  rw [refresh i]
  simp only [ignore v R T i hi,Function.update_of_ne ij.symm,Function.update_self]
  rw [commute]
  apply (mono half).trans
  have pc : 0 ≤ chance v R T := nn fun _ => flag_nonneg _
  have pr : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  change (∑ a, ((R i j (v i a)).card:ℝ)/r*chance v R T) / Fintype.card (Fin r) ≤ _
  rw [←sum_mul,←sum_div,Fintype.card_fin]
  field_simp
  <;> nlinarith only [mul_le_mul_of_nonneg_right c pc]


lemma insertion (v : I → Fin r → Fin q) (R : Ban I q) (T : Finset I)
    (i : I) (hi : i ∉ T)
    (inj : ∀ j ∈ insert i T, Function.Injective (v j)) :
    chance v R T ≤ chance v R (insert i T) + ∑ j ∈ T, (cost R i j:ℝ)/(r:ℝ)^2*chance v R (T.erase j) := by
  let A (z : X I r) (j : I) := sat v R (T.erase j) z ∧ v j (z j) ∈ R i j (v i (z i))
  let B (z : X I r) (j : I) := sat v R (T.erase j) z ∧ v i (z i) ∈ R j i (v j (z j))
  have le (z) : flag (sat v R T z) ≤ flag (sat v R (insert i T) z) +
      ∑ j ∈ T, (flag (A z j)+flag (B z j)) := by
    have step : sat v R T z ∧ ¬ sat v R (insert i T) z → ∃ j ∈ T, A z j ∨ B z j := by
      rintro ⟨s,n⟩
      unfold sat respects at n
      push Not at n
      obtain ⟨j,hj,k,hk,ne,hit⟩ := n
      rcases mem_insert.mp hj with rfl|a
      · have b : k ∈ T := (mem_insert.mp hk).resolve_left ne.symm
        exact ⟨_,b,Or.inl ⟨sub_sat s (erase_subset _ _),hit⟩⟩
      rcases mem_insert.mp hk with rfl|b
      · exact ⟨_,a,Or.inr ⟨sub_sat s (erase_subset _ _),hit⟩⟩
      exact False.elim (s _ a _ b ne hit)
    have res := (flag_union T (fun j => A z j ∨ B z j) step).trans
      (sum_le_sum fun j _ => flag_or _ _)
    refine le_trans ?_ (add_le_add le_rfl res)
    by_cases a : sat v R T z <;> by_cases b : sat v R (insert i T) z <;>
      simp [flag,a,b]
  have t := mono le
  rw [plus,distribute] at t
  apply t.trans
  refine add_le_add le_rfl (sum_le_sum ?_)
  intro j hj
  have ne : i ≠ j := fun e => hi (e.symm ▸ hj)
  have i0 : i ∉ T.erase j := fun h => hi (mem_erase.mp h).2
  have a : av (fun z => flag (A z j)) ≤ (count R i j:ℝ)/(r:ℝ)^2*chance v R (T.erase j) :=
    rare v R _ i j ne i0 (notMem_erase _ _) (inj i (mem_insert_self _ _)) (inj j (mem_insert_of_mem hj))
  have b : av (fun z => flag (B z j)) ≤ (count R j i:ℝ)/(r:ℝ)^2*chance v R (T.erase j) :=
    rare v R _ j i ne.symm (notMem_erase _ _) i0 (inj j (mem_insert_of_mem hj)) (inj i (mem_insert_self _ _))
  rw [plus,cost,Nat.cast_add,add_div,add_mul]
  exact add_le_add a b

lemma positive_chance (v : I → Fin r → Fin q) (R : Ban I q)
    (T : Finset I) (inj : ∀ i ∈ T, Function.Injective (v i))
    (size : Light r R T) :
    0 < chance v R T ∧ ∀ i ∈ T, chance v R (T.erase i) ≤ 2*chance v R T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases empty : T = ∅
    · subst T; simp [chance,sat,respects,flag,const]
    have step (i : I) (hi : i ∈ T) : 0 < chance v R T ∧
        chance v R (T.erase i) ≤ 2*chance v R T := by
      let U := T.erase i
      have ss : U ⊂ T := erase_ssubset hi
      have sz : Light r R U := less size ss.1
      obtain ⟨pos,est⟩ := ih U ss (fun j hj => inj _ (ss.1 hj)) sz
      have eq : insert i U = T := insert_erase hi
      have le := insertion v R U i (notMem_erase _ _) (by rwa [eq])
      rw [eq] at le
      have h : (∑ j ∈ U, (cost R i j:ℝ)/(r:ℝ)^2*chance v R (U.erase j)) ≤ chance v R U / 2 := by
        have a := sum_le_sum (s := U) fun j hj =>
          mul_le_mul_of_nonneg_left (est _ hj) (show 0 ≤ (cost R i j:ℝ)/(r:ℝ)^2 by positivity)
        rw [←sum_mul,←sum_div] at a
        apply a.trans
        have small := le_trans (Nat.mul_le_mul_left 4 (sum_le_sum_of_subset_of_nonneg ss.1
          (f:=cost R i) (fun _ _ _ => Nat.zero_le _))) (size i hi)
        have z : 4*(∑ j ∈ U, (cost R i j:ℝ)) ≤ (r:ℝ)^2 := by exact_mod_cast small
        have pr : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
        field_simp
        <;> nlinarith only [mul_le_mul_of_nonneg_right z pos.le,z]
      change 0 < chance v R T ∧ chance v R U ≤ 2*chance v R T
      constructor <;> linarith only [pos,le,h]
    obtain ⟨k,hk⟩ := nonempty_iff_ne_empty.mpr empty
    exact ⟨(step k hk).1,fun i hi => (step i hi).2⟩


variable {D : ℕ}
open MmsNetwork.Net

def bills (k : I → Fin q → ℕ) (T : Finset I) (v : I → Fin r → Fin q) (z : X I r) :=
  ∑ i ∈ T, k i (v i (z i))

def rate (D r : ℕ) (k : I → Fin q → ℕ) (i : I) :=
  2 * (∑ a, (k i a:ℝ)) / (((D:ℝ)+1) * r)

lemma bill_bound (v : I → Fin r → Fin q) (R : Ban I q) (T : Finset I)
    (inj : ∀ i ∈ T, Function.Injective (v i))
    (thin : Light r R T) (k : I → Fin q → ℕ) (bound : ∀ i a, k i a ≤ D)
    (S : Finset I) (s : S ⊆ T) :
    av (fun z => flag (sat v R T z) * price D (bills k S v z)) ≤
      Real.exp (∑ j ∈ S, rate D r k j) * chance v R T := by
  induction S using Finset.induction_on generalizing T with
  | empty => simp [bills,price_one,chance]
  | @insert i S hi ih =>
    let U := T.erase i
    have ti := s (mem_insert_self _ _)
    have st : S ⊆ T := (subset_insert _ _).trans s
    have su : S ⊆ U := fun j hj => mem_erase.mpr
      ⟨fun e => hi (e ▸ hj),st hj⟩
    have injU : ∀ j ∈ U, Function.Injective (v j) := fun j hj => inj _ (mem_of_mem_erase hj)
    let Z := Real.exp (∑ j ∈ S, rate D r k j)
    let f (z : X I r) := price D (bills k S v z)
    let G (A : Finset I) (z) := flag (sat v R A z) * f z
    let C (z : X I r) := (k i (v i (z i)):ℝ)
    let m := (∑ a, (k i a:ℝ)) / (r:ℝ)
    have nnG (A z) : 0 ≤ G A z := mul_nonneg (flag_nonneg _) (price_pos _).le
    have step (z) : flag (sat v R T z) * price D (bills k (insert i S) v z) ≤
        G T z + C z * G U z / ((D:ℝ)+1) := by
      have h : bills k (insert i S) v z = bills k S v z + k i (v i (z i)) := by
        rw [bills,sum_insert hi,add_comm]; rfl
      rw [h]
      by_cases hz : sat v R T z
      · have a : sat v R U z := sub_sat hz (erase_subset _ _)
        simp only [G,show flag _ = 1 from if_pos hz,show flag _ = 1 from if_pos a,one_mul]
        exact (price_growth _ _ (bound _ _)).trans_eq (by unfold f C; ring)
      rw [show flag _ = 0 from if_neg hz,zero_mul]
      exact add_nonneg (nnG _ _) (div_nonneg (mul_nonneg (by unfold C; positivity)
        (nnG _ _)) (by positivity))
    have stable (z : X I r) (b : Fin r) : G U (Function.update z i b) = G U z := by
      have e : bills k S v (Function.update z i b) = bills k S v z := by
        apply sum_congr rfl
        intro j hj
        rw [Function.update_of_ne (show j ≠ i from fun d => hi (d ▸ hj))]
      simp only [G,f,e,ignore v R U i (notMem_erase _ _)]
    have avg : av (fun z => C z * G U z) ≤ m * av (G U) := by
      rw [refresh i,←scale m]
      apply mono
      intro z
      simp only [C,stable,Function.update_self,right]
      apply mul_le_mul_of_nonneg_right _ (nnG _ _)
      unfold av m
      rw [Fintype.card_fin]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have a := sum_le_sum_of_subset_of_nonneg (s:=univ.image (v i))
        (subset_univ _) (f:=fun a => (k i a:ℝ)) (by intros; positivity)
      rwa [sum_image (inj i ti).injOn] at a
    have up : av (G U) ≤ Z * (2 * chance v R T) :=
      (ih U injU (less thin (erase_subset _ _)) su).trans
        (mul_le_mul_of_nonneg_left ((positive_chance v R T inj thin).2 _ ti) (Real.exp_pos _).le)
    have last : av (G T) ≤ Z * chance v R T := ih T inj thin st
    have a := mono step
    simp only [div_eq_mul_inv,plus,right] at a
    apply a.trans
    have m0 : 0 ≤ m := by unfold m; positivity
    apply le_trans (add_le_add last (mul_le_mul_of_nonneg_right
      (avg.trans (mul_le_mul_of_nonneg_left up m0)) (by positivity)))
    rw [sum_insert hi,Real.exp_add]
    have cp := (positive_chance v R T inj thin).1
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le) cp.le)
    unfold m Z rate
    exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev]; ring)

lemma little (v : I → Fin r → Fin q) (R : Ban I q) (T : Finset I)
    (inj : ∀ i ∈ T, Function.Injective (v i)) (thin : Light r R T)
    (k : I → I → Fin q → ℕ) (bound : ∀ j i a, k j i a ≤ D)
    (total : ∀ j, ∑ i ∈ T, ∑ a, k j i a ≤ q*D)
    (qs : q ≤ 9*r) (big : 2000000 ≤ q) (size : Fintype.card I ≤ q+1)
    (room : 128*((D:ℝ)+1)*Real.log ((q:ℝ)+1) ≤ q) :
    ∃ z, sat v R T z ∧ ∀ j, 16*bills (k j) T v z ≤ q := by
  have cp := (positive_chance v R T inj thin).1
  have up (j) : av (fun z => flag (sat v R T z) * price D (bills (k j) T v z)) ≤
      Real.exp 18 * chance v R T := by
    refine (bill_bound v R T inj thin (k j) (bound j) T (Subset.refl _)).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) cp.le)
    simp only [rate,←sum_div,←mul_sum]
    have a : ∑ i ∈ T, ∑ b, (k j i b:ℝ) ≤ (q:ℝ)*D := by exact_mod_cast total j
    have b : (q:ℝ) ≤ 9*r := by exact_mod_cast qs
    have pr : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
    field_simp
    <;> nlinarith only [a,mul_le_mul_of_nonneg_right b (show (0:ℝ) ≤ D by positivity),
      show (0:ℝ) ≤ r by positivity]
  have pq : (2000000:ℝ) ≤ q := by exact_mod_cast big
  have lo : 7 ≤ Real.log ((q:ℝ)+1) := by
    apply Real.le_log_iff_exp_le (by positivity) |>.mpr
    have c : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have d := pow_le_pow_left₀ (Real.exp_pos 1).le c.le 7
    rw [←Real.exp_nat_mul] at d
    norm_num at d
    linarith
  have high (m : ℕ) (h : ¬ 16*m ≤ q) :
      ((q:ℝ)+1)*Real.exp 19 ≤ price D m := by
    have z : (q:ℝ) < 16*m := by exact_mod_cast lt_of_not_ge h
    rw [←Real.exp_log (show (0:ℝ) < q+1 by positivity),←Real.exp_add,price]
    apply Real.exp_le_exp.mpr
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [room,z,mul_le_mul_of_nonneg_left lo (show (0:ℝ) ≤ (D:ℝ)+1 by positivity)]
  by_contra! bad
  have le (z) : ((q:ℝ)+1)*Real.exp 19 * flag (sat v R T z) ≤
      ∑ j, flag (sat v R T z) * price D (bills (k j) T v z) := by
    by_cases hz : sat v R T z
    case neg => simp [flag,hz]
    obtain ⟨j,hj⟩ := bad z hz
    rw [show flag _ = 1 from if_pos hz,mul_one]
    simp only [one_mul]
    exact (high _ (not_le.mpr hj)).trans
      (single_le_sum (f:=fun u => price D (bills (k u) T v z)) (fun _ _ => (price_pos _).le) (mem_univ j))
  have a := mono le
  rw [scale,distribute] at a
  have b := a.trans (sum_le_sum fun j _ => up j)
  rw [sum_const,nsmul_eq_mul,card_univ] at b
  have small : (Fintype.card I:ℝ) ≤ q+1 := by exact_mod_cast size
  change ((q:ℝ)+1)*Real.exp 19*chance v R T ≤ _ at b
  have c := mul_pos (Real.exp_pos 18) cp
  have d := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by norm_num : (18:ℝ)<19))
    (show (0:ℝ) < q+1 by positivity)
  linarith only [b,mul_lt_mul_of_pos_right d cp,mul_le_mul_of_nonneg_right small c.le]

end
end MmsLarge.Thin

theorem mms_sparse_weighted_transversal (n q D : ℕ) (hq : 2000000 ≤ q)
    (hn : n ≤ q+1) (size : 128*((D:ℝ)+1)*Real.log ((q:ℝ)+1) ≤ q)
    (R : Fin n → Fin n → Fin q → Finset (Fin q))
    (light : ∀ i, 4*(∑ j, ((∑ a, (R i j a).card) + (∑ b, (R j i b).card))) ≤ q^2)
    (k : Fin n → Fin n → Fin q → ℕ) (bound : ∀ j i a, k j i a ≤ D)
    (total : ∀ j, ∑ i, ∑ a, k j i a ≤ q*D) :
    ∃ x : Fin n → Fin q, (∀ i j, i ≠ j → x j ∉ R i j (x i)) ∧
      ∀ j, 16*(∑ i, k j i (x i)) ≤ q := by
  classical
  haveI : NeZero q := ⟨by omega⟩
  obtain ⟨x,h,u⟩ := MmsLarge.Thin.little (fun _ a => a) R Finset.univ
    (fun _ _ => Function.injective_id) (fun i _ => light i) k bound total
    (by omega) hq (by simpa using hn) size
  exact ⟨x,fun i j => h i (Finset.mem_univ _) j (Finset.mem_univ _),u⟩
