import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.GameTheoryEconomics.HalfBundleConfig
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOneException
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOneExceptionSixSevenths
import AFTD.Kb.Physics.OptionPowerset

/-!
# half_bundle_lottery_one_exception_sharp

Topic: fair_division   Node: 76094e39c8e6

Provenance: original. Related work: OP-4146. Compare arXiv:2612.31277, Lemma 3.1 and Appendix A, on randomized half-share allocations. Here success is required conditional on every individual request.

For any finite numbers n of agents and m of goods with a distinguished agent j, let b be any nonnegative real. Each valuation is nonnegative, monotone and subadditive. Each agent has a prescribed probability distribution on bundles. For each good, the probability that j requests it is at most b, and the sum of its request probabilities over all other agents is at most 1−b. For every agent other than j, each nonempty positive-probability request contains a single good worth at least half the value of the request to that agent. Then there is a half-bundle lottery at rate 6/7. A half-bundle lottery preserves the prescribed distributions, gives pairwise disjoint subsets of the requests and achieves half value with at least the stated conditional probability on every positive-mass request.
-/

noncomputable section
namespace HalfReserve
open Finset HalfMenus
set_option maxHeartbeats 2200000
variable {I : Type} [Fintype I] {m : ℕ}

def blank : I → Option (Fin m) := fun _ => none

lemma blank_ok (S : Bundle m) : valid (blank (I:=I) (m:=m)) ∧
    avoids (blank (I:=I)) S := by simp [blank,valid,avoids]

open scoped Classical in
def best (f : I → Fin m → ℝ) (S : Bundle m) : ℝ :=
  (univ.filter fun a => valid a ∧ avoids a S).sup'
    ⟨blank,mem_filter.mpr ⟨mem_univ _,blank_ok S⟩⟩ (score f)

lemma pick (f : I → Fin m → ℝ) (S : Bundle m) :
    ∃ a, valid a ∧ avoids a S ∧ best f S = score f a := by
  classical
  unfold best
  obtain ⟨a,ha,h⟩ := exists_mem_eq_sup'
    (show (univ.filter fun a : I → Option (Fin m) => valid a ∧ avoids a S).Nonempty from
      ⟨blank,mem_filter.mpr ⟨mem_univ _,blank_ok S⟩⟩) (score f)
  exact ⟨a,(mem_filter.mp ha).2.1,(mem_filter.mp ha).2.2,h⟩

lemma test (f : I → Fin m → ℝ) {S : Bundle m} {a : I → Option (Fin m)}
    (ha : valid a) (h : avoids a S) : score f a ≤ best f S := by
  classical
  exact le_sup' (score f) (mem_filter.mpr ⟨mem_univ _,ha,h⟩)

lemma top (f : I → Fin m → ℝ) {a : I → Option (Fin m)} (ha : valid a) :
    score f a ≤ best f ∅ := test f ha (by simp [avoids])

def damage (f : I → Fin m → ℝ) (S : Bundle m) := best f ∅ - best f S

lemma damage_nn (f : I → Fin m → ℝ) (S : Bundle m) : 0 ≤ damage f S := by
  obtain ⟨a,ha,_,he⟩ := pick f S
  unfold damage
  rw [he]
  exact sub_nonneg.mpr (top f ha)

lemma crossing (f : I → Fin m → ℝ) (A B S : Bundle m) (e : Fin m)
    (hA : A ⊆ S) (hB : B ⊆ S) (h : ∀ d ∈ A, d ∈ B → d = e) :
    damage f A + damage f B ≤ damage f S + damage f {e} := by
  classical
  obtain ⟨o,ho,ho',he⟩ := pick f {e}
  obtain ⟨a,ha,ha',hs⟩ := pick f S
  let t : I → Option (Fin m) := fun i => if routed o a A i then o i else a i
  have ht : valid t := by
    intro i j d hi hj
    unfold t at hi hj
    split at hi <;> split at hj
    · exact ho i j d hi hj
    · exact False.elim (by have := route_eq ha A hj hi; tauto)
    · exact False.elim (by have := route_eq ha A hi hj; tauto)
    · exact ha i j d hi hj
  have ht' : avoids t B := by
    intro i d hd hi
    unfold t at hi
    split at hi
    · rename_i hr
      obtain ⟨k,hk,q⟩ := hr
      have hp : From o a d i := From.start i hi (fun j => ha' j d (hB hd))
      have hd' : d ∈ A := (q.unique ha hp) ▸ hk
      exact ho' i d (mem_singleton.mpr (h d hd' hd)) hi
    exact ha' i d (hB hd) hi
  have hv : avoids (switch o a A) A :=
    fun i d hd => switch_avoid o a A d hd (fun j => ha' j d (hA hd)) i
  have hx : score f t + score f (switch o a A) = score f o + score f a := by
    unfold score
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases u : routed o a A i <;> simp [t,switch,u,add_comm]
  unfold damage
  linarith only [hx,he,hs,test f ht ht',test f (switch_valid ho ha A) hv]

lemma split_loss (f : I → Fin m → ℝ) (g : Price m) {W z : ℝ}
    (bound : ceiling f g W) {S : Bundle m} (hz : under g z S) :
    2*z ≤ 2*(W - best f ∅) + damage f S + ∑ e ∈ S, damage f {e} := by
  classical
  have h (A : Bundle m) (ha : z ≤ g A) : z ≤ W - best f ∅ + damage f A := by
    obtain ⟨a,ht,ht',he⟩ := pick f A
    unfold damage
    linarith only [bound a ht A ht',he,ha]
  let D := S.powerset.filter fun T => z ≤ g T
  have hd : D.Nonempty := ⟨S,mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.refl _),(hz S S (by simp)).elim id id⟩⟩
  obtain ⟨A,hA,hmin⟩ := exists_min_image D Finset.card hd
  obtain ⟨hA,hzA⟩ := mem_filter.mp hA
  have hsub := mem_powerset.mp hA
  rcases A.eq_empty_or_nonempty with hem|⟨e,he⟩
  · subst A
    have ht := h ∅ hzA
    simp only [damage,sub_self,add_zero] at ht
    linarith only [ht,damage_nn f S,sum_nonneg (s:=S) (fun e _ => damage_nn f {e})]
  have hlt : ¬z ≤ g (A.erase e) := by
    intro h'
    exact (card_erase_lt_of_mem he).not_ge (hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans hsub),h'⟩))
  let B := S \ A.erase e
  have hzB : z ≤ g B := (hz (A.erase e) B (by
    intro d hd
    simp only [B,mem_union,mem_sdiff]
    tauto)).resolve_left hlt
  have hab : ∀ d ∈ A, d ∈ B → d = e := by
    intro d hd h'
    exact by_contra (fun hne => (mem_sdiff.mp h').2 (mem_erase.mpr ⟨hne,hd⟩))
  have hsingle : damage f {e} ≤ ∑ d ∈ S, damage f {d} :=
    single_le_sum (f:=fun d => damage f {d}) (fun d _ => damage_nn f _) (hsub he)
  linarith only [hsingle,h A hzA,h B hzB,crossing f A B S e hsub sdiff_subset hab]
end HalfReserve
end

noncomputable section
namespace HalfReserve
open Finset HalfMenus
set_option maxHeartbeats 2000000
variable {I : Type} [Fintype I] {m : ℕ} {b W c : ℝ}

lemma unused (f : I → Fin m → ℝ) {a : I → Option (Fin m)} (ha : valid a) :
    score (fun i e => f i e - damage f {e}) a + (∑ e, damage f {e}) ≤ best f ∅ := by
  classical
  obtain ⟨o,ho,_,he⟩ := pick f ∅
  have opt : ∀ d, valid d → score f d ≤ score f o := by
    intro d hd
    rw [← he]
    exact top f hd
  have h (e : Fin m) :
      damage f {e} ≤ cost f o a {e} + ∑ i, ticket a i e * damage f {e} := by
    by_cases hu : ∀ j, a j ≠ some e
    · have ht : avoids (switch o a {e}) {e} := by
        intro i d hd
        rw [mem_singleton] at hd
        subst d
        exact switch_avoid o a {e} e (by simp) hu i
      apply le_add_of_le_of_nonneg
      · unfold damage cost
        rw [he]
        exact sub_le_sub_left (test f (switch_valid ho ha _) ht) _
      · simp [ticket,hu]
    push Not at hu
    obtain ⟨i,hi⟩ := hu
    apply le_add_of_nonneg_of_le (sub_nonneg.mpr (opt _ (switch_valid ho ha _)))
    have hn (j : I) : 0 ≤ ticket a j e * damage f {e} :=
      mul_nonneg (by unfold ticket; split <;> norm_num) (damage_nn f _)
    simpa [ticket,hi] using single_le_sum (f:=fun j => ticket a j e * damage f {e})
      (fun j _ => hn j) (mem_univ i)
  have hsum := sum_le_sum (s:=univ) (fun e _ => h e)
  rw [sum_add_distrib,← cost_sum f o ha univ,sum_comm (s:=univ) (t:=univ)
    (f:=fun e i => ticket a i e * damage f {e})] at hsum
  have hs : score f a = score (fun i e => f i e - damage f {e}) a +
      ∑ i, ∑ e, ticket a i e * damage f {e} := by
    unfold score
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    cases hi : a i <;> simp [ticket,hi,worth]
  linarith only [he,hs,hsum,cost_le f ho ha opt]

lemma slack (f x : I → Fin m → ℝ)
    (hx : ∀ i e, 0 ≤ x i e) (hr : ∀ i, ∑ e, x i e ≤ 1)
    (hc : ∀ e, ∑ i, x i e ≤ 1-b) (hb : 0 ≤ b) :
    revenue f x + b * (∑ e, damage f {e}) ≤ best f ∅ := by
  obtain ⟨a,ha,h⟩ := round_pay (fun i e => f i e - damage f {e}) x hx hr
    (fun e => (hc e).trans (by linarith))
  have hs : (∑ i, ∑ e, x i e * damage f {e}) ≤ (1-b) * (∑ e, damage f {e}) := by
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun e _ => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hc e) (damage_nn f _)
  simp only [revenue,mul_sub,sum_sub_distrib] at h
  unfold revenue
  linarith only [hs,h,unused f ha]

lemma avg_damage (f : I → Fin m → ℝ) (p : Price m)
    (hp : p ∈ Lottery ℝ (Bundle m))
    (hl : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b) (hb : 0 ≤ b) :
    (∑ S, damage f S * p S) ≤ b * best f ∅ := by
  obtain ⟨o,ho,_,he⟩ := pick f ∅
  have opt : ∀ d, valid d → score f d ≤ score f o := by
    intro d hd
    rw [← he]
    exact top f hd
  have ha : valid (blank (I:=I) (m:=m)) := (blank_ok ∅).1
  have ht := avg_cost f ho ha opt p hl hb
  have h0 : score f blank = 0 := by simp [blank,score,worth]
  rw [h0,sub_zero,← he] at ht
  refine le_trans (sum_le_sum fun S _ => mul_le_mul_of_nonneg_right ?_ (hp.1 S)) ht
  have h : avoids (switch o blank S) S := by
    intro i d hd
    exact switch_avoid o blank S d hd (by simp [blank]) i
  unfold damage cost
  rw [he]
  exact sub_le_sub_left (test f (switch_valid ho ha _) h) _

lemma pivot_pack (f x : I → Fin m → ℝ) (g v p : Price m)
    (hx : ∀ i e, 0 ≤ x i e) (hr : ∀ i, ∑ e, x i e ≤ 1)
    (hc : ∀ e, ∑ i, x i e ≤ 1-b)
    (hg : 0 ≤ g ∅) (hv : ∀ S, under g (v S) S)
    (hp : p ∈ Lottery ℝ (Bundle m))
    (hl : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b) (hb : 0 ≤ b)
    (h0 : 0 ≤ c) (h1 : c * (1+b/2) ≤ 1)
    (bound : ceiling f g W) :
    c * (revenue f x + ∑ S, v S * p S) ≤ W := by
  have he : (∑ S : Bundle m, (∑ e ∈ S, damage f {e}) * p S) ≤
      b * (∑ e, damage f {e}) := by
    have aux (S : Bundle m) : (∑ e ∈ S, damage f {e}) * p S =
        ∑ e, (if e ∈ S then p S else 0) * damage f {e} := by
      rw [mul_comm,mul_sum]
      simp only [ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
    simp_rw [aux]
    rw [sum_comm,mul_sum]
    exact sum_le_sum fun e _ => by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hl e) (damage_nn f _)
  have hx' := slack f x hx hr hc hb
  have hx'' : revenue f x ≤ best f ∅ := (le_add_of_nonneg_right
    (mul_nonneg hb (sum_nonneg fun e _ => damage_nn f {e}))).trans hx'
  have hu : best f ∅ ≤ W := by
    obtain ⟨o,ho,ho',he'⟩ := pick f ∅
    linarith only [hg,he',bound _ ho _ ho']
  have hn : 0 ≤ W := by
    have : 0 ≤ best f ∅ := by
      simpa [score,blank,worth] using top f (blank_ok (∅ : Bundle m)).1
    exact this.trans hu
  have h := sum_le_sum (s:=univ) fun S _ => mul_le_mul_of_nonneg_right
    (split_loss f g bound (hv S)) (hp.1 S)
  simp only [add_mul,sum_add_distrib,← mul_sum,hp.2,mul_one] at h
  have bound' : revenue f x + (∑ S, v S * p S) ≤ (1+b/2)*W := by
    have h' : (∑ S, 2*v S*p S) = 2*(∑ S, v S*p S) := by
      rw [mul_sum]; simp only [mul_assoc]
    linarith only [h',h,he,hx',hx'',avg_damage f p hp hl hb,mul_le_mul_of_nonneg_left hu hb]
  linarith only [mul_le_mul_of_nonneg_left bound' h0,mul_le_mul_of_nonneg_right h1 hn]
end HalfReserve
end

set_option maxHeartbeats 2200000
open Finset HalfMenus HalfReserve

theorem half_bundle_lottery_one_exception_sharp
    {n m : ℕ} (j : Fin n) (b : ℝ) (v p : Fin n → Finset (Fin m) → ℝ)
    (hb : 0 ≤ b)
    (hv : ∀ i, is_monotone_valuation (v i) ∧ ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (hp : ∀ i, p i ∈ Lottery ℝ (Finset (Fin m)))
    (hl : ∀ e, (∑ S, if e ∈ S then p j S else 0) ≤ b)
    (hr : ∀ e, (∑ i : {i // i ≠ j}, ∑ S, if e ∈ S then p i.val S else 0) ≤ 1-b)
    (hs : ∀ i, i ≠ j → ∀ S, 0 < p i S → S ≠ ∅ → ∃ e ∈ S, v i S ≤ 2 * v i {e}) :
    half_bundle_lottery v p (6/7) := by
  rcases le_or_gt (1/3) b with hgap|hgap
  · exact half_bundle_lottery_one_exception_six_sevenths j b v p hb hv hp hl hr hs (Or.inr hgap)
  have hc : (0:ℝ) ≤ 6/7 := by norm_num
  have hc1 : (6:ℝ)/7 ≤ 1 := by norm_num
  have hg : (6:ℝ)/7 * (1+b/2) ≤ 1 := by linarith
  let c : ℝ := 6/7
  classical
  refine HalfMenus.access v p (fun i => (hv i).1) hp c hc hc1 ?_
  intro w
  let F (i : Fin n) := gain (v i) (w i)
  let G (i : Fin n) := uplift (v i) (p i) (w i)
  let f (i : {i // i ≠ j}) (e : Fin m) := F i.val {e}
  choose x hx hx1 hx2 hx3 using fun i : {i // i ≠ j} =>
    atomize (hv i.val).1 (hp i.val) (hs i.val i.property) (w i.val)
  let D := univ.filter fun X : Fin n → Bundle m =>
    ∀ i k, i ≠ k → Disjoint (X i) (X k)
  have hD : D.Nonempty := ⟨fun _ => ∅,by simp [D]⟩
  obtain ⟨X,hX,hmax⟩ := exists_max_image D (fun X => ∑ i, F i (X i)) hD
  let W := ∑ i, F i (X i)
  have bound : ceiling f (F j) W := by
    intro a ha T hT
    obtain ⟨Y,hY,he⟩ := realize F j (by simp [F,gain]) a ha T hT
    exact he.le.trans (hmax Y (mem_filter.mpr ⟨mem_univ _,hY⟩))
  have hxc (e : Fin m) : (∑ i, x i e) ≤ 1-b :=
    (sum_le_sum (fun i _ => hx2 i e)).trans (hr e)
  have h := pivot_pack f x (F j) (G j) (p j) hx hx1 hxc (gain_nn (hv j).1 _ _)
    (uplift_cover (hv j).1 (hv j).2 _ _) (hp j) hl hb hc hg bound
  refine ⟨X,(mem_filter.mp hX).2,le_trans (mul_le_mul_of_nonneg_left ?_ hc) h⟩
  change (∑ i, ∑ S, G i S * p i S) ≤ _
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun i => ∑ S, G i S * p i S) j,add_comm]
  exact add_le_add (sum_le_sum (fun i _ => hx3 i)) le_rfl
