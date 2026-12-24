import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetFourFractionalPrices
import AFTD.Kb.GameTheoryEconomics.CondorcetFourScanPrices

/-!
# condorcet_four_fractional_step

Topic: social_choice   Node: ac075b8b649e

Provenance: helper lemma. OP-4157, IN-2704. Independent extension of the adaptive scan by interpolation of slot prices with simultaneous roles at three levels. Experiments 76947, 76955 and 76962. See state/campaigns/condorcet_four_tools/fractional_scan.md and the AFTD tool condorcet_fractional_scan.

For a scan of at most four groups of at most four slots, interpolate the price by retaining each vertex independently with a prescribed probability. A tested vertex outside the remaining set hits precisely the rows H containing it. For y in [0,1] and nonnegative slack e, assume its weight plus e covers the charge at 1−y, or 2y is at most e, or no group is hit. Lower the remaining weights on failure and raise them on a pass in the stated ratio. Then the expected continuation price including the loss on an outer success is at most the old price plus e.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

open Finset Third
namespace Fractional
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
noncomputable def rate : ℕ → ℝ
  | 0 => 0
  | 1 => 0.694
  | 2 => 0.883
  | 3 => 0.9455
  | _ => 0.97275

lemma rateOK (k : ℕ) : 0 ≤ rate k ∧ rate k ≤ 0.97275 := by
  unfold rate
  split <;> norm_num

lemma stepOK (k : ℕ) : rate k ≤ rate (k+1) := by
  rcases k with _|_|_|_|k <;> norm_num [rate]
  exact le_rfl

lemma qOK {x : ℝ} (hx : x ≤ 1) : 0 ≤ q x ∧ q x ≤ 1 := by
  refine ⟨?_,min_le_left _ _⟩
  unfold q; simp only [le_min_iff]
  constructor
  · norm_num
  exact ⟨by linarith,by linarith,by linarith⟩

lemma qLip (x z e : ℝ) (he : 0 ≤ e) (h : z ≤ x+e) : q x ≤ q z + 2*e := by
  have d : q x ≤ 1 ∧ q x ≤ 1.07-0.14*x ∧ q x ≤ 1.25-0.41*x ∧ q x ≤ 1.825-1.2*x := by
    simpa only [q,le_min_iff] using (le_refl (q x))
  rw [← sub_le_iff_le_add]
  unfold q
  simp only [le_min_iff]
  unfold q at d
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma stepCost {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (hk : k < 4) :
    (q x-rate (k+1)) ≤ rate (k+1)-rate k ∧
    x*(q x-rate (k+1)) ≤ (1-x)*(rate (k+1)-rate k) := by
  have d : q x ≤ 1 ∧ q x ≤ 1.07-0.14*x ∧ q x ≤ 1.25-0.41*x ∧ q x ≤ 1.825-1.2*x := by
    simpa only [q,le_min_iff] using (le_refl (q x))
  have e : q x-rate (k+1) ≤ rate (k+1)-rate k := by
    interval_cases k <;> norm_num [rate] <;> linarith only [d.1]
  refine ⟨e,?_⟩
  rcases le_total x (1/2) with h|h
  · exact (mul_le_mul_of_nonneg_left e hx).trans (mul_le_mul_of_nonneg_right
      (by linarith) (sub_nonneg.mpr (stepOK k)))
  interval_cases k <;> norm_num [rate]
  · linarith only [mul_le_mul_of_nonneg_left d.2.2.2 hx,sq_nonneg (2.4*x-1.825)]
  · linarith only [mul_le_mul_of_nonneg_left d.2.2.1 hx,sq_nonneg (0.82*x-0.556)]
  · linarith only [mul_le_mul_of_nonneg_left d.2.1 hx,sq_nonneg (0.28*x-0.187)]
  · linarith only [mul_le_mul_of_nonneg_left d.2.1 hx,sq_nonneg (x-0.5),h]

lemma role {y : ℝ} (hy : 0 ≤ y) (hi : y ≤ 1) (s : ℕ) (small : s ≤ 4) (k : ℕ) (hk : k < 4) :
    (1-y)*y^s*ratio s*(max (rate (k+1)) (q (1-y))-rate (k+1)) ≤
      y*(rate (k+1)-rate k) := by
  have hp := sub_nonneg.mpr hi
  have diff := sub_nonneg.mpr (stepOK k)
  obtain ⟨a,b⟩ := stepCost hp k hk
  rcases le_total (q (1-y)) (rate (k+1)) with h|h
  · rw [max_eq_left h,sub_self,mul_zero]; exact mul_nonneg hy diff
  rw [max_eq_right h]
  rw [sub_sub_cancel] at b
  have c := sub_nonneg.mpr h
  rcases le_total y (1/2) with e|e
  · have p : y^s*ratio s ≤ 1 := by
      have z := pow_le_pow_left₀ hy e s
      interval_cases s <;> norm_num [ratio] at z ⊢ <;> linarith
    apply le_trans _ b
    rw [mul_assoc (1-y) (y^s)]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left p hp).trans_eq (mul_one _)) c
  have p : (1-y)*y^s*ratio s ≤ y := by
    interval_cases s <;> norm_num [ratio]
    · linarith
    · nlinarith
    · linarith [mul_nonneg hy (sq_nonneg (2*y-1))]
    · linarith [mul_nonneg (mul_nonneg hy (sq_nonneg (3*y-2))) (show 0 ≤ 2*y+2/3 by linarith)]
    · linarith only [mul_nonneg (mul_nonneg hy (sq_nonneg (4*y-3))) (by positivity : (0:ℝ) ≤ 0.5*y^2+0.25*y+0.09375),hy]
  exact (mul_le_mul_of_nonneg_right p c).trans (mul_le_mul_of_nonneg_left a hy)

variable {X : Type} [DecidableEq X]
def unitW (W : Finset X) (w : X → ℝ) := ∀ i ∈ W, 0 ≤ w i ∧ w i ≤ 1

noncomputable def prob (W : Finset X) (w : X → ℝ) (D : Finset X) :=
  ∏ i ∈ W, if i ∈ D then w i else 1-w i

noncomputable def mix (W : Finset X) (w : X → ℝ) (f : Finset X → ℝ) :=
  ∑ D ∈ W.powerset, prob W w D * f D

lemma start (w : X → ℝ) (f : Finset X → ℝ) : mix ∅ w f = f ∅ := by simp [mix,prob]

lemma grow {i : X} {W : Finset X} (h : i ∉ W) (w : X → ℝ) (f : Finset X → ℝ) :
    mix (insert i W) w f = (1-w i)*mix W w f + w i*mix W w (fun D => f (insert i D)) := by
  unfold mix
  rw [sum_powerset_insert h,mul_sum,mul_sum]
  apply congrArg₂ (·+·)
  · apply sum_congr rfl
    intro D hd
    have hi := notMem_mono (mem_powerset.mp hd) h
    simp [prob,prod_insert h,hi,mul_assoc]
  · apply sum_congr rfl
    intro D hd
    have e : prob W w (insert i D) = prob W w D := by
      apply prod_congr rfl
      intro j hj
      have ne : j ≠ i := by rintro rfl; contradiction
      simp [ne]
    unfold prob at e ⊢
    rw [prod_insert h,e,if_pos (mem_insert_self _ _),mul_assoc]

lemma total (W : Finset X) (w : X → ℝ) (a : ℝ) : mix W w (fun _ => a) = a := by
  induction W using Finset.induction_on with
  | empty => exact start _ _
  | @insert i W hi ih => rw [grow hi,ih]; ring

lemma pos_prob (W : Finset X) (w : X → ℝ) (ok : unitW W w) (D : Finset X) :
    0 ≤ prob W w D := by
  apply prod_nonneg
  intro i hi
  split
  · exact (ok i hi).1
  exact sub_nonneg.mpr (ok i hi).2

lemma weak {W : Finset X} {w : X → ℝ} (ok : unitW W w) {f g : Finset X → ℝ}
    (h : ∀ D ⊆ W, f D ≤ g D) : mix W w f ≤ mix W w g :=
  sum_le_sum fun D hd => mul_le_mul_of_nonneg_left (h D (mem_powerset.mp hd)) (pos_prob _ _ ok D)

lemma diff (W : Finset X) (w : X → ℝ) (f g : Finset X → ℝ) :
    mix W w (fun D => f D - g D) = mix W w f - mix W w g := by
  simp only [mix,mul_sub,sum_sub_distrib]

lemma factor (W : Finset X) (w : X → ℝ) (c : ℝ) (f : Finset X → ℝ) :
    mix W w (fun D => c*f D) = c*mix W w f := by
  unfold mix
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

lemma weighted (p r a b c d : ℝ) (lo : 0 ≤ p) (hi : r ≤ 1) (pr : p ≤ r)
    (ac : a ≤ c) (bc : b ≤ c) (bd : b ≤ d) :
    (1-r)*a+r*b ≤ (1-p)*c+p*d := by
  linarith only [mul_le_mul_of_nonneg_left ac (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_left bc (sub_nonneg.mpr pr), mul_le_mul_of_nonneg_left bd lo]

lemma compare (W : Finset X) (l u : X → ℝ) (f g : Finset X → ℝ)
    (low : unitW W l) (high : unitW W u) (lu : ∀ i ∈ W, l i ≤ u i)
    (h : ∀ D E : Finset X, D ⊆ E → E ⊆ W → f E ≤ g D) :
    mix W u f ≤ mix W l g := by
  induction W using Finset.induction_on generalizing f g with
  | empty =>
    rw [start,start]; exact h _ _ subset_rfl subset_rfl
  | @insert i W hi ih =>
    have sub : W ⊆ insert i W := subset_insert _ _
    have m := mem_insert_self i W
    have l' : unitW W l := fun j hj => low _ (sub hj)
    have u' : unitW W u := fun j hj => high _ (sub hj)
    have e : ∀ j ∈ W, l j ≤ u j := fun j hj => lu j (sub hj)
    rw [grow hi,grow hi]
    apply weighted _ _ _ _ _ _ (low i m).1 (high i m).2 (lu i m)
    · exact ih _ _ l' u' e fun D E de es => h D E de (es.trans sub)
    · exact ih _ _ l' u' e fun D E de es => h D (insert i E)
        (de.trans (subset_insert _ _)) (insert_subset_insert i es)
    exact ih _ _ l' u' e fun D E de es => h (insert i D) (insert i E)
      (insert_subset_insert i de) (insert_subset_insert i es)

lemma combine (w p z a b c d e f g h : ℝ) (w0 : 0 ≤ w) (w1 : w ≤ 1)
    (off : p*a+z*c ≤ p*e+z*g) (on_ : p*b+z*d ≤ p*f+z*h) :
    p*((1-w)*a+w*b)+z*((1-w)*c+w*d) ≤ p*((1-w)*e+w*f)+z*((1-w)*g+w*h) := by
  linarith only [mul_le_mul_of_nonneg_left off (sub_nonneg.mpr w1),mul_le_mul_of_nonneg_left on_ w0]

lemma absorb (l w u p z M a b c d : ℝ) (p0 : 0 ≤ p) (z0 : 0 ≤ z)
    (wu : w ≤ u) (bal : z*M*(u-w) ≤ p*(w-l))
    (ab : a ≤ b) (cd : d-c ≤ M*(b-a)) :
    p*((1-l)*a+l*b)+z*((1-u)*c+u*d) ≤ p*((1-w)*a+w*b)+z*((1-w)*c+w*d) := by
  linarith only [mul_le_mul_of_nonneg_left cd (mul_nonneg z0 (sub_nonneg.mpr wu)),
    mul_le_mul_of_nonneg_right bal (sub_nonneg.mpr ab)]

lemma transfer (W : Finset X) (l w u : X → ℝ) (f g : Finset X → ℝ)
    (p z M : ℝ) (p0 : 0 ≤ p) (z0 : 0 ≤ z)
    (low : unitW W l) (ok : unitW W w) (high : unitW W u)
    (bal : ∀ i ∈ W, l i ≤ w i ∧ w i ≤ u i ∧ z*M*(u i-w i) ≤ p*(w i-l i))
    (step : ∀ (i : X), i ∈ W → ∀ D E : Finset X, D ⊆ E → E ⊆ W → i ∉ E →
      0 ≤ f (insert i D)-f D ∧
      g (insert i E)-g E ≤ M*(f (insert i D)-f D)) :
    p*mix W l f + z*mix W u g ≤ p*mix W w f + z*mix W w g := by
  induction W using Finset.induction_on generalizing f g with
  | empty => simp only [start,le_refl]
  | @insert i W hi ih =>
    have sub : W ⊆ insert i W := subset_insert _ _
    have m := mem_insert_self i W
    have a : unitW W l := fun j hj => low _ (sub hj)
    have b : unitW W w := fun j hj => ok _ (sub hj)
    have c : unitW W u := fun j hj => high _ (sub hj)
    have d := fun j (hj : j ∈ W) => bal j (sub hj)
    have lc : ∀ j ∈ W, l j ≤ u j := fun j hj => (d j hj).1.trans (d j hj).2.1
    have t := fun D E (de : D ⊆ E) (es : E ⊆ W) =>
      step i m D E de (es.trans sub) (notMem_mono es hi)
    have up : mix W l f ≤ mix W l (fun D => f (insert i D)) :=
      weak a (fun D hd => sub_nonneg.mp (t D D subset_rfl hd).1)
    have drop := compare W l u (fun E => g (insert i E)-g E)
      (fun D => M*(f (insert i D)-f D)) a c lc (fun D E de es => (t D E de es).2)
    rw [diff,factor,diff] at drop
    rw [grow hi,grow hi,grow hi,grow hi]
    apply le_trans (absorb (l i) (w i) (u i) p z M _ _ _ _ p0 z0
      (bal i m).2.1 (bal i m).2.2 up drop)
    apply combine _ _ _ _ _ _ _ _ _ _ _ (ok i m).1 (ok i m).2
    · exact ih _ _ a b c d fun j hj D E de es ne => step j (sub hj) D E de (es.trans sub) ne
    apply ih _ _ a b c d
    intro j hj D E de es ne
    have ji : j ≠ i := by rintro rfl; contradiction
    simpa only [insert_comm i j] using step j (sub hj) (insert i D) (insert i E)
      (insert_subset_insert i de) (insert_subset_insert i es) (by simp [ji,ne])

lemma inclusion (W : Finset X) (w : X → ℝ) (j : X) (hj : j ∈ W) :
    mix W w (fun D => if j ∈ D then 1 else 0) = w j := by
  rw [← insert_erase hj,grow (notMem_erase _ _)]
  have off : mix (W.erase j) w (fun D => if j ∈ D then 1 else 0) = 0 := by
    unfold mix
    exact sum_eq_zero fun D hd => by simp only [if_neg (notMem_mono (mem_powerset.mp hd) (notMem_erase _ _)),mul_zero]
  rw [off]
  simp [total]

lemma count (W C : Finset X) (w : X → ℝ) (sub : C ⊆ W) :
    mix W w (fun D => ((C ∩ D).card:ℝ)) = ∑ j ∈ C, w j := by
  have e (D : Finset X) : ((C ∩ D).card:ℝ) = ∑ j ∈ C, if j ∈ D then (1:ℝ) else 0 := by
    rw [← sum_filter,show C.filter (· ∈ D) = C ∩ D by ext; simp,sum_const,nsmul_eq_mul,mul_one]
  simp_rw [e]
  unfold mix
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j hj => inclusion W w j (sub hj)

noncomputable def tableCost (S : Finset X) (C : X → Finset X) (D : Finset X) :=
  price S (fun i => (C i ∩ D).card)
noncomputable def val (W S : Finset X) (C : X → Finset X) (w : X → ℝ) :=
  mix W w (tableCost S C)

lemma price_nonneg (W S : Finset X) (C : X → Finset X) (w : X → ℝ) (ok : unitW W w) :
    0 ≤ val W S C w := by
  unfold val mix
  apply sum_nonneg
  intro D _
  apply mul_nonneg (pos_prob W w ok D)
  unfold tableCost price fee
  positivity

lemma insert_count (S : Finset X) (C : X → Finset X) (D : Finset X) (z : X)
    (hz : z ∉ D) (i : X) (hi : i ∈ S) :
    (C i ∩ insert z D).card =
      inc (S.filter (fun j => z ∈ C j)) (fun j => (C j ∩ D).card) i := by
  by_cases e : z ∈ C i
  · have q : C i ∩ insert z D = insert z (C i ∩ D) := by ext; simp; grind
    rw [q,card_insert_of_notMem (by simp [hz])]
    simp [inc,e,hi]
  have q : C i ∩ insert z D = C i ∩ D := by ext; simp; grind
  rw [q]
  simp [inc,e]

lemma inserted (S A : Finset X) (C : X → Finset X) (D : Finset X) (z : X)
    (hz : z ∉ D) (sub : A ⊆ S) :
    tableCost A C (insert z D) =
      price A (inc (S.filter (fun j => z ∈ C j)) (fun j => (C j ∩ D).card)) := by
  unfold tableCost price
  exact congrArg fee (sum_congr rfl fun i hi => by simp only [insert_count S C D z hz i (sub hi)])

lemma gain (S H : Finset X) (C : X → Finset X) (hs : H ⊆ S)
    (lim : S.card ≤ 4) (deg : ∀ i ∈ S, (C i).card ≤ 4) (z : X) (D E : Finset X)
    (de : D ⊆ E) (ne : z ∉ E) :
    0 ≤ tableCost S C (insert z D)-tableCost S C D ∧
    tableCost (S \ H) C (insert z E)-tableCost (S \ H) C E ≤
      ratio H.card * (tableCost S C (insert z D)-tableCost S C D) := by
  let T := S.filter (fun j => z ∈ C j)
  let f := fun i => (C i ∩ D).card
  let g := fun i => (C i ∩ E).card
  have less (i) (_ : i ∈ S) : f i ≤ g i :=
    card_le_card fun j hj => mem_inter.mpr ⟨(mem_inter.mp hj).1,de (mem_inter.mp hj).2⟩
  have cap (i) (hi : i ∈ S) : inc T g i ≤ 4 := by
    rw [show inc T g i = _ from (insert_count S C E z ne i hi).symm]
    exact (card_le_card inter_subset_left).trans (deg _ hi)
  have small (i) (hi : i ∈ S) : f i ≤ 4 := (card_le_card inter_subset_left).trans (deg _ hi)
  have r := (condorcet_four_fractional_prices S f lim small).2.1 H T hs
    (filter_subset _ _) g less cap
  rw [inserted S S _ _ _ (notMem_mono de ne) subset_rfl,
    inserted S (S \ H) _ _ _ ne sdiff_subset]
  exact ⟨(by positivity : (0:ℝ) ≤ 0.00545*T.card).trans r.1,r.2⟩

lemma ceiling (S : Finset X) (C : X → Finset X) (D : Finset X)
    (lim : S.card ≤ 4) (deg : ∀ i ∈ S, (C i).card ≤ 4) :
    tableCost S C D ≤ 1 := by
  have small (i) (hi : i ∈ S) : (C i ∩ D).card ≤ 4 :=
    (card_le_card inter_subset_left).trans (deg _ hi)
  have sm : (∑ i ∈ S, ((C i ∩ D).card:ℝ)) ≤ 16 := by
    calc
      _ ≤ ∑ _i ∈ S, (4:ℝ) := sum_le_sum fun i hi => by exact_mod_cast small i hi
      _ ≤ 16 := by
        rw [sum_const,nsmul_eq_mul]
        exact_mod_cast (show S.card*4 ≤ 16 by omega)
  apply (condorcet_four_fractional_prices S _ lim small).1.2.trans
  linarith only [sm]

lemma initial (W S : Finset X) (C : X → Finset X)
    (lim : S.card ≤ 4) (deg : ∀ i ∈ S, (C i).card ≤ 4) (sub : ∀ i ∈ S, C i ⊆ W) :
    val W S C (fun _ => 0.97275) ≤ 0.514764 := by
  let w := fun _ : X => (0.97275:ℝ)
  let sz (D : Finset X) := ∑ i ∈ S, ((C i ∩ D).card:ℝ)
  have upper (D : Finset X) (_ : D ⊆ W) :
      tableCost S C D ≤ 0.51714 - 0.00545*(16 - sz D) :=
    (condorcet_four_fractional_prices S _ lim
      (fun i hi => (card_le_card inter_subset_left).trans (deg i hi))).1.2
  have ok : unitW W w := fun _ _ => by norm_num [w]
  apply (weak ok upper).trans
  rw [diff,total,factor,diff,total]
  have sm : mix W w sz ≤ 16*0.97275 := by
    have eq : mix W w sz = ∑ i ∈ S, ∑ j ∈ C i, w j := by
      unfold mix sz
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i hi => count _ _ _ (sub i hi)
    rw [eq]
    have lim' : (S.card:ℝ) ≤ 4 := by exact_mod_cast lim
    calc
      _ ≤ ∑ _i ∈ S, (4:ℝ)*0.97275 := by
        apply sum_le_sum
        intro i hi
        unfold w
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast deg i hi) (by norm_num)
      _ ≤ 16*0.97275 := by rw [sum_const,nsmul_eq_mul]; linarith
  linarith only [sm]

lemma direct (S H : Finset X) (C : X → Finset X) (z : X)
    (hit : H = S.filter (fun j => z ∈ C j))
    (lim : S.card ≤ 4) (deg : ∀ i ∈ S, (C i).card ≤ 4)
    (y w e : ℝ) (hy : 0 ≤ y) (hi : y ≤ 1) (hw : 0 ≤ w) (he : 0 ≤ e)
    (enough : q (1-y) ≤ w+e ∨ 2*y ≤ e ∨ H = ∅)
    (D : Finset X) (ne : z ∉ D) :
    y*tableCost S C D + (1-y)*((1-y^H.card)*y+y^H.card*tableCost (S \ H) C D) ≤
      (1-w)*tableCost S C D+w*tableCost S C (insert z D)+e := by
  have sub : H ⊆ S := hit.symm ▸ filter_subset _ _
  have less := (gain S ∅ C (empty_subset _) lim deg z D D subset_rfl ne).1
  let f (i) := (C i ∩ insert z D).card
  have small (i) (hi : i ∈ S) : f i ≤ 4 :=
    (card_le_card inter_subset_left).trans (deg i hi)
  have pos (i) (h : i ∈ H) : 0 < f i :=
    card_pos.mpr ⟨z,mem_inter.mpr ⟨(mem_filter.mp (show i ∈ S.filter (fun j => z ∈ C j) from hit ▸ h)).2,mem_insert_self _ _⟩⟩
  have eq (i) (hi : i ∈ S) : f i = if i ∈ H then (C i ∩ D).card+1 else (C i ∩ D).card := by
    unfold f
    rw [insert_count S C D z ne i hi,← hit]; rfl
  have out : price (S \ H) f = tableCost (S \ H) C D := by
    apply congrArg fee
    exact sum_congr rfl fun i hi => by rw [eq i (mem_sdiff.mp hi).1,if_neg (mem_sdiff.mp hi).2]
  have lo : price S (fun i => if i ∈ H then f i-1 else f i) = tableCost S C D := by
    apply congrArg fee
    exact sum_congr rfl fun i hi => by by_cases h : i ∈ H <;> simp [eq i hi,h]
  have r := (condorcet_four_fractional_prices S f lim small).2.2 H sub pos y hy hi
  dsimp only at r
  rw [out,lo,show price S f = tableCost S C (insert z D) from rfl] at r
  rcases enough with h|h|h
  · have up := ceiling S C (insert z D) lim deg
    have nn : 0 ≤ tableCost S C D := by unfold tableCost price fee; positivity
    linarith only [r,mul_le_mul_of_nonneg_right h less,
      mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (by linarith : tableCost S C (insert z D) ≤ 1+tableCost S C D)) he]
  · by_cases em : H = ∅
    · rw [em]
      simp only [card_empty,pow_zero,sub_self,zero_mul,sdiff_empty,one_mul,zero_add]
      linarith only [mul_nonneg hw less,he]
    have bound := ceiling (S \ H) C D ((card_le_card sdiff_subset).trans lim)
      (fun i hi => deg i (mem_sdiff.mp hi).1)
    have nn : 0 ≤ tableCost S C D := by unfold tableCost price fee; positivity
    have t := pow_nonneg hy H.card
    have le : y^H.card ≤ y := by
      have k := card_pos.mpr (nonempty_iff_ne_empty.mpr em)
      simpa using (pow_le_pow_of_le_one hy hi (show 1 ≤ H.card by omega))
    have aux : (1-y^H.card)*y+y^H.card*tableCost (S \ H) C D ≤ e := by
      linarith only [h,le,mul_nonneg t hy,mul_le_mul_of_nonneg_left bound t]
    linarith only [mul_nonneg hw less,mul_le_mul_of_nonneg_left aux (sub_nonneg.mpr hi),
      mul_nonneg hy he,mul_nonneg (sub_nonneg.mpr hi) nn]
  · rw [h]
    simp only [card_empty,pow_zero,sub_self,zero_mul,sdiff_empty,one_mul,zero_add]
    linarith only [mul_nonneg hw less,he]

lemma trade (W S H : Finset X) (C : X → Finset X) (z : X) (hz : z ∉ W)
    (hit : H = S.filter (fun j => z ∈ C j))
    (lim : S.card ≤ 4) (deg : ∀ i ∈ S, (C i).card ≤ 4)
    (l w u : X → ℝ) (y e : ℝ) (hy : 0 ≤ y) (hi : y ≤ 1) (he : 0 ≤ e)
    (low : unitW W l) (ok : unitW (insert z W) w) (high : unitW W u)
    (enough : q (1-y) ≤ w z+e ∨ 2*y ≤ e ∨ H = ∅)
    (bal : ∀ i ∈ W, l i ≤ w i ∧ w i ≤ u i ∧
      (1-y)*y^H.card*ratio H.card*(u i-w i) ≤ y*(w i-l i)) :
    let K := fun i => (C i).erase z
    y*val W S K l + (1-y)*((1-y^H.card)*y+y^H.card*val W (S \ H) C u) ≤
      val (insert z W) S C w + e := by
  intro K
  have sub : H ⊆ S := by rw [hit]; exact filter_subset _ _
  have eq : val W S K l = mix W l (tableCost S C) := by
    unfold val mix
    apply sum_congr rfl
    intro D hd
    have h := notMem_mono (mem_powerset.mp hd) hz
    have heq (i) : K i ∩ D = C i ∩ D := by
      unfold K; ext; simp; grind
    simp only [tableCost,heq]
  have a : unitW W w := fun j hj => ok _ (mem_insert_of_mem hj)
  have h := transfer W l w u (tableCost S C) (tableCost (S \ H) C) y ((1-y)*y^H.card)
    (ratio H.card) hy (mul_nonneg (sub_nonneg.mpr hi) (pow_nonneg hy _))
    low a high bal (fun i _ D E de _ ne => gain S H C sub lim deg i D E de ne)
  have b := weak a (f:=fun D => y*tableCost S C D + (1-y)*((1-y^H.card)*y+y^H.card*tableCost (S \ H) C D))
    (g:=fun D => (1-w z)*tableCost S C D+w z*tableCost S C (insert z D)+e)
    (fun D hd => direct S H C z hit lim deg y (w z) e hy hi (ok _ (mem_insert_self _ _)).1 he
      enough D (notMem_mono hd hz))
  have plus (f g : Finset X → ℝ) :
      mix W w (fun D => f D + g D) = mix W w f + mix W w g := by
    simp only [mix,mul_add,sum_add_distrib]
  rw [plus,factor,factor,plus,total,factor,plus,plus,factor,factor,total] at b
  rw [eq]
  unfold val
  rw [grow hz]
  linarith only [b,h]

end Fractional

open Fractional

theorem condorcet_four_fractional_step {X : Type} [DecidableEq X]
    (W S H : Finset X) (C : X → Finset X) (z : X) (hz : z ∉ W)
    (hit : H = S.filter (fun j => z ∈ C j))
    (lim : S.card ≤ 4) (deg : ∀ i ∈ S, (C i).card ≤ 4)
    (l w u : X → ℝ) (y e : ℝ) (hy : 0 ≤ y) (hi : y ≤ 1) (he : 0 ≤ e)
    (low : unitW W l) (ok : unitW (insert z W) w) (high : unitW W u)
    (enough : q (1-y) ≤ w z+e ∨ 2*y ≤ e ∨ H = ∅)
    (bal : ∀ i ∈ W, l i ≤ w i ∧ w i ≤ u i ∧
      (1-y)*y^H.card*ratio H.card*(u i-w i) ≤ y*(w i-l i)) :
    y*Fractional.val W S (fun i => (C i).erase z) l +
      (1-y)*((1-y^H.card)*y+y^H.card*Fractional.val W (S \ H) C u) ≤
      Fractional.val (insert z W) S C w + e := by
  exact trade W S H C z hz hit lim deg l w u y e hy hi he low ok high enough bal
