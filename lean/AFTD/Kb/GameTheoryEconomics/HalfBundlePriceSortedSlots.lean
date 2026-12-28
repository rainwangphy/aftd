import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePricePairInterpolation
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOneException
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceBalancedPair

/-!
# half_bundle_price_sorted_slots

Topic: fair_division   Node: 770f31fc3fb0

Provenance: helper lemma. OP-4146, the two sorted slots of wider.md for half_bundle_price_two_exception_reserve. Uses HalfReserve.round_pay, as in half_bundle_price_pair_interpolation.

For a nonnegative fractional matching x with row loads at most one and column loads at most w, where 0 < w ≤ l and w+l=1, and nonnegative prices f, there exist two partial matchings with disjoint sets of goods such that w times the sum of the higher price in each row plus l times the sum of the lower price in each row covers the fractional revenue. Missing choices have price zero.
-/

open Finset HalfReserve HalfPair
set_option maxHeartbeats 1800000

namespace HalfSorted

lemma first {m : ℕ} (f x : Fin m → ℝ) (hf : ∀ e, 0 ≤ f e) (hx : ∀ e, 0 ≤ x e)
    (S : Finset (Fin m)) (w U : ℝ) (hw : 0 ≤ w) (hU : 0 ≤ U) (hu : ∀ e ∈ S, f e ≤ U) :
    ∃ (y : Fin m → ℝ) (r : ℝ), 0 ≤ r ∧ r ≤ U ∧
      (∀ e ∈ S, 0 ≤ y e ∧ y e ≤ x e ∧ (0 < y e → r ≤ f e) ∧ (y e < x e → f e ≤ r)) ∧
      (∑ e ∈ S, y e) ≤ w ∧ (r = 0 ∨ (∑ e ∈ S, y e) = w) ∧
      ((∑ e ∈ S, y e) = w ∨ (∑ e ∈ S, y e) = ∑ e ∈ S, x e) := by
  induction S using Finset.strongInductionOn generalizing w U with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · exact ⟨x,0,le_rfl,hU,by simp,by simpa,Or.inl rfl,Or.inr rfl⟩
    obtain ⟨a,ha,hm⟩ := exists_max_image S f hs
    rcases le_or_gt w (x a) with h|h
    · let y : Fin m → ℝ := fun e => if e = a then w else 0
      have he : ∑ e ∈ S, y e = w := by simp [y,ha]
      refine ⟨y,f a,hf a,hu _ ha,?_,he.le,Or.inr he,Or.inl he⟩
      intro e he'
      by_cases h' : e = a
      · subst e
        simp [y,hw,h]
      simp [y,h',hx,hm e he']
    obtain ⟨z,r,h0,h1,h2,h3,h4,h5⟩ := ih (S.erase a) (erase_ssubset ha)
      (w-x a) (f a) (by linarith) (hf a) (fun e he => hm e (mem_of_mem_erase he))
    let y : Fin m → ℝ := fun e => if e = a then x e else z e
    have he : ∑ e ∈ S, y e = x a + ∑ e ∈ S.erase a, z e := by
      rw [← add_sum_erase S y ha,show y a = x a by simp [y]]
      exact congrArg (x a + ·) (sum_congr rfl (fun e hh => if_neg (mem_erase.mp hh).1))
    refine ⟨y,r,h0,h1.trans (hu _ ha),?_,by linarith,?_,?_⟩
    · intro e he'
      by_cases h' : e = a
      · subst e
        simp [y,hx,h1]
      simpa only [y,if_neg h'] using h2 e (mem_erase.mpr ⟨h',he'⟩)
    · exact h4.imp_right fun t => by linarith
    · rcases h5 with t|t
      · exact Or.inl (by linarith)
      · exact Or.inr (by rw [he,t,add_sum_erase _ _ ha])

lemma row {m : ℕ} (f x : Fin m → ℝ) (hf : ∀ e, 0 ≤ f e) (hx : ∀ e, 0 ≤ x e)
    (hr : ∑ e, x e ≤ 1) (w l : ℝ) (hw : 0 < w) (hwl : w ≤ l) (hs : w+l = 1) :
    ∃ (y z : Fin m → ℝ) (r : ℝ), 0 ≤ r ∧
      (∀ e, 0 ≤ y e ∧ 0 ≤ z e ∧ w*(y e+z e) ≤ x e) ∧
      (∑ e, y e) ≤ 1 ∧ (∑ e, z e) ≤ 1 ∧
      (∑ e, x e*f e) + (l-w)*r =
        (∑ e, y e*(w*f e+(l-w)*min (f e) r)) +
        ∑ e, z e*(w*f e+(l-w)*min (f e) r) := by
  have hl := hw.trans_le hwl
  obtain ⟨t,r,h0,_,h,h1,h2,h3⟩ := first f x hf hx univ w (∑ e, f e) hw.le
    (sum_nonneg fun e _ => hf e) (fun e he => single_le_sum (fun j _ => hf j) he)
  let y := fun e => t e / w
  let z := fun e => (x e-t e) / l
  have hy (e) : w * y e = t e := mul_div_cancel₀ _ hw.ne'
  have hz (e) : l * z e = x e - t e := mul_div_cancel₀ _ hl.ne'
  have hyz (e) : 0 ≤ y e ∧ 0 ≤ z e ∧ w * (y e + z e) ≤ x e := by
    obtain ⟨ha,hb,_⟩ := h e (mem_univ _)
    have hn : 0 ≤ z e := div_nonneg (by linarith) hl.le
    exact ⟨div_nonneg ha hw.le,hn,by linarith only [hy e,hz e,mul_le_mul_of_nonneg_right hwl hn]⟩
  refine ⟨y,z,r,h0,hyz,?_,?_,?_⟩
  · simp only [y,← sum_div,div_le_iff₀ hw,one_mul,h1]
  · simp only [z,← sum_div,sum_sub_distrib,div_le_iff₀ hl]
    rcases h3 with h3|h3 <;> linarith
  have he : (l-w)*r = ∑ e, y e * ((l-w)*r) := by
    rw [← sum_mul]
    rcases h2 with h2|h2
    · simp [h2]
    have hh : ∑ e, y e = 1 := by simp only [y,← sum_div,h2,div_self hw.ne']
    rw [hh,one_mul]
  rw [he,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun e he' => ?_
  obtain ⟨ha,hb,hc,hd⟩ := h e he'
  have ep : y e*min (f e) r = y e*r := by
    rcases ha.eq_or_lt with h|h
    · simp [y,← h]
    rw [min_eq_right (hc h)]
  have eq : z e*min (f e) r = z e*f e := by
    rcases hb.eq_or_lt with h|h
    · simp [z,h]
    rw [min_eq_left (hd h)]
  linarith only [congrArg (· * f e) (hy e),congrArg (· * f e) (hz e),
    congrArg ((l-w) * ·) ep,congrArg ((l-w) * ·) eq]

end HalfSorted

theorem half_bundle_price_sorted_slots
    {I : Type} [Fintype I] {m : ℕ} (f x : I → Fin m → ℝ)
    (hf : ∀ i e, 0 ≤ f i e) (hx : ∀ i e, 0 ≤ x i e) (hr : ∀ i, ∑ e, x i e ≤ 1)
    (w l : ℝ) (hw : 0 < w) (hwl : w ≤ l) (hs : w+l = 1)
    (hc : ∀ e, ∑ i, x i e ≤ w) :
    ∃ a c, valid a ∧ valid c ∧ apart a c ∧
      revenue f x ≤ w * (∑ i, HalfPair.price f a c i) + l * (∑ i, low f a c i) := by
  classical
  choose y z r hr0 h hy hz he using fun i => HalfSorted.row (f i) (x i) (hf i)
    (hx i) (hr i) w l hw hwl hs
  let t : Bool × I → Fin m → ℝ := fun j e => if j.1 then y j.2 e else z j.2 e
  let F : Bool × I → Fin m → ℝ := fun j e =>
    w * f j.2 e + (l-w)*min (f j.2 e) (r j.2)
  have ht (j : Bool × I) (e : Fin m) : 0 ≤ t j e := by
    rcases j with ⟨_|_,i⟩
    · exact (h i e).2.1
    exact (h i e).1
  have rows (j : Bool × I) : ∑ e, t j e ≤ 1 := by
    rcases j with ⟨_|_,i⟩
    · exact hz i
    exact hy i
  have cols (e) : ∑ j, t j e ≤ 1 := by
    apply le_of_mul_le_mul_left _ hw
    rw [mul_one,Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib,mul_sum]
    exact (sum_le_sum (fun i _ => (h i e).2.2)).trans (hc e)
  obtain ⟨a,ha,h0⟩ := round_pay F t ht rows cols
  refine ⟨fun i => a (true,i),fun i => a (false,i),?_,?_,?_,?_⟩
  · intro i j e hi hj
    exact (Prod.mk.inj (ha _ _ e hi hj)).2
  · intro i j e hi hj
    exact (Prod.mk.inj (ha _ _ e hi hj)).2
  · intro i j e hi hj
    exact Bool.noConfusion (Prod.mk.inj (ha _ _ e hi hj)).1
  apply le_of_add_le_add_right (a:=∑ i, (l-w)*r i)
  have total : revenue f x + ∑ i, (l-w)*r i = revenue F t := by
    unfold revenue
    rw [Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => he i
  rw [total]
  apply h0.trans
  simp only [score,Fintype.sum_prod_type,Fintype.sum_bool,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have val (b : Bool) (o : Option (Fin m)) :
      worth F (b,i) o = w * worth f i o + (l-w) * min (worth f i o) (r i) := by
    cases o <;> simp [worth,F,hr0 i]
  rw [val,val]
  unfold HalfPair.price low
  have key (u v : ℝ) :
      w*u+(l-w)*min u (r i) + (w*v+(l-w)*min v (r i)) ≤
        w*v+l*u+(l-w)*r i := by
    linarith only [mul_le_mul_of_nonneg_left (min_le_left u (r i)) (sub_nonneg.mpr hwl),
      mul_le_mul_of_nonneg_left (min_le_right v (r i)) (sub_nonneg.mpr hwl)]
  rcases le_total (worth f i (a (true,i))) (worth f i (a (false,i))) with hh|hh
  · rw [max_eq_right hh,min_eq_left hh]
    exact key _ _
  rw [max_eq_left hh,min_eq_right hh,add_comm (w*_+_) (w*_+_)]
  exact key _ _
