import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceReserveOptions
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.GameTheoryEconomics.Lottery

/-!
# half_bundle_price_singleton_row

Topic: fair_division   Node: 93a2f60489bb

Provenance: helper lemma. OP-4146, simultaneous exceptional menus. A step towards half_bundle_price_two_exception_reserve, using the price reduction in universal_half_bundle_rate_iff_allocation_prices and extending the two-agent pivot from half_bundle_lottery_two_exact.

For two menus p,q with item loads at most b,d and b,d nonnegative with sum at most one, request prices u,v are covered on at least one side of every two-set cover by g,h, respectively, with both allocation prices zero at the empty set. A background row has nonnegative singleton prices f and weights x, each weight at most 1−b−d, total at most both 1 and 3(1−b−d). Any two disjoint allocations, optionally with a free singleton awarded to the background row, pay at most W. Then the two expected request prices plus the fractional singleton revenue are at most 7W/6.
-/

noncomputable section
namespace HalfBarrier
open Finset HalfMenus
set_option maxHeartbeats 1500000
variable {m : ℕ} {g h p q u v : Price m} {b d W C : ℝ} {e : Fin m}

def tax (u : Price m) (e : Fin m) (C : ℝ) (S : Bundle m) := u S - if e ∈ S then C else 0

def net (g : Price m) (e : Fin m) (C : ℝ) (S : Bundle m) :=
  max (g (S.erase e)) (tax g e C S)

lemma trim (hp : menu p u g b) (e : Fin m) (hc : 0 ≤ C) :
    menu p (tax u e C) (net g e C) b := by
  refine ⟨hp.nn,hp.prob,hp.load,by simp [net,tax,hp.base],?_⟩
  intro S A B hab
  by_cases he : e ∈ S
  · have h (X) (hx : u S ≤ g X) : tax u e C S ≤ net g e C X := by
      refine le_trans ?_ (le_max_right _ _)
      unfold tax
      rw [if_pos he]
      split <;> linarith
    exact (hp.cover S A B hab).imp (h _) (h _)
  have hsub : S ⊆ A.erase e ∪ B.erase e := by
    intro z hz
    have hne : z ≠ e := by rintro rfl; contradiction
    simpa [hne] using hab hz
  rw [tax,if_neg he,sub_zero]
  exact (hp.cover S _ _ hsub).imp (fun h => h.trans (le_max_left _ _)) (fun h => h.trans (le_max_left _ _))

lemma lost (hp : menu p u g b) (e : Fin m) (hc : 0 ≤ C) :
    (∑ S, u S*p S) ≤ (∑ S, tax u e C S*p S) + C*b := by
  have h := mul_le_mul_of_nonneg_left (hp.load e) hc
  rw [mul_sum] at h
  refine le_trans ?_ (add_le_add (le_refl _) h)
  rw [← sum_add_distrib]
  exact sum_le_sum fun S _ => by by_cases he : e ∈ S <;> simp [tax,he] <;> linarith

lemma pickNet (g : Price m) (e : Fin m) (C : ℝ) (X : Bundle m) :
    ∃ A ⊆ X, net g e C X = tax g e C A := by
  unfold net
  rcases le_total (g (X.erase e)) (tax g e C X) with hl|hl
  · exact ⟨X,Subset.refl _,max_eq_right hl⟩
  exact ⟨X.erase e,erase_subset _ _,by rw [max_eq_left hl]; simp [tax]⟩

lemma deduct (e : Fin m) (_hc : 0 ≤ C) (X Y : Bundle m) (hxy : Disjoint X Y)
    (h1 : ∀ A ⊆ X, ∀ B ⊆ Y, Disjoint A B → g A + h B ≤ W)
    (h2 : ∀ A ⊆ X, ∀ B ⊆ Y, Disjoint A B → e ∉ A ∪ B → g A + h B ≤ W-C) :
    net g e C X + net h e C Y ≤ W-C := by
  obtain ⟨A,ha,hA⟩ := pickNet g e C X
  obtain ⟨B,hb,hB⟩ := pickNet h e C Y
  rw [hA,hB,tax,tax]
  have hd := hxy.mono ha hb
  have hh := h1 A ha B hb hd
  by_cases he : e ∈ A
  · rw [if_pos he,if_neg (disjoint_left.mp hd he)]; linarith
  rw [if_neg he]
  by_cases he' : e ∈ B
  · rw [if_pos he']; linarith
  rw [if_neg he']
  linarith only [h2 A ha B hb hd (by simp [he,he'])]

lemma credited (hp : menu p u g b) (hq : menu q v h d) (hbd : b+d ≤ 1)
    (hw : ∀ A B, Disjoint A B → g A + h B ≤ W) :
    (∑ S, u S * p S) + (∑ S, v S * q S) ≤ W := by
  obtain ⟨A,B,hd,he⟩ := two_price p q u v hp.prob hq.prob hp.cover hq.cover hp.base
    (fun z => (add_le_add (hp.load z) (hq.load z)).trans hbd)
  exact he.trans (hw _ _ hd)

end HalfBarrier
end

noncomputable section
namespace HalfBarrier
open Finset HalfMenus
set_option maxHeartbeats 1600000
variable {m : ℕ} {g h p q u v : Price m} {b d W C : ℝ}

lemma preferred (hp : menu p u g b) (hq : menu q v h d) (hbd : b+d ≤ 1)
    (f x : Fin m → ℝ) (hf : ∀ e, 0 ≤ f e) (hx : ∀ e, 0 ≤ x e)
    (hr : (∑ e, x e) ≤ 1) (hc : ∀ e, x e ≤ 1-(b+d))
    (hw : ∀ A B, Disjoint A B → g A + h B ≤ W)
    (ho : ∀ A B, Disjoint A B → ∀ e, e ∉ A ∪ B → g A + h B + f e ≤ W)
    (e y : Fin m) (hey : e ≠ y) (he : ∀ z, f z ≤ f e) (hy : ∀ z, z ≠ e → f z ≤ f y)
    (hs : ∑ z, x z ≤ 3*(1-(b+d))) :
    (∑ z, x z * f z) + (∑ S, u S*p S) + (∑ S, v S*q S) ≤ 7/6 * W := by
  let L := f e - f y
  have hl : 0 ≤ L := sub_nonneg.mpr (he y)
  have hn : cap (net g e L) (net h e L) {e,y} (W-L) (W-L-f y) := by
    constructor
    · intro X Y hxy
      exact deduct e hl X Y hxy (fun A _ B _ hd => hw A B hd)
        (fun A _ B _ hd hn => by unfold L; linarith only [ho A B hd e hn,hf y])
    intro X Y hxy z hz hn
    rw [show W-L-f y = (W-f y)-L by ring]
    refine deduct e hl X Y hxy ?_ ?_
    · intro A ha B hb hd
      have hn' : z ∉ A ∪ B := fun hz => hn ((union_subset_union ha hb) hz)
      have hzy : f y ≤ f z := by
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl
        · exact he _
        exact le_rfl
      linarith only [hzy,ho A B hd z hn']
    intro A _ B _ hd hn'
    unfold L
    linarith only [ho A B hd e hn']
  have hres := half_bundle_price_reserve_options b d (W-L) (W-L-f y) (∑ z, x z) {e,y}
    p q (net g e L) (net h e L) (tax u e L) (tax v e L)
    hp.nn hq.nn hbd (by simp [hey]) (by linarith [hf y]) hr (Or.inr hs)
    hp.prob hq.prob hp.load hq.load (trim hp e hl).base (trim hq e hl).base
    (trim hp e hl).cover (trim hq e hl).cover hn.full hn.saveAt
  rw [show W-L-(W-L-f y) = f y by ring] at hres
  have hrev : (∑ z, x z * f z) ≤ f y * (∑ z, x z) + L * x e := by
    have heq : L * x e = ∑ z, if z = e then L*x z else 0 := by simp
    rw [heq,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    by_cases hz : z = e
    · subst z; rw [if_pos rfl]; unfold L; exact le_of_eq (by ring)
    rw [if_neg hz,add_zero,mul_comm]
    exact mul_le_mul_of_nonneg_right (hy z hz) (hx z)
  linarith only [hrev,hres,lost hp e hl,lost hq e hl,mul_le_mul_of_nonneg_left (hc e) hl,hl]

lemma background (hp : menu p u g b) (hq : menu q v h d) (hbd : b+d ≤ 1)
    (f x : Fin m → ℝ) (hf : ∀ e, 0 ≤ f e) (hx : ∀ e, 0 ≤ x e)
    (hr : (∑ e, x e) ≤ 1) (hc : ∀ e, x e ≤ 1-(b+d))
    (hw : ∀ A B, Disjoint A B → g A + h B ≤ W)
    (ho : ∀ A B, Disjoint A B → ∀ e, e ∉ A ∪ B → g A + h B + f e ≤ W)
    (hs : ∑ z, x z ≤ 3*(1-(b+d))) :
    (∑ z, x z * f z) + (∑ S, u S*p S) + (∑ S, v S*q S) ≤ 7/6 * W := by
  have hn : 0 ≤ W := by linarith only [hw ∅ ∅ (by simp),hp.base,hq.base]
  by_cases hne : (univ : Bundle m).Nonempty
  · obtain ⟨e,_,he⟩ := exists_max_image univ f hne
    by_cases h' : (univ.erase e).Nonempty
    · obtain ⟨y,hy,hmax⟩ := exists_max_image _ f h'
      exact preferred hp hq hbd f x hf hx hr hc hw ho e y (mem_erase.mp hy).1.symm
        (fun z => he z (mem_univ _)) (fun z hz => hmax z (mem_erase.mpr ⟨hz,mem_univ _⟩)) hs
    have hx' : (∑ z, x z * f z) = x e * f e := by
      apply sum_eq_single_of_mem e (mem_univ _)
      intro z hz hne
      exact (h' ⟨z,mem_erase.mpr ⟨hne,hz⟩⟩).elim
    have hnet := credited (trim hp e (hf e)) (trim hq e (hf e)) hbd (W:=W-f e)
      (fun X Y hd => deduct e (hf e) X Y hd (fun A _ B _ h => hw A B h)
        (fun A _ B _ h hh => by linarith only [ho A B h e hh]))
    linarith only [hx',hn,hnet,lost hp e (hf e),lost hq e (hf e),mul_le_mul_of_nonneg_left (hc e) (hf e)]
  rw [not_nonempty_iff_eq_empty.mp hne,sum_empty]
  linarith only [hn,credited hp hq hbd hw]

end HalfBarrier
end

open Finset

theorem half_bundle_price_singleton_row
    {m : ℕ} (b d W : ℝ) (f x : Fin m → ℝ) (p q g h u v : Finset (Fin m) → ℝ)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : b+d ≤ 1) (hf : ∀ e, 0 ≤ f e) (hx : ∀ e, 0 ≤ x e)
    (hr : (∑ e, x e) ≤ 1) (hc : ∀ e, x e ≤ 1-(b+d)) (hm : (∑ e, x e) ≤ 3*(1-(b+d)))
    (hp : p ∈ Lottery ℝ (Finset (Fin m))) (hq : q ∈ Lottery ℝ (Finset (Fin m)))
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hq' : ∀ e, (∑ S, if e ∈ S then q S else 0) ≤ d)
    (hg0 : g ∅ = 0) (hh0 : h ∅ = 0)
    (hs : ∀ S A B, S ⊆ A ∪ B → u S ≤ g A ∨ u S ≤ g B)
    (ht : ∀ S A B, S ⊆ A ∪ B → v S ≤ h A ∨ v S ≤ h B)
    (hw : ∀ A B, Disjoint A B → g A + h B ≤ W)
    (ho : ∀ A B, Disjoint A B → ∀ e, e ∉ A ∪ B → g A + h B + f e ≤ W) :
    (∑ e, x e * f e) + (∑ S, u S*p S) + (∑ S, v S*q S) ≤ 7/6 * W := by
  exact HalfBarrier.background ⟨hb,hp,hp',hg0,hs⟩ ⟨hd,hq,hq',hh0,ht⟩ hbd f x hf hx hr hc hw ho hm
