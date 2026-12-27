import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceTrackReserve
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceTreeReserve
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceLaminarReserve
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceForestDecomposition
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceTrackLabels
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOneException

/-!
# half_bundle_price_track_cover

Topic: fair_division   Node: 6c8bd875d8b2

Provenance: helper lemma. Helper in the OP-4146 campaign on sharp conditional half-bundle lotteries, IN-2954.

For a partition into tracks with nonnegative sums of row and item potentials, equality with edge prices along each track, and total toll at most the sum of item potentials, there are laminar zones of size two to four and nonnegative item and zone prices meeting both the matching reserve condition and its budget inequality for column load two thirds and combined menu load one third.
-/

noncomputable section
namespace HalfTree
open Finset HalfMenus HalfReserve HalfZone HalfTrace HalfForest
set_option maxHeartbeats 1800000
variable {n m : ℕ} {f : Fin n → Fin m → ℝ} {a : Fin n → ℝ} {b : Fin m → ℝ}
  {R S : Finset (Fin n)} {A B : Bundle m} {r s : ℝ}

def saved (f : Fin n → Fin m → ℝ) (R : Finset (Fin n)) (A : Bundle m) (l : ℝ) :=
  ∃ F c w, Forest f w c R A F ∧ lam F ∧
    (∀ Z ∈ F, (2 ≤ Z.card ∧ Z.card ≤ 4) ∧ 0 ≤ c Z) ∧
    (∀ e ∈ A, 0 ≤ w e) ∧ 6 * total F c + 5 * (∑ e ∈ A, w e) = l

lemma combine (h : rates f R A r) (h' : saved f S B s)
    (hr : Disjoint R S) (hd : Disjoint A B) : saved f (R ∪ S) (A ∪ B) (r+s) := by
  obtain ⟨F,c,w,tr,hl,hF,hw,hz,eq⟩ := h
  obtain ⟨G,d,v,fr,hl',hG,hv,eq'⟩ := h'
  have ins := tree_inside tr
  have ins' := (forest_pays fr ∅).1
  have hfg := apart ins ins' hd
  let k Z := if Z ∈ F then c Z else d Z
  let u e := if e ∈ A then w e else v e
  have kc (Z) (hZ : Z ∈ F) : k Z = c Z := if_pos hZ
  have kd (Z) (hZ : Z ∈ G) : k Z = d Z := if_neg (disjoint_right.mp hfg hZ)
  have uw (e) (he : e ∈ A) : u e = w e := if_pos he
  have uv (e) (he : e ∈ B) : u e = v e := if_neg (disjoint_right.mp hd he)
  obtain ⟨z,hz,hz'⟩ := hz
  refine ⟨F ∪ G,k,u,Forest.add hr hd (tree_change tr uw kc) ⟨z,hz,(uw z hz).trans hz'⟩
    (forest_change fr uv kd),union_lam ins ins' hd hl hl',?_,?_,?_⟩
  · intro Z hZ
    rcases mem_union.mp hZ with h|h
    · rw [kc _ h]; exact hF _ h
    rw [kd _ h]; exact hG _ h
  · intro e he
    rcases mem_union.mp he with h|h
    · rw [uw _ h]; exact hw _ h
    rw [uv _ h]; exact hv _ h
  rw [concat_total hfg kc kd,sum_union hd,sum_congr (s₁:=A) (s₂:=A) rfl uw,
    sum_congr (s₁:=B) (s₂:=B) rfl uv]
  linarith only [eq,eq']

lemma gather (L : List (Track (Fin n) (Fin m))) (hn : (L.map items).sum.1.Nodup)
    (hm : (L.map items).sum.2.Nodup) (hab : ∀ i e, 0 ≤ a i + b e)
    (hl : ∀ p ∈ L, legal (fun i e => a i + b e = f i e) p) :
    saved f (L.map items).sum.1.toFinset (L.map items).sum.2.toFinset
      (6*(∑ i ∈ (L.map items).sum.1.toFinset, a i) +
        5*(∑ e ∈ (L.map items).sum.2.toFinset, b e) - bill b L) := by
  induction L with
  | nil =>
    simp only [List.map_nil,List.sum_nil,Prod.fst_zero,Prod.snd_zero,Multiset.toFinset_zero]
    exact ⟨∅,fun _ => 0,fun _ => 0,Forest.nil,by simp [lam],by simp,by simp,
      by simp [total,bill_nil]⟩
  | cons p L ih =>
    simp only [List.map_cons,List.sum_cons,Prod.fst_add,Prod.snd_add,
      Multiset.nodup_add,Multiset.toFinset_add] at hn hm ⊢
    have hr := Multiset.disjoint_toFinset.mpr hn.2.2
    have hd := Multiset.disjoint_toFinset.mpr hm.2.2
    have h := half_bundle_price_track_reserve f a b p hn.1 hm.1 hab (hl p (by simp))
    have h' := ih hn.2.1 hm.2.1 (fun q hq => hl q (List.mem_cons_of_mem p hq))
    rw [sum_union hr,sum_union hd,bill_cons]
    convert combine h h' hr hd using 1
    ring
end HalfTree
end

open Finset HalfTree HalfForest HalfMenus HalfReserve HalfTrace HalfZone
set_option maxHeartbeats 1800000

theorem half_bundle_price_track_cover
    {n m : ℕ} (f : Fin n → Fin m → ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ)
    (L : List (Track (Fin n) (Fin m)))
    (hc : (L.map items).sum = ((univ : Finset (Fin n)).val,(univ : Finset (Fin m)).val))
    (hab : ∀ i e, 0 ≤ a i + b e)
    (hl : ∀ p ∈ L, legal (fun i e => a i + b e = f i e) p) (ht : bill b L ≤ ∑ e, b e) :
    ∃ (F : Finset (Bundle m)) (c : Price m) (w : Fin m → ℝ) (M : ℝ),
      lam F ∧ (∀ Z ∈ F, 2 ≤ Z.card ∧ Z.card ≤ 4) ∧ (∀ Z ∈ F, 0 ≤ c Z) ∧
      (∀ e, 0 ≤ w e) ∧
      (∑ i, a i) + 2/3*(∑ e, b e) + 1/3*(∑ e, w e) +
        (∑ Z ∈ F, c Z * (((Z.card:ℝ)-1)/6)) ≤ 7/6*M ∧
      ∀ D, ∃ u, valid u ∧ avoids u D ∧ M - loss F c w D ≤ score f u := by
  have hs := HalfTree.gather L (by rw [hc]; exact Finset.nodup _) (by rw [hc]; exact Finset.nodup _) hab hl
  rw [hc] at hs
  have h' : saved f univ univ (6*(∑ i, a i) + 5*(∑ e, b e) - bill b L) := by
    simpa using hs
  obtain ⟨F,c,w,hf,hL,hc',hw,he⟩ := h'
  refine ⟨F,c,w,(∑ e, w e)+HalfTree.total F c,hL,fun Z h => (hc' Z h).1,
    fun Z h => (hc' Z h).2,fun e => hw e (mem_univ _),?_,
    half_bundle_price_tree_reserve f w c univ F hf⟩
  have hh : (∑ Z ∈ F, c Z * (((Z.card:ℝ)-1)/6)) = HalfTree.total F c / 6 := by
    unfold HalfTree.total
    simp_rw [← mul_div_assoc,← sum_div]
  rw [hh]
  linarith only [ht,he]
