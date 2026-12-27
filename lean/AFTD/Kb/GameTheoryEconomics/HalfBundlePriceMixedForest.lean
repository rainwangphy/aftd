import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceMarkedCover
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceComplementaryPaths
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceComponents
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceSparseTransport
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceMixedPay
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceLeafIntegral
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceBandReserve

/-!
# half_bundle_price_mixed_forest

Topic: fair_division   Node: 418583d4667f

Provenance: helper lemma. OP-4146. The bottleneck in the two-menu route from the marked cover price inequality to arbitrary fractional matching capacities.

Let z be between 1/3 and 7/15. A finite nonnegative matrix y has acyclic positive support, column sums two and row sums between three and four. Row prices a and good prices b are nonnegative. Every row has total 2/(1−z) unless both its own price and all incident good prices vanish. There is a collection of alternating paths of one to three rows with goods at both ends, each marked at a row, using only positive incidences, covering all rows and goods exactly once. Its total marked path penalty is at most (1/6−pairFee z) times total row price plus a sixth of total good price.
-/

section
noncomputable section
namespace HalfFlow
open Finset
set_option maxHeartbeats 2000000
variable {I G : Type} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]

lemma reduce_inside (f x : I → G → ℝ) (hx : ∀ i j, 0 ≤ x i j) :
    ∃ y : I → G → ℝ, (∀ i j, 0 ≤ y i j) ∧ (∀ i, ∑ j, y i j = ∑ j, x i j) ∧
      (∀ j, ∑ i, y i j = ∑ i, x i j) ∧ value f x ≤ value f y ∧ support y ⊆ support x ∧ rigid y := by
  classical
  let P (k : ℕ) := ∃ y : I → G → ℝ, (∀ i j, 0 ≤ y i j) ∧
    (∀ i, ∑ j, y i j = ∑ j, x i j) ∧ (∀ j, ∑ i, y i j = ∑ i, x i j) ∧
    value f x ≤ value f y ∧ support y ⊆ support x ∧ (support y).card = k
  have hP : ∃ k, P k := ⟨_,x,hx,fun _ => rfl,fun _ => rfl,le_rfl,Subset.rfl,rfl⟩
  obtain ⟨y,hy,hr,hc,hf,hi,hs⟩ := Nat.find_spec hP
  refine ⟨y,hy,hr,hc,hf,hi,?_⟩
  have rigid' (z : I → G → ℝ) (hz : ∀ i j, z i j ≠ 0 → 0 < y i j)
      (hzr : ∀ i, ∑ j, z i j = 0) (hzc : ∀ j, ∑ i, z i j = 0)
      (hzf : value f z ≤ 0) : ∀ i j, z i j = 0 := by
    by_contra! hn
    obtain ⟨t,ht,hw,i,j,hij,he⟩ := die hy hz hzr hn
    let w k l := y k l - t*z k l
    have hlt : support w ⊂ support y := by
      constructor
      · intro e he'
        have he' := (mem_filter.mp he').2
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        by_cases hh : z e.1 e.2 = 0
        · simpa [w,hh] using he'
        exact hz _ _ hh
      intro h
      have h' : 0 < y i j - t*z i j := (mem_filter.mp
        (h (show (i,j) ∈ support y from mem_filter.mpr ⟨mem_univ _,hij⟩))).2
      exact h'.ne' he
    have hgoal : P (support w).card := by
      refine ⟨w,hw,fun k => ?_,fun l => ?_,?_,hlt.1.trans hi,rfl⟩
      · simp only [w,sum_sub_distrib,← mul_sum,hzr,mul_zero,sub_zero,hr]
      · simp only [w,sum_sub_distrib,← mul_sum,hzc,mul_zero,sub_zero,hc]
      have ht' : value f w = value f y - t * value f z := by
        simp only [value,w,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
      rw [ht']
      linarith only [hf, mul_nonpos_of_nonneg_of_nonpos ht.le hzf]
    exact (card_lt_card hlt).not_ge (hs.symm ▸ Nat.find_min' hP hgoal)
  intro z hz hzr hzc
  rcases le_total (value f z) 0 with h|h
  · exact rigid' z hz hzr hzc h
  have h' := rigid' (fun i j => - z i j) (fun i j h => hz i j (by simpa using h))
    (by simp [hzr]) (by simp [hzc]) (by simpa [value] using h)
  simpa using h'

end HalfFlow
end

open Finset
set_option maxHeartbeats 2000000
theorem half_bundle_price_supported_round
    {I G : Type} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    (f x : I → G → ℝ) (hx : ∀ i j, 0 ≤ x i j)
    (hr : ∀ i, ∃ n : ℤ, (∑ j, x i j) = (n:ℝ))
    (hc : ∀ j, ∃ n : ℤ, (∑ i, x i j) = (n:ℝ))
    (hm : ∀ i, (∑ j, x i j) ≤ 2) :
    ∃ y : I → G → ℝ, (∀ i j, y i j = 0 ∨ y i j = 1 ∨ y i j = 2) ∧
      (∀ i j, 0 < y i j → 0 < x i j) ∧ (∀ i, ∑ j, y i j = ∑ j, x i j) ∧
      (∀ j, ∑ i, y i j = ∑ i, x i j) ∧
      (∑ i, ∑ j, x i j * f i j) ≤ (∑ i, ∑ j, y i j * f i j) := by
  classical
  obtain ⟨y,hy,hr',hc',hf,hi,rig⟩ := HalfFlow.reduce_inside f x hx
  have peel := HalfFlow.peel rig
  refine ⟨y,?_,fun i j he => (mem_filter.mp
    (hi (show (i,j) ∈ HalfFlow.support y from mem_filter.mpr ⟨mem_univ _,he⟩))).2,hr',hc',hf⟩
  have recover (A : Type) [Fintype A] [DecidableEq A] (v : A → ℝ) (a : A) (n : ℤ)
      (hs : (∑ x, v x) = (n : ℝ))
      (ho : ∀ x, x ≠ a → ∃ z : ℤ, v x = (z : ℝ)) :
      ∃ z : ℤ, v a = (z : ℝ) := by
    have he : (∑ x ∈ univ.erase a, v x) = ((∑ x ∈ univ.erase a, ⌊v x⌋ : ℤ) : ℝ) := by
      rw [Int.cast_sum]
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨z,hz⟩ := ho x (mem_erase.mp hx).1
      rw [hz,Int.floor_intCast]
    refine ⟨n - ∑ x ∈ univ.erase a, ⌊v x⌋, ?_⟩
    rw [Int.cast_sub,← he,← hs,← sum_erase_add univ v (mem_univ a)]
    ring
  let E := univ.filter fun e : I × G => ¬ ∃ z : ℤ, y e.1 e.2 = (z : ℝ)
  have memE (i : I) (j : G) : (i,j) ∈ E ↔ ¬ ∃ z : ℤ, y i j = (z : ℝ) := by
    simp only [E,mem_filter,mem_univ,true_and]
  have pos (e : I × G) (he : e ∈ E) : 0 < y e.1 e.2 := by
    apply lt_of_le_of_ne (hy e.1 e.2)
    intro hz
    exact (memE e.1 e.2).mp he ⟨0,by rw [Int.cast_zero]; exact hz.symm⟩
  have integral (i : I) (j : G) : ∃ z : ℤ, y i j = (z : ℝ) := by
    by_contra h
    obtain ⟨e,he,hl⟩ := peel E ⟨(i,j),(memE i j).mpr h⟩ pos
    apply (memE e.1 e.2).mp he
    rcases hl with row | col
    · obtain ⟨l,hl⟩ := hr e.1
      refine recover G (y e.1) e.2 l ((hr' _).trans hl) ?_
      intro x hne
      by_contra hx
      exact hne (congrArg Prod.snd (row (e.1,x) ((memE e.1 x).mpr hx) rfl))
    · obtain ⟨l,hl⟩ := hc e.2
      refine recover I (fun x => y x e.2) e.1 l ((hc' _).trans hl) ?_
      intro x hne
      by_contra hx
      exact hne (congrArg Prod.fst (col (x,e.2) ((memE x e.2).mpr hx) rfl))
  intro i j
  have h₀ := hy i j
  have h₂ : y i j ≤ 2 :=
    (single_le_sum (f := y i) (fun x _ => hy i x) (mem_univ j)).trans
      ((hr' i).le.trans (hm i))
  obtain ⟨z,hz⟩ := integral i j
  rw [hz] at h₀ h₂ ⊢
  have z₀ : 0 ≤ z := by exact_mod_cast h₀
  have z₂ : z ≤ 2 := by exact_mod_cast h₂
  interval_cases z <;> norm_num
end

section
open Finset
set_option maxHeartbeats 1600000

theorem half_bundle_price_mixed_round
    {I G : Type} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    (h m l f : I → G → ℝ)
    (hn : ∀ i j, 0 ≤ h i j) (mn : ∀ i j, 0 ≤ m i j) (ln : ∀ i j, 0 ≤ l i j)
    (hh : ∀ i, (∑ j, h i j) = 2) (hm : ∀ i, (∑ j, m i j) = 1)
    (hl : ∀ i, (∑ j, l i j) ≤ 1)
    (hc : ∀ j, (∑ i, (h i j + m i j + l i j)) = 2) :
    ∃ H M L : I → G → ℝ,
      (∀ i j, H i j = 0 ∨ H i j = 1 ∨ H i j = 2) ∧
      (∀ i j, M i j = 0 ∨ M i j = 1) ∧
      (∀ i j, L i j = 0 ∨ L i j = 1) ∧
      (∀ i j, 0 < H i j → 0 < h i j) ∧
      (∀ i j, 0 < M i j → 0 < m i j) ∧
      (∀ i j, 0 < L i j → 0 < l i j) ∧
      (∀ i, (∑ j, H i j) = 2) ∧ (∀ i, (∑ j, M i j) = 1) ∧
      (∀ i, (∑ j, L i j) = 0 ∨ (∑ j, L i j) = 1) ∧
      (∀ j, (∑ i, (H i j + M i j + L i j)) = 2) ∧
      (∑ i, ∑ j, l i j * f i j) ≤ (∑ i, ∑ j, L i j * f i j) := by
  classical
  let X (a : I × Fin 3) (b : Option G) : ℝ :=
    match b with
    | none => if a.2 = 2 then 1 - ∑ j, l a.1 j else 0
    | some j => if a.2 = 0 then h a.1 j else if a.2 = 1 then m a.1 j else l a.1 j
  let F (a : I × Fin 3) (b : Option G) : ℝ :=
    match b with
    | none => 0
    | some j => if a.2 = 2 then f a.1 j else 0
  have xn (a b) : 0 ≤ X a b := by
    cases b with
    | none =>
      simp only [X]
      split
      · exact sub_nonneg.mpr (hl _)
      exact le_rfl
    | some j =>
      simp only [X]
      split
      · exact hn _ _
      split
      · exact mn _ _
      exact ln _ _
  have xr (a : I × Fin 3) :
      (∑ b, X a b) = (if a.2 = 0 then 2 else 1) := by
    rcases a with ⟨i,t⟩
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl|rfl|rfl <;>
      simp [Fintype.sum_option, X, hh, hm] <;> ring
  have xc (j : G) : (∑ a, X a (some j)) = 2 := by
    simpa [Fintype.sum_prod_type, Fin.sum_univ_three, X, add_assoc] using hc j
  have extra : (∑ a, X a none) + (Fintype.card G : ℝ)*2 = (Fintype.card I : ℝ)*4 := by
    have t : (∑ a, ∑ b, X a b) = (Fintype.card I : ℝ)*4 := by
      simp_rw [xr]
      norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, show (2:Fin 3) ≠ 0 by decide]
    rw [sum_comm, Fintype.sum_option] at t
    simpa [xc,add_comm] using t
  have rows (a) : ∃ n : ℤ, (∑ b, X a b) = (n:ℝ) := by
    rw [xr]
    split
    · exact ⟨2,by norm_num⟩
    exact ⟨1,by norm_num⟩
  have cols (b) : ∃ n : ℤ, (∑ a, X a b) = (n:ℝ) := by
    cases b with
    | none =>
      refine ⟨(Fintype.card I : ℤ)*4 - (Fintype.card G : ℤ)*2, ?_⟩
      push_cast
      exact eq_sub_of_add_eq extra
    | some j => exact ⟨2, by simpa using xc j⟩
  have bound (a) : (∑ b, X a b) ≤ 2 := by
    rw [xr]
    split <;> norm_num
  obtain ⟨Y,yi,ys,yr,yc,yf⟩ := half_bundle_price_supported_round F X xn rows cols bound
  have yn (a b) : 0 ≤ Y a b := by
    rcases yi a b with hz|hz|hz <;> rw [hz] <;> norm_num
  have unit (a : I × Fin 3) (ha : a.2 ≠ 0) (b) : Y a b = 0 ∨ Y a b = 1 := by
    have hle : Y a b ≤ ∑ k, Y a k :=
      single_le_sum (f := Y a) (fun k _ => yn a k) (mem_univ b)
    rw [yr, xr, if_neg ha] at hle
    rcases yi a b with hz|hz|hz
    · exact Or.inl hz
    · exact Or.inr hz
    linarith only [hz,hle]
  have drop (i : I) (t : Fin 3) (ht : t ≠ 2) : Y (i,t) none = 0 := by
    apply le_antisymm _ (yn _ _)
    by_contra! pos
    have z := ys _ _ pos
    simp [X,ht] at z
  have objective (Z : I × Fin 3 → Option G → ℝ) :
      (∑ a, ∑ b, Z a b * F a b) = ∑ i, ∑ j, Z (i,2) (some j) * f i j := by
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_option, F]
  refine ⟨fun i j => Y (i,0) (some j), fun i j => Y (i,1) (some j),
    fun i j => Y (i,2) (some j), fun i j => yi _ _,
    fun i j => unit (i,1) (by simp) _, fun i j => unit (i,2) (by simp) _,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j hij
    simpa [X] using ys (i,0) (some j) hij
  · intro i j hij
    simpa [X] using ys (i,1) (some j) hij
  · intro i j hij
    simpa [X] using ys (i,2) (some j) hij
  · intro i
    have h0 := (yr (i,0)).trans (xr _)
    simpa [Fintype.sum_option, drop i 0 (by decide)] using h0
  · intro i
    have h1 := (yr (i,1)).trans (xr _)
    simpa [Fintype.sum_option, drop i 1 (by decide)] using h1
  · intro i
    have h2 := (yr (i,2)).trans (xr _)
    rw [Fintype.sum_option] at h2
    have htot : (∑ j, Y (i,2) (some j)) + Y (i,2) none = 1 := by
      simpa [add_comm] using h2
    rcases unit (i,2) (by simp) none with h0|h1
    · right
      linarith only [h0,htot]
    left
    linarith only [h1,htot]
  · intro j
    simpa [Fintype.sum_prod_type, Fin.sum_univ_three, add_assoc] using
      (yc (some j)).trans (xc j)
  rw [objective, objective] at yf
  simpa [X] using yf
end

section
namespace HalfMixed
open Finset
set_option maxHeartbeats 1600000
variable {G : Type} [Fintype G]

/-- Extract a prescribed mass in nonincreasing price order, dividing ties proportionally. -/
lemma take_mass (z β : G → ℝ) (a : ℝ) (hz : ∀ j, 0 ≤ z j) (ha : 0 < a)
    (ht : a ≤ ∑ j, z j) :
    ∃ y w : G → ℝ, (∀ j, 0 ≤ y j) ∧ (∀ j, 0 ≤ w j) ∧
      (∀ j, z j = y j + w j) ∧ (∑ j, y j) = a ∧ (∑ j, w j) = (∑ j, z j) - a ∧
      (∀ j k, 0 < y j → 0 < w k → β k ≤ β j) := by
  classical
  let mass (i : G) := ∑ j, if β i ≤ β j then z j else 0
  let F := univ.filter fun i : G => a ≤ mass i
  have hn : (univ : Finset G).Nonempty := by
    by_contra h
    have hh : (∑ j, z j) ≤ 0 := sum_nonpos fun j hj => (h ⟨j,hj⟩).elim
    exact ha.not_ge (ht.trans hh)
  have hF : F.Nonempty := by
    obtain ⟨i,hi,hmin⟩ := exists_min_image univ β hn
    have hm : mass i = ∑ j, z j :=
      sum_congr rfl fun j hj => if_pos (hmin j hj)
    exact ⟨i,mem_filter.mpr ⟨hi,ht.trans hm.ge⟩⟩
  obtain ⟨i,hi,hmax⟩ := exists_max_image F β hF
  let p := β i
  let above (j : G) := if p < β j then z j else 0
  let tie (j : G) := if p = β j then z j else 0
  let u := ∑ j, above j
  let v := ∑ j, tie j
  have hu : u < a := by
    by_contra! h
    let J := univ.filter fun j : G => p < β j
    have hJ : J.Nonempty := by
      by_contra h0
      have hu0 : u ≤ 0 := by
        refine sum_nonpos fun j hj => ?_
        have hh : ¬ p < β j := fun h' => h0 ⟨j,mem_filter.mpr ⟨hj,h'⟩⟩
        simp [above,hh]
      exact ha.not_ge (h.trans hu0)
    obtain ⟨k,hk,hmin⟩ := exists_min_image J β hJ
    have hle : u ≤ mass k := by
      refine sum_le_sum fun j hj => ?_
      change above j ≤ (if β k ≤ β j then z j else 0)
      by_cases hl : p < β j
      · simp [above,hl,hmin j (mem_filter.mpr ⟨hj,hl⟩)]
      simp only [above,if_neg hl]
      split
      · exact hz _
      exact le_rfl
    exact (show p < β k from (mem_filter.mp hk).2).not_ge
      (hmax k (mem_filter.mpr ⟨mem_univ _,h.trans hle⟩))
  have huv : a ≤ u + v := by
    have hm : mass i = u + v := by
      unfold mass u v
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      change (if p ≤ β j then z j else 0) = above j + tie j
      rcases lt_trichotomy p (β j) with h|h|h
      · simp [above,tie,h,h.le,h.ne]
      · simp [above,tie,h]
      simp [above,tie,h.not_ge,h.not_gt,h.ne']
    exact (show a ≤ mass i from (mem_filter.mp hi).2).trans hm.le
  have hv : 0 < v := by linarith only [hu,huv]
  let t := (a-u)/v
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hu.le) hv.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hv).mpr (by linarith only [huv])
  let y j := above j + t * tie j
  have hy (j : G) : 0 ≤ y j ∧ y j ≤ z j := by
    rcases lt_trichotomy p (β j) with h|h|h
    · simp [y,above,tie,h,h.ne,hz]
    · have he : y j = t * z j := by simp [y,above,tie,h]
      rw [he]
      exact ⟨mul_nonneg ht0 (hz j), by simpa using mul_le_mul_of_nonneg_right ht1 (hz j)⟩
    simp [y,above,tie,h.not_gt,h.ne',hz]
  have hsum : ∑ j, y j = a := by
    simp only [y,sum_add_distrib,← mul_sum]
    change u + (a-u)/v*v = a
    rw [div_mul_cancel₀ _ hv.ne']
    ring
  refine ⟨y,fun j => z j - y j,fun j => (hy j).1,fun j => sub_nonneg.mpr (hy j).2,
    fun j => by ring,hsum,by rw [sum_sub_distrib,hsum],?_⟩
  intro j k hj hk
  have lo : p ≤ β j := by
    by_contra! h
    simp [y,above,tie,h.not_gt,h.ne'] at hj
  have up : β k ≤ p := by
    by_contra! h
    simp [y,above,tie,h,h.ne] at hk
  exact up.trans lo

/-- A row split, with prices compared only where the indicated groups have positive mass. -/
structure Split (z β : G → ℝ) (s : ℝ) (a m l : G → ℝ) (κ : ℝ) : Prop where
  high_nn : ∀ j, 0 ≤ a j
  mid_nn : ∀ j, 0 ≤ m j
  low_nn : ∀ j, 0 ≤ l j
  total : ∀ j, z j = a j + m j + l j
  high_sum : ∑ j, a j = 2
  mid_sum : ∑ j, m j = 1
  low_sum : ∑ j, l j = s - 3
  low_le_one : (∑ j, l j) ≤ 1
  high_mid : ∀ j k, 0 < a j → 0 < m k → β k ≤ β j
  mid_low : ∀ j k, 0 < m j → 0 < l k → β k ≤ β j
  high_price : ∀ j, 0 < a j → κ ≤ β j
  mid_price : ∀ j, 0 < m j → β j ≤ κ
  attained : ∃ j, 0 < m j ∧ β j = κ
  cap_nn : 0 ≤ κ
  mid_value_nn : 0 ≤ ∑ j, m j * β j
  low_value_nn : 0 ≤ ∑ j, l j * β j
  mid_value : (∑ j, m j * β j) ≤ κ
  low_value : (∑ j, l j * β j) ≤ (s - 3) * (∑ j, m j * β j)
  value : 2 * κ + (∑ j, m j * β j) + (∑ j, l j * β j) ≤ ∑ j, z j * β j
  dummy : (∀ j, 0 < z j → β j = 0) → κ = 0

end HalfMixed

open Finset
set_option maxHeartbeats 1600000

theorem half_bundle_price_mixed_split {G : Type} [Fintype G]
    (z β : G → ℝ) (s : ℝ) (hz : ∀ j, 0 ≤ z j) (hβ : ∀ j, 0 ≤ β j)
    (hs : ∑ j, z j = s) (hs3 : 3 ≤ s) (hs4 : s ≤ 4) :
    ∃ (a m l : G → ℝ) (κ : ℝ), HalfMixed.Split z β s a m l κ := by
  classical
  obtain ⟨a,w,ha,hw,hzw,hsa,hsw,haw⟩ :=
    HalfMixed.take_mass z β 2 hz (by norm_num) (by linarith only [hs,hs3])
  obtain ⟨m,l,hm,hl,hwl,hsm,hsl,hml⟩ :=
    HalfMixed.take_mass w β 1 hw (by norm_num) (by linarith only [hsw,hs,hs3])
  have low : ∑ j, l j = s - 3 := by linarith only [hsl,hsw,hs]
  have total (j) : z j = a j + m j + l j := by rw [hzw,hwl,add_assoc]
  have ham (j k) (hj : 0 < a j) (hk : 0 < m k) : β k ≤ β j :=
    haw j k hj (by rw [hwl]; exact add_pos_of_pos_of_nonneg hk (hl k))
  let J := univ.filter fun j : G => 0 < m j
  have hJ : J.Nonempty := by
    by_contra h
    have h0 : (∑ j, m j) ≤ 0 := sum_nonpos fun j hj =>
      le_of_not_gt fun hpos => h ⟨j,mem_filter.mpr ⟨hj,hpos⟩⟩
    linarith only [h0,hsm]
  obtain ⟨i,hi,hmax⟩ := exists_max_image J β hJ
  have hi' : 0 < m i := (mem_filter.mp hi).2
  have ha' (j) (hj : 0 < a j) : β i ≤ β j := ham j i hj hi'
  have hm' (j) (hj : 0 < m j) : β j ≤ β i :=
    hmax j (mem_filter.mpr ⟨mem_univ _,hj⟩)
  have hhigh : 2 * β i ≤ ∑ j, a j * β j := by
    calc
      _ = ∑ j, a j * β i := by rw [← sum_mul,hsa]
      _ ≤ _ := by
        refine sum_le_sum fun j _ => ?_
        rcases (ha j).eq_or_lt with h|h
        · simp [← h]
        exact mul_le_mul_of_nonneg_left (ha' j h) (ha j)
  have hmid : (∑ j, m j * β j) ≤ β i := by
    calc
      _ ≤ ∑ j, m j * β i := by
        refine sum_le_sum fun j _ => ?_
        rcases (hm j).eq_or_lt with h|h
        · simp [← h]
        exact mul_le_mul_of_nonneg_left (hm' j h) (hm j)
      _ = _ := by rw [← sum_mul,hsm,one_mul]
  have hlow (k) (hk : 0 < l k) : β k ≤ ∑ j, m j * β j := by
    calc
      _ = ∑ j, m j * β k := by rw [← sum_mul,hsm,one_mul]
      _ ≤ _ := by
        refine sum_le_sum fun j _ => ?_
        rcases (hm j).eq_or_lt with h|h
        · simp [← h]
        exact mul_le_mul_of_nonneg_left (hml j k h hk) (hm j)
  refine ⟨a,m,l,β i,ha,hm,hl,total,hsa,hsm,low,by linarith only [low,hs4],
    ham,hml,ha',hm',⟨i,hi',rfl⟩,hβ i,
    sum_nonneg (fun j _ => mul_nonneg (hm j) (hβ j)),
    sum_nonneg (fun j _ => mul_nonneg (hl j) (hβ j)),hmid,?_,?_,?_⟩
  · calc
      _ ≤ ∑ j, l j * (∑ k, m k * β k) := by
        refine sum_le_sum fun j _ => ?_
        rcases (hl j).eq_or_lt with h|h
        · simp [← h]
        exact mul_le_mul_of_nonneg_left (hlow j h) (hl j)
      _ = _ := by rw [← sum_mul,low]
  · simp only [total,add_mul,sum_add_distrib]
    exact add_le_add (add_le_add hhigh le_rfl) le_rfl
  intro h
  exact h i (by linarith only [total i,ha i,hi',hl i])
end

section
noncomputable section
namespace HalfMixed
open Finset HalfBand
set_option maxHeartbeats 1800000

/-- Contribution of the last group to the linear transportation objective.
The last two arguments are its mass and its item-price sum, excluding slack. -/
def flow (c a κ t l : ℝ) : ℝ :=
  t * ((groupFee c - pairFee c)*a - excess c*κ) - HalfBand.unit c*l

/-- Scalar inequalities normalized to one row, with t = 2/(1-c) - 3. -/
lemma normalized {c t : ℝ} (lo : 1/3 ≤ c) (up : c ≤ 7/15)
    (ht : t*(1-c) = 3*c-1) :
    groupFee c - t*(groupFee c-pairFee c) ≤ 1/6 ∧
    t*excess c ≤ 1/6-HalfBand.unit c ∧
    2*t*(HalfBand.unit c+excess c) ≤ (3+t)*(1/6-HalfBand.unit c) := by
  have hp : 0 < 1-c := by linarith only [up]
  have mult (x : ℝ) : t*(1-c)*x = (3*c-1)*x := by rw [ht]
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hp
    linarith only [HalfBand.alpha lo up,mult (groupFee c-pairFee c)]
  · apply le_of_mul_le_mul_right _ hp
    linarith only [HalfBand.beta00 lo up,mult (excess c)]
  have h := HalfBand.beta10 lo up
  have h₁ : HalfBand.one c = 3*HalfBand.unit c + excess c := by
    unfold HalfBand.unit excess
    ring
  have h₂ : HalfBand.two c = 3*HalfBand.unit c := by
    unfold HalfBand.unit
    ring
  rw [h₁,h₂] at h
  apply le_of_mul_le_mul_right _ hp
  linarith only [h,ht,mult (3*HalfBand.unit c+2*excess c)]

/-- The high group contributes at least twice the cutoff. The middle group
has mass one and the low group's average cannot exceed its average. -/
lemma fractional_items {c t κ h l V : ℝ} (lo : 1/3 ≤ c) (up : c ≤ 7/15)
    (ht : t*(1-c) = 3*c-1)
    (hn : 0 ≤ h) (hk : h ≤ κ) (hl : 0 ≤ l) (hlh : l ≤ t*h)
    (hV : 2*κ+h+l ≤ V) :
    2*t*excess c*κ + 2*HalfBand.unit c*l ≤ (1/6-HalfBand.unit c)*V := by
  obtain ⟨_,hk₀,hk₁⟩ := normalized lo up ht
  have hb := sub_nonneg.mpr (HalfBand.cap0 lo up)
  have hbase := mul_le_mul_of_nonneg_left hV hb
  have hmid := mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr hk₀)
  rcases le_total (2*HalfBand.unit c) (1/6-HalfBand.unit c) with small|large
  · linarith only [hbase,hmid,mul_le_mul_of_nonneg_right small hl,
      mul_nonneg hb hn,mul_nonneg (sub_nonneg.mpr hk₀) hn]
  linarith only [hbase,hmid,mul_le_mul_of_nonneg_right hk₁ hn,
    mul_le_mul_of_nonneg_left hlh (sub_nonneg.mpr large)]

/-- A zero-price padding row may have a different last-group mass. -/
lemma fractional_row {c t a κ h l V : ℝ} (lo : 1/3 ≤ c) (up : c ≤ 7/15)
    (ht : t*(1-c) = 3*c-1 ∨ a = 0 ∧ κ = 0 ∧ l = 0)
    (ha : 0 ≤ a) (hn : 0 ≤ h) (hk : h ≤ κ) (hl : 0 ≤ l)
    (hlh : l ≤ t*h) (hV : 2*κ+h+l ≤ V) :
    2*(groupFee c-1/6)*a ≤ 2*flow c a κ t l + (1/6-HalfBand.unit c)*V := by
  unfold flow
  rcases ht with he|⟨rfl,rfl,rfl⟩
  · have hitems := fractional_items lo up he hn hk hl hlh hV
    linarith only [hitems,mul_le_mul_of_nonneg_right (normalized lo up he).1 ha]
  have hv : 0 ≤ V := by linarith only [hn,hV]
  linarith only [mul_nonneg (sub_nonneg.mpr (HalfBand.cap0 lo up)) hv]

/-- Translate a comparison of transportation prices into the exact
comparison used in the mixed-degree estimate. -/
lemma flow_of_prices {I G : Type} [Fintype I] [Fintype G] (c : ℝ)
    (a κ t δ l L : I → ℝ) (b : G → ℝ) (p q : I → G → ℝ)
    (ht : ∀ i, ∑ j, p i j = t i) (hd : ∀ i, ∑ j, q i j = δ i)
    (hl : ∀ i, ∑ j, p i j*b j = l i) (hL : ∀ i, ∑ j, q i j*b j = L i)
    (hprice : (∑ i, ∑ j, p i j*((groupFee c-pairFee c)*a i -
      excess c*κ i - HalfBand.unit c*b j)) ≤
      ∑ i, ∑ j, q i j*((groupFee c-pairFee c)*a i -
      excess c*κ i - HalfBand.unit c*b j)) :
    (∑ i, flow c (a i) (κ i) (t i) (l i)) ≤
      ∑ i, flow c (a i) (κ i) (δ i) (L i) := by
  have eq (x : I → G → ℝ) (i : I) :
      (∑ j, x i j*((groupFee c-pairFee c)*a i - excess c*κ i -
        HalfBand.unit c*b j)) =
      flow c (a i) (κ i) (∑ j, x i j) (∑ j, x i j*b j) := by
    unfold flow
    rw [sum_mul,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  simpa only [eq,ht,hd,hl,hL] using hprice

/-- The combined budget on a degree-four row. Pair each of the two
high slots with one of the other two slots. Here z is the middle slot
and w is the low slot. -/
lemma four {n m : ℕ} (C : HalfTwin.Cost n m) (x y z w : Fin m) (κ : ℝ)
    (hx : C.b z ≤ C.b x) (hy : C.b z ≤ C.b y) (hk : C.b z ≤ κ) :
    C.V x z + C.V y w ≤
      C.A*(C.b x+C.b y+C.b z+C.b w) + 2*C.E*κ + 2*C.A*C.b w := by
  have hn : 0 ≤ 3*C.A-C.E := by linarith only [C.le,C.an]
  have htop : 2*C.b z ≤ C.b x+C.b y := by linarith only [hx,hy]
  unfold HalfTwin.Cost.V
  linarith only [mul_le_mul_of_nonneg_left (min_le_right (C.b x) (C.b z)) hn,
    mul_le_mul_of_nonneg_left (min_le_right (C.b y) (C.b w)) hn,
    mul_le_mul_of_nonneg_left htop (sub_nonneg.mpr C.le),
    mul_le_mul_of_nonneg_left hk C.nn]

end HalfMixed
end

open Finset HalfBand HalfMixed
set_option maxHeartbeats 2200000

/-- The sums V and V' count incidences before and after transportation
rounding. B is the sum of item prices. Each row budget w includes the
nonroot penalty in the complementary plans. -/
theorem half_bundle_price_mixed_scalars
    {I : Type} [Fintype I] (c X B : ℝ) (a t δ V V' κ h l L w : I → ℝ)
    (lo : 1/3 ≤ c) (up : c ≤ 7/15)
    (ha : ∀ i, 0 ≤ a i)
    (ht : ∀ i, t i*(1-c) = 3*c-1 ∨ a i = 0 ∧ κ i = 0 ∧ l i = 0)
    (hn : ∀ i, 0 ≤ h i) (hk : ∀ i, h i ≤ κ i)
    (hl : ∀ i, 0 ≤ l i) (hlh : ∀ i, l i ≤ t i*h i)
    (hV : ∀ i, 2*κ i+h i+l i ≤ V i)
    (hv : (∑ i, V i) = 2*B) (hv' : (∑ i, V' i) = 2*B)
    (hflow : (∑ i, flow c (a i) (κ i) (t i) (l i)) ≤
      ∑ i, flow c (a i) (κ i) (δ i) (L i))
    (hw : ∀ i, w i ≤
      2*(groupFee c-pairFee c)*a i*(1-δ i) + HalfBand.unit c*V' i +
      2*excess c*κ i*δ i + 2*HalfBand.unit c*L i)
    (hX : X ≤ (∑ i, a i) + (1-c)*B) :
    X + (∑ i, w i)/2 ≤ (7/6-pairFee c)*(∑ i, a i) + (7/6-c)*B := by
  have bound (i : I) :
      w i ≤ 2*(1/6-pairFee c)*a i + (1/6-HalfBand.unit c)*V i +
        HalfBand.unit c*V' i + 2*flow c (a i) (κ i) (t i) (l i) -
        2*flow c (a i) (κ i) (δ i) (L i) := by
    have hrow := fractional_row lo up (ht i) (ha i) (hn i) (hk i) (hl i) (hlh i) (hV i)
    unfold flow at hrow ⊢
    linarith only [hrow,hw i]
  have hsum := sum_le_sum (s:=univ) fun i _ => bound i
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,hv,hv'] at hsum
  linarith only [hsum,hflow,hX]
end

noncomputable section
namespace HalfMix
open Finset HalfBand HalfTwin
set_option maxHeartbeats 2500000

lemma by_group {m : ℕ} (h b : Fin m → ℝ) (k : ℝ)
    (hn : ∀ j, 0 ≤ h j) (hp : ∀ j, 0 < h j → k ≤ b j) :
    (∑ j, h j)*k ≤ ∑ j, h j*b j := by
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rcases (hn j).eq_or_lt with e|e
  · simp [← e]
  exact mul_le_mul_of_nonneg_left (hp j e) e.le

lemma price_ticket {n m : ℕ} (C : Cost n m) (h g l : Fin n → Fin m → ℝ)
    (κ : Fin n → ℝ) (hn : ∀ i j, 0 ≤ h i j) (gn : ∀ i j, 0 ≤ g i j)
    (ln : ∀ i j, 0 ≤ l i j) (hs : ∀ i, ∑ j, h i j = 2)
    (gs : ∀ i, ∑ j, g i j = 1) (ls : ∀ i, (∑ j, l i j) = 0 ∨ (∑ j, l i j) = 1)
    (hh : ∀ i j, 0 < h i j → κ i ≤ C.b j) (hg : ∀ i j, 0 < g i j → C.b j ≤ κ i)
    (i : Fin n) :
    Ticket C (fun i j => h i j+g i j+l i j)
      (fun i => C.N i*(1-∑ j, l i j)+C.A*(∑ j, (h i j+g i j+l i j)*C.b j)+
        2*C.E*κ i*(∑ j, l i j)+2*C.A*(∑ j, l i j*C.b j)) i := by
  rcases ls i with he|he
  · left
    refine ⟨by rw [sum_add_distrib,sum_add_distrib,hs,gs,he]; norm_num,?_⟩
    simp only [he]
    have lp : 0 ≤ ∑ j, l i j*C.b j := sum_nonneg fun j _ => mul_nonneg (ln i j) (C.pos j)
    linarith only [mul_nonneg C.an lp]
  right
  refine ⟨by rw [sum_add_distrib,sum_add_distrib,hs,gs,he]; norm_num,
    fun j => g i j+l i j,fun j => add_nonneg (gn i j) (ln i j),
    fun j => by linarith only [hn i j],by rw [sum_add_distrib,gs,he]; norm_num,?_⟩
  have hi := by_group (h i) C.b (κ i) (hn i) (hh i)
  rw [hs] at hi
  have mid : (∑ j, g i j*C.b j) ≤ κ i := by
    calc
      _ ≤ ∑ j, g i j*κ i := by
        apply sum_le_sum
        intro j _
        rcases (gn i j).eq_or_lt with e|e
        · simp [← e]
        exact mul_le_mul_of_nonneg_left (hg i j e) e.le
      _ = _ := by rw [← sum_mul,gs,one_mul]
  simp only [he]
  simp only [add_mul,sum_add_distrib]
  linarith only [mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr C.le),
    mul_le_mul_of_nonneg_left mid C.an]

lemma col_price {n m : ℕ} (Y : Fin n → Fin m → ℝ) (b : Fin m → ℝ)
    (hc : ∀ j, ∑ i, Y i j = 2) :
    (∑ i, ∑ j, Y i j*b j) = 2*(∑ j, b j) := by
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun j _ => by rw [← sum_mul,hc]

end HalfMix
end

open Finset HalfTree HalfBand HalfMix HalfMixed
set_option maxHeartbeats 4500000

theorem half_bundle_price_mixed_forest
    {n m : ℕ} (z : ℝ) (y : Fin n → Fin m → ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ)
    (lo : 1/3 ≤ z) (up : z ≤ 7/15) (hy : ∀ i j, 0 ≤ y i j)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hr : ∀ i, 3 ≤ ∑ j, y i j ∧ (∑ j, y i j) ≤ 4)
    (hs : ∀ i, (∑ j, y i j) = 2/(1-z) ∨
       (a i = 0 ∧ ∀ j, 0 < y i j → b j = 0))
    (hc : ∀ j, ∑ i, y i j = 2)
    (peel : ∀ E : Finset (Fin n × Fin m), E.Nonempty → (∀ e ∈ E, 0 < y e.1 e.2) →
      ∃ e ∈ E, (∀ t ∈ E, t.1 = e.1 → t = e) ∨ (∀ t ∈ E, t.2 = e.2 → t = e)) :
    ∃ L : List (Mark n m),
      (L.map parts).sum = ((univ : Finset (Fin n)).val,(univ : Finset (Fin m)).val) ∧
      (∀ t ∈ L, aligned (fun i j => 0 < y i j) t) ∧
      (L.map (penalty z a b)).sum ≤ (1/6-pairFee z)*(∑ i, a i)+(∑ j, b j)/6 := by
  classical
  let C : HalfTwin.Cost n m := ⟨z,a,b,fun i j => 0 < y i j,lo,up,hb⟩
  let t i := (∑ j, y i j) - 3
  choose h g l κ split using fun i =>
    half_bundle_price_mixed_split (y i) b _ (hy i) hb rfl (hr i).1 (hr i).2
  let f i j := (groupFee z-pairFee z)*a i-excess z*κ i-HalfBand.unit z*b j
  have cols (j) : (∑ i, (h i j+g i j+l i j)) = 2 := by
    refine Eq.trans (sum_congr rfl ?_) (hc j)
    exact fun i _ => ((split i).total j).symm
  obtain ⟨H,G,L,hH,hG,hL,hH',hG',hL',hsH,gs,ls,hc',hobj⟩ :=
    half_bundle_price_mixed_round h g l f (fun i => (split i).high_nn)
      (fun i => (split i).mid_nn) (fun i => (split i).low_nn)
      (fun i => (split i).high_sum) (fun i => (split i).mid_sum)
      (fun i => (split i).low_le_one) cols
  let Y i j := H i j+G i j+L i j
  let V i := ∑ j, y i j*b j
  let V' i := ∑ j, Y i j*b j
  let δ i := ∑ j, L i j
  let low i := ∑ j, l i j*b j
  let low' i := ∑ j, L i j*b j
  let mid i := ∑ j, g i j*b j
  let W i := 2*(groupFee z-pairFee z)*a i*(1-δ i)+HalfBand.unit z*V' i+
        2*excess z*κ i*δ i+2*HalfBand.unit z*low' i
  have Hn (i j) : 0 ≤ H i j := by rcases hH i j with e|e|e <;> linarith
  have Gn (i j) : 0 ≤ G i j := by rcases hG i j with e|e <;> linarith
  have Ln (i j) : 0 ≤ L i j := by rcases hL i j with e|e <;> linarith
  have pos (i j) : 0 < Y i j → 0 < y i j := by
    intro e
    have pp : 0 < H i j ∨ 0 < G i j ∨ 0 < L i j := by unfold Y at e; contrapose! e; linarith
    rw [(split i).total]
    have h1 := (split i).high_nn j
    have h2 := (split i).mid_nn j
    have h3 := (split i).low_nn j
    rcases pp with hp|hp|hp
    · linarith only [hH' _ _ hp,h2,h3]
    · linarith only [hG' _ _ hp,h1,h3]
    linarith only [hL' _ _ hp,h1,h2]
  have rule : HalfParts.Rules Y := by
    refine ⟨?_,fun E he hpos => peel E he (fun e he' => pos _ _ (hpos e he'))⟩
    intro i j
    have ub := (single_le_sum (f:=fun i => Y i j) (fun i _ =>
      add_nonneg (add_nonneg (Hn i j) (Gn i j)) (Ln i j)) (mem_univ i)).trans (hc' j).le
    unfold Y at ub ⊢
    rcases hH i j with e|e|e <;> rcases hG i j with g|g <;> rcases hL i j with l|l <;>
      norm_num [e,g,l] <;> norm_num [e,g,l] at ub
  have ticket (i) : Ticket C Y W i := price_ticket C H G L κ Hn Gn Ln hsH gs ls
    (fun i j hp => (split i).high_price _ (hH' i j hp))
    (fun i j hp => (split i).mid_price _ (hG' i j hp)) i
  have grove := half_bundle_price_mixed_pay C Y W rule pos ticket hc'
  obtain ⟨P,hp,hleg,hcost⟩ := half_bundle_price_complementary_paths _ _ _ grove
  refine ⟨P,hp,hleg,?_⟩
  have htt (i) : t i*(1-z) = 3*z-1 ∨ a i = 0 ∧ κ i = 0 ∧ low i = 0 := by
    rcases hs i with hr'|⟨e,zero⟩
    · left
      have ht := (eq_div_iff (show 1-z ≠ 0 by linarith)).mp hr'
      unfold t
      linarith only [ht]
    right
    refine ⟨e,(split i).dummy zero,sum_eq_zero fun j _ => ?_⟩
    rcases ((split i).low_nn j).eq_or_lt with en|en
    · rw [← en,zero_mul]
    rw [zero j (by rw [(split i).total]; linarith only [(split i).high_nn j,(split i).mid_nn j,en]),mul_zero]
  have hf := flow_of_prices z a κ t δ low low' b l L (fun i => (split i).low_sum)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hobj
  have hsum := half_bundle_price_mixed_scalars z ((∑ i, a i)+(1-z)*(∑ j, b j)) (∑ j, b j)
    a t δ V V' κ mid low low' W lo up ha htt (fun i => (split i).mid_value_nn)
    (fun i => (split i).mid_value) (fun i => (split i).low_value_nn)
    (fun i => (split i).low_value) (fun i => (split i).value)
    (col_price y b hc) (col_price Y b hc') hf (fun i => le_rfl) le_rfl
  apply hcost.trans
  linarith only [hsum]
