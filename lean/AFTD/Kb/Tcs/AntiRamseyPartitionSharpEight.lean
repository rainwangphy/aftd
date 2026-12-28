import AFTD.Prelude
import AFTD.Kb.Tcs.AntiRamseyPartitionSharpSixSeven
import AFTD.Kb.Tcs.AntiRamseyPartitionSharpFive
import AFTD.Kb.Tcs.AntiRamseyPartitionIntersectingGap
import AFTD.Kb.Tcs.AntiRamseyPartitionRankData
import AFTD.Kb.Tcs.AntiRamseyPartitionCyclicBound
import AFTD.Kb.Tcs.AntiRamseyPartitionNumber
import AFTD.Kb.Tcs.RainbowZeroSumFreeNumber
import AFTD.Kb.Tcs.AntiRamseyPartitionStarStability
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# anti_ramsey_partition_sharp_eight

Topic: combinatorics   Node: c8f526dde8c7

Provenance: formalization of a published result. Source: OP-4114, arXiv:2612.30376 Question 6.1. Theorem 1 of https://sarveshkapre.com/papers/rainbow-partitions/rainbow-partitions.pdf (26 December 2026). Restriction to r = 8. Direct proof by counting minimum representatives.

For r = 8 the number of colours in a rainbow-partition-free colouring is at most binom(r−1,ceil(r/2)) plus the cyclic zero-sum number at ceil(r/2).
-/

set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

namespace ARSmall.Eight
open Finset Var
open scoped FinsetFamily

abbrev E := Patch 8
abbrev Family := Fam 8

def paired (H : Family) := ∀ T ∈ H, Tᶜ ∈ H
def hits (H : Family) (A : E) := (H.filter (A ⊆ ·)).card
def budget (H P : Family) := ∑ A ∈ P, hits H A

lemma paired_sum {H : Family} (fl : paired H) (f : E → ℤ) :
    (∑ T ∈ H, f Tᶜ) = ∑ T ∈ H, f T := by
  refine sum_bij (fun T _ => Tᶜ) fl (fun _ _ _ _ e => compl_injective e) ?_ (fun _ _ => rfl)
  exact fun T h => ⟨Tᶜ,fl T h,compl_compl T⟩

lemma overlap {H : Family} (hs : H ⊆ allsets 8 4) (fl : paired H) {T : E} (ht : T ∈ H) :
    2*(∑ U ∈ H, ∑ A ∈ allsets 8 2, inc T A * inc U A) ≤ 3*(H.card:ℤ)+6 := by
  let F (U : E) := ((T ∩ U).card.choose 2 : ℤ)
  have size {U} (h : U ∈ H) : U.card = 4 := (mem_powersetCard.mp (hs h)).2
  have ct := size ht
  have b (U) (h : U ∈ H) : F U + F Uᶜ ≤
      3 + (if T = U then 3 else 0) + (if Tᶜ = U then 3 else 0) := by
    have a := card_sdiff_add_card_inter T U
    rw [sdiff_eq_inter_compl] at a
    have j : (T ∩ Uᶜ).card = 4 - (T ∩ U).card := by omega
    have top {V : E} (v : V.card = 4) (e : (T ∩ V).card = 4) : T = V :=
      (eq_of_subset_of_card_le (show T ∩ V ⊆ T from inter_subset_left) (by omega)).symm.trans
        (eq_of_subset_of_card_le (show T ∩ V ⊆ V from inter_subset_right) (by omega))
    unfold F
    rw [j]
    by_cases o : (T ∩ U).card = 0
    · have eq := top (size (fl U h)) (by omega : (T ∩ Uᶜ).card = 4)
      have eq' : Tᶜ = U := by rw [eq,compl_compl]
      rw [o,if_pos eq']
      split <;> decide
    by_cases z : (T ∩ U).card = 4
    · rw [z,if_pos (top (size h) z)]
      split <;> decide
    have u : ((T ∩ U).card.choose 2 : ℤ) + ((4-(T ∩ U).card).choose 2 : ℤ) ≤ 3 := by
      generalize (T ∩ U).card = k at a o z ⊢
      have l : k ≤ 4 := by omega
      interval_cases k <;> first | contradiction | decide
    split_ifs <;> omega
  have m := sum_le_sum b
  have eq (U) (h : U ∈ H) : (∑ V ∈ H, if U = V then (3:ℤ) else 0) = 3 := by
    rw [sum_eq_single_of_mem U h]
    · exact if_pos rfl
    exact fun V _ ne => if_neg ne.symm
  rw [sum_add_distrib,paired_sum fl F,sum_add_distrib,sum_add_distrib,eq T ht,
    eq Tᶜ (fl T ht),sum_const,nsmul_eq_mul] at m
  simp_rw [product_inc]
  unfold F at m
  linarith only [m]

lemma score_bound {H P : Family} (hs : H ⊆ allsets 8 4) (fl : paired H)
    {q : ℕ} (hq : H.card = 2*q) (hp : P ⊆ allsets 8 2) :
    2*(7*(budget H P:ℤ)-3*(q:ℤ)*P.card)^2 ≤
      3*(q:ℤ)*((q:ℤ)+7)*P.card*(28-(P.card:ℤ)) := by
  let X (A : E) := ∑ T ∈ H, inc T A
  let Y (A : E) := 7*X A - 3*(q:ℤ)
  have l : (allsets 8 2).card = 28 := (all_size 8).trans (by decide)
  have tot : (∑ A ∈ allsets 8 2, X A) = 12*(q:ℤ) := by
    have t (T) (h : T ∈ H) : (∑ A ∈ allsets 8 2, inc T A) = 6 := by
      unfold allsets
      rw [total_inc,inter_univ,(mem_powersetCard.mp (hs h)).2] <;> decide
    unfold X
    rw [sum_comm,sum_congr rfl t,sum_const,nsmul_eq_mul,hq]
    push_cast
    ring
  have second : (∑ A ∈ allsets 8 2, (X A)^2) ≤ 6*(q:ℤ)*((q:ℤ)+1) := by
    have b := sum_le_sum (s := H) (fun T h => overlap hs fl h)
    rw [← mul_sum,sum_const,nsmul_eq_mul,hq] at b
    unfold X
    rw [square_identity]
    push_cast at b
    linarith only [b]
  obtain ⟨z,e⟩ := center_sum (allsets 8 2) (fun A => 7*X A) (3*(q:ℤ)) (by
    rw [← mul_sum,tot,l]; push_cast; ring)
  have y : (∑ A ∈ allsets 8 2, (Y A)^2) ≤ 42*(q:ℤ)*((q:ℤ)+7) := by
    simp_rw [mul_pow,← mul_sum,l] at e
    push_cast at e
    unfold Y
    linarith only [e,second]
  have u := centered_bound hp Y z
  have v : (∑ A ∈ P, Y A) = 7*(budget H P:ℤ)-3*(q:ℤ)*P.card := by
    have k (A) : X A = (hits H A:ℤ) := by unfold X inc hits; rw [sum_boole]
    unfold budget Y
    simp_rw [k,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_sum]
    ring
  rw [v,l] at u
  push_cast at u
  have p := (card_le_card hp).trans l.le
  have pos : 0 ≤ (P.card:ℤ)*(28-(P.card:ℤ)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast p))
  linarith only [u,mul_le_mul_of_nonneg_left y pos]

lemma two_scores {H P : Family} (hs : H ⊆ allsets 8 4) (fl : paired H)
    {q : ℕ} (hq : H.card = 2*q) (hp : P ⊆ allsets 8 2) :
    2*(3*q*P.card - 7*budget H P)^2 ≤ 3*min (q*(q+7)) ((35-q)*(42-q))*P.card*(28-P.card) := by
  let L := allsets 8 4
  have l : L.card = 70 := by simp [L,allsets] <;> decide
  have qu : q ≤ 35 := by have h := card_le_card hs; change H.card ≤ L.card at h; omega
  have pu : P.card ≤ 28 := (card_le_card hp).trans ((all_size 8).trans (by decide)).le
  have k : paired (L \ H) := by
    intro T h
    obtain ⟨a,b⟩ := mem_sdiff.mp h
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,fun hh => b ?_⟩
    · rw [card_compl,Fintype.card_fin,(mem_powersetCard.mp a).2]
    simpa using fl Tᶜ hh
  have s : (L \ H).card = 2*(35-q) := by rw [card_sdiff_of_subset hs,l]; omega
  have sum : budget (L \ H) P + budget H P = 15*P.card := by
    unfold budget
    rw [← sum_add_distrib]
    have t (A) (h : A ∈ P) : hits (L \ H) A + hits H A = 15 := by
      unfold hits
      have fs : (L \ H).filter (A ⊆ ·) = L.filter (A ⊆ ·) \ H.filter (A ⊆ ·) := by
        ext U; simp only [mem_filter,mem_sdiff]; tauto
      rw [fs,card_sdiff_add_card_eq_card (filter_subset_filter _ hs)]
      unfold allsets
      have a := (mem_powersetCard.mp (hp h)).2
      rw [card_filter_powersetCard_subset A (univ : E) 4 (subset_univ A) (by omega),a,
        card_univ,Fintype.card_fin] <;> decide
    rw [sum_congr rfl t,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
  by_cases h : 7*budget H P ≤ 3*q*P.card
  · have a := score_bound hs fl hq hp
    have b := score_bound (show L \ H ⊆ allsets 8 4 from sdiff_subset) k s hp
    have eq : (budget (L \ H) P : ℤ) + budget H P = 15*(P.card:ℤ) := by exact_mod_cast sum
    rw [Nat.cast_sub qu] at b
    have goal : 2*(3*(q:ℤ)*P.card - 7*(budget H P:ℤ))^2 ≤
        3*((35-(q:ℤ))*(42-(q:ℤ)))*P.card*(28-(P.card:ℤ)) := by
      rw [eq_sub_of_add_eq eq] at b
      push_cast at b
      linarith only [b]
    rcases min_choice (q*(q+7)) ((35-q)*(42-q)) with e|e
    · rw [e]
      zify [h,pu]
      linarith only [a]
    rw [e]
    zify [h,pu,qu,show q ≤ 42 by omega]
    exact goal
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),zero_pow (by decide : 2 ≠ 0),mul_zero]
  exact Nat.zero_le _

def shadowMin (t : ℕ) := min (min t 15) ((t+11)/2)

/-- Compress up to twenty triples. Once all ten triples on the first five
points are present, each unused triple on the first six points still contains
a pair in the shadow. -/
lemma triple_shadow (X : Family) (hx : (X : Set E).Sized 3) :
    shadowMin X.card ≤ (∂ X).card := by
  let w : Fin 8 := 6
  let z : Fin 8 := 5
  let F := powersetCard 3 (Iio w)
  have cw : (Iio w).card = 6 := Fin.card_Iio w
  have cz : (Iio z).card = 5 := Fin.card_Iio z
  have cf : F.card = 20 := by unfold F; rw [card_powersetCard,cw] <;> decide
  obtain ⟨C,sub,size,init⟩ := ARShadow.init_exists (ARShadow.init_range w 3)
    (min X.card 20) (show min X.card 20 ≤ F.card by omega)
  have sh := kruskal_katona hx (size.le.trans (min_le_left _ _)) init
  unfold shadowMin
  rcases init.total (ARShadow.init_range z 3) with low|full
  · have h := ARShadow.incidences (by decide : 0 < 3) low (Subset.refl C)
      (fun S h hn => (hn h).elim)
    rw [cz] at h
    omega
  have h := ARShadow.incidences (by decide : 0 < 3) (Subset.refl F) sub (by
    intro S hS hn
    obtain ⟨su,sc⟩ := mem_powersetCard.mp hS
    have sz : S.erase z ⊆ Iio z := by
      intro x h
      obtain ⟨ne,mem⟩ := mem_erase.mp h
      have lt := mem_Iio.mp (su mem)
      have zw : z.val+1 = w.val := by unfold z w; decide
      exact mem_Iio.mpr (by omega)
    have hz : z ∈ S := by
      by_contra hh
      rw [erase_eq_of_notMem hh] at sz
      exact hn (full (mem_powersetCard.mpr ⟨sz,sc⟩))
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (Iio z \ S.erase z).card by
      rw [card_sdiff_of_subset sz,card_erase_of_mem hz,sc,cz] <;> decide)
    obtain ⟨ha,hna⟩ := mem_sdiff.mp ha
    refine ⟨S.erase z,?_,erase_subset _ _⟩
    have mem := full (mem_powersetCard.mpr ⟨insert_subset ha sz,
      show (insert a (S.erase z)).card = 3 by
        rw [card_insert_of_notMem hna,card_erase_of_mem hz,sc]⟩)
    simpa [hna] using erase_mem_shadow mem (mem_insert_self a (S.erase z)))
  rw [cw,cf] at h
  omega

end ARSmall.Eight

namespace ARSmall.Data
open Finset Var Eight
open scoped FinsetFamily
variable {c : ℕ}

def cuts (d : Data 8 c) := d.layer 4 ∪ (d.layer 4)ᶜˢ

lemma cut_data (d : Data 8 c) :
    d.cuts ⊆ allsets 8 4 ∧ paired d.cuts ∧ d.cuts.card = 2*(d.layer 4).card ∧
    ∀ U ∈ d.cuts, (d.R (d.f U)).card = 4 := by
  have h := d.inter 4 (by decide) (by decide) (by decide)
  have dis : Disjoint (d.layer 4) (d.layer 4)ᶜˢ :=
    disjoint_left.mpr fun _ a b => h a (mem_compls.mp b) disjoint_compl_right
  have aux (T) (ht : T ∈ d.layer 4) : (d.R (d.f T)).card = 4 := by
    rw [(d.at_layer ht).2,(d.at_layer ht).1]
  refine ⟨?_,?_,?_,?_⟩
  · intro U u
    rcases mem_union.mp u with a|a
    · exact d.member_layer 4 a
    have b := (d.at_layer (mem_compls.mp a)).1
    rw [card_compl,Fintype.card_fin] at b
    exact mem_powersetCard.mpr ⟨subset_univ _,by omega⟩
  · intro U u
    rcases mem_union.mp u with a|a
    · exact mem_union_right _ (mem_compls.mpr (by rw [compl_compl];exact a))
    exact mem_union_left _ (mem_compls.mp a)
  · unfold cuts
    rw [card_union_of_disjoint dis,card_compls,two_mul]
  intro U hU
  rcases mem_union.mp hU with a|a
  · exact aux U a
  rw [← d.flip U]
  exact aux _ (mem_compls.mp a)

lemma cut_split (d : Data 8 c) {i : ℕ} {A U : E}
    (hA : A ∈ d.layer i) (hu : U ∈ d.cuts) (sub : A ⊆ U) (lo : 0 < i) (hi : i < 4) :
    (U \ A).card = 4-i ∧ d.R (d.f (U \ A)) = A := by
  obtain ⟨a,r⟩ := d.at_layer hA
  obtain ⟨v,_,_,w⟩ := d.cut_data
  have b := (mem_powersetCard.mp (v hu)).2
  have size : (U \ A).card = 4-i := by rw [card_sdiff_of_subset sub,b,a]
  have hn := card_pos.mp (show 0 < (U \ A).card by omega)
  have t := d.tri A (U \ A) (card_pos.mp (by omega)) hn disjoint_sdiff_self_right
    (by rw [union_sdiff_of_subset sub]; exact lt_univ (by omega))
  rw [union_sdiff_of_subset sub] at t
  have small := d.least _ hn (lt_univ (by omega))
  have big := w U hu
  refine ⟨size,?_⟩
  rcases t with h|h|h
  · rw [← h,r]
  · rw [h,r] at big; omega
  rw [h] at big; omega

lemma cut_charge (d : Data 8 c) {i : ℕ} (lo : 0 < i) (hi : i < 4) (L : Family)
    (hl : ∀ Y : E, Y.card = 4-i → (d.R (d.f Y)).card = i → d.R (d.f Y) ≠ Y → Y ∈ L) :
    budget d.cuts (d.layer i) ≤ L.card := by
  let D := (d.layer i ×ˢ d.cuts).filter fun z => z.1 ⊆ z.2
  let g := fun z : E × E => z.2 \ z.1
  let read := fun Y : E => (d.R (d.f Y),d.R (d.f Y) ∪ Y)
  have aux (z) (h : z ∈ D) : g z ∈ L ∧ read (g z) = z := by
    rcases z with ⟨A,U⟩
    obtain ⟨m,sub⟩ := mem_filter.mp h
    obtain ⟨a,u⟩ := mem_product.mp m
    obtain ⟨s,r⟩ := d.cut_split a u sub lo hi
    change (U \ A) ∈ L ∧ read (U \ A) = (A,U)
    refine ⟨hl _ s (by rw [r,(d.at_layer a).1]) ?_,?_⟩
    · rw [r]
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by rw [(d.at_layer a).1];exact lo)
      intro eq
      exact (mem_sdiff.mp (eq ▸ hx : x ∈ U \ A)).2 hx
    unfold read
    rw [r,union_sdiff_of_subset sub]
  have e : D.card = budget d.cuts (d.layer i) := by
    simp only [D,budget,hits,card_filter,sum_product]
  rw [← e]
  apply card_le_card_of_injOn g (fun z h => (aux z h).1)
  intro x hx y hy eq
  exact (aux _ hx).2.symm.trans ((congrArg read eq).trans (aux _ hy).2)

lemma single_charge (d : Data 8 c) : (d.layer 1).card * (d.layer 4).card ≤ 56 := by
  obtain ⟨_,fl,_,_⟩ := d.cut_data
  have lower (A) (ha : A ∈ d.layer 1) : (d.layer 4).card ≤ hits d.cuts A := by
    obtain ⟨x,rfl⟩ := card_eq_one.mp (d.at_layer ha).1
    let g (T : E) := if x ∈ T then T else Tᶜ
    unfold hits
    apply card_le_card_of_injOn g
    · intro T h
      have ht : T ∈ d.cuts := mem_union_left _ h
      unfold g
      by_cases a : x ∈ T
      · rw [if_pos a]
        exact mem_filter.mpr ⟨ht,singleton_subset_iff.mpr a⟩
      rw [if_neg a]
      exact mem_filter.mpr ⟨fl T ht,singleton_subset_iff.mpr (mem_compl.mpr a)⟩
    have recov (T) (h : T ∈ d.layer 4) : d.R (d.f (g T)) = T := by
      unfold g
      split <;> simp only [d.flip,(d.at_layer h).2]
    intro U h V k eq
    exact (recov U h).symm.trans ((congrArg (d.R ∘ d.f) eq).trans (recov V k))
  have m := sum_le_sum lower
  rw [sum_const,nsmul_eq_mul] at m
  have b := d.cut_charge (by decide : 0 < 1) (by decide) (allsets 8 3)
    (fun _ e _ _ => mem_powersetCard.mpr ⟨subset_univ _,e⟩)
  have eq : (allsets 8 3).card = 56 := by simp [allsets] <;> decide
  exact m.trans (b.trans eq.le)

lemma pair_charge (d : Data 8 c) :
    budget d.cuts (d.layer 2) + (d.layer 2).card + shadowMin (d.layer 3).card ≤ 28 := by
  let X := ∂ (d.layer 3)
  let P := d.layer 2
  have ts : (d.layer 3 : Set E).Sized 3 := fun _ h => (d.at_layer h).1
  have no (A : E) (a : A.card = 2) (r : (d.R (d.f A)).card = 2) : A ∉ X := by
    intro h
    obtain ⟨T,t,s,_⟩ := mem_shadow_iff_exists_sdiff.mp h
    obtain ⟨b,e⟩ := d.at_layer t
    exact d.no_inside a r.ge b (by rw [e,b]) s
  have dis : Disjoint P X := disjoint_left.mpr fun A h =>
    no A (d.at_layer h).1 (by rw [(d.at_layer h).2,(d.at_layer h).1])
  have sub : P ∪ X ⊆ allsets 8 2 := by
    intro A h
    rcases mem_union.mp h with a|a
    · exact d.member_layer 2 a
    exact mem_powersetCard.mpr ⟨subset_univ _,ts.shadow a⟩
  have b := d.cut_charge (by decide : 0 < 2) (by decide) (allsets 8 2 \ (P ∪ X)) (by
    intro Y y r n
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,y⟩,?_⟩
    intro h
    rcases mem_union.mp h with a|a
    · exact n (d.at_layer a).2
    exact no Y y r a)
  have e := card_sdiff_add_card_eq_card sub
  rw [card_union_of_disjoint dis,all_size,show Nat.choose 8 2 = 28 by decide] at e
  have v : shadowMin (d.layer 3).card ≤ X.card := triple_shadow _ ts
  change _ + P.card + _ ≤ _
  omega

lemma high_budget (d : Data 8 c) :
    5*(d.layer 3).card + 3*(d.layer 4).card ≤ 105 := by
  let T := d.layer 3
  let J := d.layer 4
  have ct (A) (h : A ∈ T) := (d.at_layer h).1
  have cj (A) (h : A ∈ J) := (d.at_layer h).1
  have cross (A) (h : A ∈ T) (U) (u : U ∈ d.cuts) : ¬ A ⊆ U := by
    intro sub
    obtain ⟨s,e⟩ := d.cut_split h u sub (by decide) (by decide)
    have lo := d.least (U \ A) (card_pos.mp (by omega)) (lt_univ (by omega))
    rw [e,ct A h] at lo
    omega
  have dis : Disjoint T J := disjoint_left.mpr fun A a b => by
    have := ct A a
    have := cj A b
    omega
  have avoid (A) (a : A ∈ T) (B) (b : B ∈ J) : ¬ Disjoint A B := fun e =>
    cross A a Bᶜ (d.cut_data.2.1 _ (mem_union_left _ b)) (subset_compl_iff_disjoint_right.mpr e)
  have inter : ((T ∪ J : Family) : Set E).Intersecting := by
    intro A a B b
    rcases mem_union.mp a with a|a <;> rcases mem_union.mp b with b|b
    · exact d.inter 3 (by decide) (by decide) (by decide) a b
    · exact avoid A a B b
    · exact fun h => avoid B b A a h.symm
    exact d.inter 4 (by decide) (by decide) (by decide) a b
  have anti : IsAntichain (· ⊆ ·) ((T ∪ J : Family) : Set E) := by
    intro A a B b ne sub
    rcases mem_union.mp a with a|a <;> rcases mem_union.mp b with b|b
    · exact ne (eq_of_subset_of_card_le sub ((ct B b).trans (ct A a).symm).le)
    · exact cross A a B (mem_union_left _ b) sub
    · exact ne (eq_of_subset_of_card_le sub ((ct B b).le.trans (by rw [cj A a];decide)))
    exact ne (eq_of_subset_of_card_le sub ((cj B b).trans (cj A a).symm).le)
  have e : (T ∪ J).filter (fun A => A.card = 4) = J := by
    ext A
    constructor
    · intro h
      obtain ⟨m,c⟩ := mem_filter.mp h
      exact (mem_union.mp m).resolve_left (fun a => by have h := ct A a; omega)
    exact fun h => mem_filter.mpr ⟨mem_union_right _ h,cj A h⟩
  have b := anti_ramsey_partition_intersecting_gap (by decide : 2 ≤ 4) (by decide)
    (T ∪ J) inter anti (fun A a => (mem_union.mp a).elim
      (fun h => (ct A h).le.trans (by decide)) (fun h => (cj A h).le))
  rw [e,card_union_of_disjoint dis,show Nat.choose (8-1) (8-4) = 35 by decide] at b
  change 5*T.card + 3*J.card ≤ _
  omega

end ARSmall.Data

namespace ARSmall.Eight
open Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
lemma table : ∀ i : Fin 9, ∀ j : Fin 29, ∀ k : Fin 36,
    let s := i.val
    let p := j.val
    let q := k.val
    let t := 38-s-p-q
    let z := shadowMin t
    1 ≤ s → p ≤ (9-s).choose 2 → s*q ≤ 56 → 5*t+3*q ≤ 105 → p+z ≤ 28 →
    2*(3*q*p-7*(28-p-z))^2 ≤ 3*min (q*(q+7)) ((35-q)*(42-q))*p*(28-p) → False := by
  intro i
  fin_cases i <;> decide +kernel

lemma combine {s p t q b : ℕ} (sl : 1 ≤ s) (su : s ≤ 8) (sp : p ≤ (9-s).choose 2)
    (sq : s*q ≤ 56) (hi : 5*t+3*q ≤ 105) (pa : b+p+shadowMin t ≤ 28)
    (var : 2*(3*q*p-7*b)^2 ≤ 3*min (q*(q+7)) ((35-q)*(42-q))*p*(28-p)) :
    s+p+t+q ≤ 37 := by
  by_contra! h
  let x := 38-s-p-q
  have d : x ≤ t := by unfold x; omega
  have le : shadowMin x ≤ shadowMin t := by unfold shadowMin; omega
  have weak : 3*q*p-7*(28-p-shadowMin x) ≤ 3*q*p-7*b := by omega
  have one : 5*x+3*q ≤ 105 := by omega
  have two : p+shadowMin x ≤ 28 := by omega
  exact table ⟨s,by omega⟩ ⟨p,by omega⟩ ⟨q,by omega⟩ sl sp sq one two
    ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left weak 2)).trans var)

lemma bound {c : ℕ} (d : Data 8 c) : c ≤ 37 := by
  let M := d.layer 1 ∪ d.layer 2 ∪ d.layer 3 ∪ d.layer 4
  have h : (univ : Finset (Fin c)) ⊆ M.image d.f := by
    intro i _
    obtain ⟨a,b,e⟩ := d.rank i
    have positive := card_pos.mpr a
    have f (j : ℕ) (hj : (d.R i).card = j) : d.R i ∈ d.layer j :=
      mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
    refine mem_image.mpr ⟨d.R i,?_,e⟩
    rcases (show (d.R i).card = 1 ∨ (d.R i).card = 2 ∨ (d.R i).card = 3 ∨
      (d.R i).card = 4 by omega) with x|x|x|x
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (f 1 x)))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (f 2 x)))
    · exact mem_union_left _ (mem_union_right _ (f 3 x))
    exact mem_union_right _ (f 4 x)
  have count := (card_le_card h).trans card_image_le
  rw [card_univ,Fintype.card_fin] at count
  have u : M.card ≤ (d.layer 1).card+(d.layer 2).card+(d.layer 3).card+(d.layer 4).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)
  obtain ⟨sub,fl,e,_⟩ := d.cut_data
  exact (count.trans u).trans (combine d.singles.1 d.singles.2 d.pairs_singletons
    d.single_charge d.high_budget d.pair_charge (two_scores sub fl e (d.member_layer 2)))

end ARSmall.Eight

theorem anti_ramsey_partition_sharp_eight :
    anti_ramsey_partition_number 8 ≤
      (8 - 1).choose ((8 + 1) / 2) + rainbow_zero_sum_free_number ((8 + 1) / 2) := by
  have h := ARSmall.reduce (by decide : 5 ≤ 8) 37 ARSmall.Eight.bound
  have lo := ARSmall.two_colours
  change anti_ramsey_partition_number 8 ≤ 35 + rainbow_zero_sum_free_number 4
  omega
