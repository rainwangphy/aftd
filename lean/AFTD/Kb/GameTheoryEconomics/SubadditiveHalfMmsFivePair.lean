import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsFourSparePacking
import AFTD.Kb.GameTheoryEconomics.MmsFourMixedCutPacking
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# subadditive_half_mms_five_pair

Topic: fair_division   Node: 874d247856dc

Provenance: original. Related work: OP-4106, IN-2838, session 1 of subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. See state/campaigns/subadditive_half_mms_five/relaxed.md. Extends the four-agent mixed result by a sufficient condition for five agents with the ordinary benchmark.

Let m be any natural number and let five normalized monotone subadditive real valuations on subsets of the m goods be given, with normalization meaning zero on the empty set. Suppose some agent values a subset of at most two goods at least half as much as that agent’s five-way maximin share. There exists a complete allocation of all m goods to the five agents giving each at least half their respective five-way maximin share.
-/

namespace MmsPairVal
open Finset

theorem partitionCut {m : ℕ} (v : Finset (Fin m) → ℝ)
    (sub : ∀ S T, v (S ∪ T) ≤ v S + v T) :
    ∃ P : Fin m → Fin 5, ∀ j S,
      (1/2 : ℝ) * maximin_share v 5 ≤ v (bundle_of P j ∩ S) ∨
      (1/2 : ℝ) * maximin_share v 5 ≤ v (bundle_of P j \ S) := by
  classical
  obtain ⟨P,hP⟩ := exists_eq_ciSup_of_finite
    (f := fun Q : Fin m → Fin 5 => ⨅ j, v (bundle_of Q j))
  refine ⟨P,fun j S => ?_⟩
  have low : maximin_share v 5 ≤ v (bundle_of P j) := by
    rw [maximin_share,← hP]
    exact ciInf_le (Finite.bddBelow_range _) j
  have split := sub (bundle_of P j ∩ S) (bundle_of P j \ S)
  have eq : (bundle_of P j ∩ S) ∪ (bundle_of P j \ S) = bundle_of P j := by
    ext z
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  rw [eq] at split
  by_contra! no
  linarith

theorem prepend {α : Type} {n : ℕ} {X : Fin n → Finset α} {Y : Finset α}
    (h : Pairwise fun i j => Disjoint (X i) (X j)) (d : ∀ i, Disjoint (X i) Y) :
    let F : Fin (n+1) → Finset α := Fin.cons Y X
    Pairwise fun i j => Disjoint (F i) (F j) := by
  intro F i j ne
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (ne rfl).elim
  · rename_i j
    simpa [F] using (d j).symm
  · rename_i i
    simpa [F] using d i
  · rename_i i j
    simpa [F] using h (show i ≠ j from fun e => ne (congrArg Fin.succ e))

end MmsPairVal

open Finset

theorem subadditive_half_mms_five_pair (m : ℕ) (v : Fin 5 → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (hpair : ∃ (i : Fin 5) (T : Finset (Fin m)), T.card ≤ 2 ∧
      (1/2 : ℝ) * maximin_share (v i) 5 ≤ v i T) :
    ∃ σ : Fin m → Fin 5, ∀ i, (1/2 : ℝ) * maximin_share (v i) 5 ≤ v i (bundle_of σ i) := by
  classical
  let H (i : Fin 5) (S : Finset (Fin m)) := (1/2 : ℝ) * maximin_share (v i) 5 ≤ v i S
  -- Minimality is taken over all agents, so it applies to the pieces of T
  -- seen by each of the other agents.
  let pool := (univ : Finset (Finset (Fin m))).filter (fun S => ∃ i, H i S)
  have enter (i S) (w : H i S) : S ∈ pool := mem_filter.mpr ⟨mem_univ _,i,w⟩
  obtain ⟨a,U,cU,wU⟩ := hpair
  obtain ⟨T,hT,mn⟩ := exists_min_image pool Finset.card ⟨U,enter a U wU⟩
  obtain ⟨i,wi⟩ := (mem_filter.mp hT).2
  have size : T.card ≤ 2 := (mn U (enter a U wU)).trans cU
  have minimal (j S) (w : H j S) : T.card ≤ S.card := mn S (enter j S w)
  choose P cut using fun j => MmsPairVal.partitionCut (v j) (hv j).2.2
  let D (j k : Fin 5) := bundle_of (P j) k
  have dd (j) : Pairwise fun p q => Disjoint (D j p) (D j q) := by
    intro p q pq
    exact disjoint_left.mpr fun _ x y => pq
      ((mem_filter.mp x).2.symm.trans (mem_filter.mp y).2)
  let marked (j : Fin 5) := T.image (P j)
  let R (j : Fin 5) (S : Finset (Fin m)) := H j S ∧ Disjoint S T
  have clean (j k) (hk : k ∉ marked j) : Disjoint (D j k) T :=
    disjoint_left.mpr fun t ht hx => hk (mem_image.mpr ⟨t,hx,(mem_filter.mp ht).2⟩)
  have untouched (j : Fin 5) (n : ℕ) (bound : (marked j).card + n ≤ 5) :
      ∃ f : Fin n → Fin 5, (∀ k, f k ∉ marked j) ∧
        (Pairwise fun p q => Disjoint (D j (f p)) (D j (f q))) ∧
        ∀ k S, R j (D j (f k) ∩ S) ∨ R j (D j (f k) \ S) := by
    have enough : n ≤ (univ \ marked j).card := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      omega
    obtain ⟨J,sub,count⟩ := exists_subset_card_eq enough
    let f := J.orderEmbOfFin count
    have safe (k : Fin n) : f k ∉ marked j :=
      (mem_sdiff.mp (sub (J.orderEmbOfFin_mem count k))).2
    refine ⟨f,safe,fun _ _ ne => dd j (f.injective.ne ne),?_⟩
    intro k S
    have off := clean j (f k) (safe k)
    rcases cut j (f k) S with w | w
    · exact Or.inl ⟨w,off.mono_left inter_subset_left⟩
    exact Or.inr ⟨w,off.mono_left sdiff_subset⟩
  -- A second marked class witnesses that the first class contains only
  -- a proper subset of T. Its winning side must therefore be outside T.
  have spare (j : Fin 5) {p q : Fin 5} (pq : p ≠ q) (hq : q ∈ marked j) :
      R j (D j p \ T) := by
    refine ⟨(cut j p T).resolve_left ?_,sdiff_disjoint⟩
    intro win
    have eq : D j p ∩ T = T := eq_of_subset_of_card_le inter_subset_right (minimal j _ win)
    obtain ⟨z,hz,ez⟩ := mem_image.mp hq
    have hz' : z ∈ D j p ∩ T := by rw [eq]; exact hz
    exact pq ((mem_filter.mp (mem_inter.mp hz').1).2.symm.trans ez)
  have bound (j : Fin 5) : (marked j).card + 3 ≤ 5 := by
    have le : (marked j).card ≤ T.card := card_image_le
    omega
  choose f safe dis cuts using fun j => untouched j 3 (bound j)
  let e := Equiv.swap (0 : Fin 5) i
  let role (k : Fin 4) := e k.succ
  let j := role 0
  let W (k : Fin 3) := R (role k.succ)
  let C (k l : Fin 3) := D (role k.succ) (f (role k.succ) l)
  have blocks : mms_cut_blocks W C := fun k => ⟨dis (role k.succ),cuts (role k.succ)⟩
  have four : ∃ (X : Fin 3 → Finset (Fin m)) (Y : Finset (Fin m)),
      (∀ k, W k (X k)) ∧ R j Y ∧ Pairwise (fun k l => Disjoint (X k) (X l)) ∧
        ∀ k, Disjoint (X k) Y := by
    by_cases low : (marked j).card ≤ 1
    · obtain ⟨g,_,dg,cg⟩ := untouched j 4 (by omega)
      exact mms_four_mixed_cut_packing (R := R j) (D := fun k => D j (g k)) blocks dg cg
    obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp (lt_of_not_ge low)
    refine mms_four_spare_packing (R := R j) (D := fun k => D j (f j k))
      blocks (dis j) (cuts j) (spare j pq hq) (spare j pq.symm hp)
      (Disjoint.mono sdiff_subset sdiff_subset (dd j pq)) ?_ ?_
    · exact fun k => Disjoint.mono_left sdiff_subset
        (dd j (show p ≠ f j k from fun eq => safe j k (eq ▸ hp)))
    exact fun k => Disjoint.mono_left sdiff_subset
      (dd j (show q ≠ f j k from fun eq => safe j k (eq ▸ hq)))
  obtain ⟨X,Y,x,y,d,off⟩ := four
  let L : Fin 4 → Finset (Fin m) := Fin.cons Y X
  have good (k : Fin 4) : R (role k) (L k) := by
    cases k using Fin.cases with
    | zero => exact y
    | succ k => simpa [L,W] using x k
  have dl : Pairwise fun k l => Disjoint (L k) (L l) := MmsPairVal.prepend d off
  let F : Fin 5 → Finset (Fin m) := Fin.cons T L
  have ok (k : Fin 5) : H (e k) (F k) := by
    cases k using Fin.cases with
    | zero => simpa [F,e] using wi
    | succ k => simpa [F,role] using (good k).1
  have df : Pairwise fun k l => Disjoint (F k) (F l) :=
    MmsPairVal.prepend dl (fun k => (good k).2)
  have alloc (z : Fin m) : ∃ b : Fin 5, ∀ k, z ∈ F k → b = e k := by
    by_cases hz : ∃ k, z ∈ F k
    · obtain ⟨k,hk⟩ := hz
      refine ⟨e k,fun l hl => congrArg e ?_⟩
      exact Classical.byContradiction fun ne => disjoint_left.mp (df ne) hk hl
    exact ⟨0,fun k hk => (hz ⟨k,hk⟩).elim⟩
  choose σ hσ using alloc
  refine ⟨σ,fun r => ?_⟩
  obtain ⟨k,rfl⟩ := e.surjective r
  exact (ok k).trans ((hv (e k)).2.1.2 _ _ (fun z hz =>
    mem_filter.mpr ⟨mem_univ _,hσ z k hz⟩))
