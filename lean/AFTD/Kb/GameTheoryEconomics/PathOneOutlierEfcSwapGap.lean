import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PathSubmodularEfcEnvyFreeableLower
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.IsConnectedAllocation
import AFTD.Kb.GameTheoryEconomics.AllocationIsEfc
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsSubmodular
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# path_one_outlier_efc_swap_gap

Topic: fair_division   Node: 5be5acd65ce2

Provenance: original. Related work: OP-4563, connected variant. Sharpens path_submodular_efc_envy_freeable_lower to two types with equal grand totals and a single improving swap. Compare arXiv:2209.01348 on connected EF1 without subsidies. Experiments 84130, 84137 and 84140.

For n at least three and positive deletion budget k with m greater than nk, choose any one exceptional agent. There are normalized monotone submodular valuations on m goods, all worth twelve on the full set, identical for all ordinary agents and different for the exceptional one. Every connected EFk allocation fails envy-freeability and the exceptional agent can swap bundles with an ordinary agent to raise their combined value by exactly one.
-/

set_option maxHeartbeats 1700000
namespace TwoRows
open Finset PathBudget
variable {n m k : ℕ} (b c d : Fin m)

noncomputable def many (S : Goods m) : ℝ :=
  cover 6 (Iic c) S + cover 1 (Icc b c) S + cover 5 {d} S

noncomputable def lone (S : Goods m) : ℝ :=
  cover 2 (Iic b) S + cover 2 {b} S + cover 3 {c} S + cover 5 (Ici c) S

lemma hitsOne (S : Goods m) (x : Fin m) : hits S {x} ↔ x ∈ S := by simp [hits]

lemma full (bc : b ≤ c) : many b c d univ = 12 ∧ lone b c univ = 12 := by
  have a : hits univ (Icc b c) := ⟨b,mem_univ _,mem_Icc.mpr ⟨le_rfl,bc⟩⟩
  have e (x : Fin m) : hits univ (Iic x) := ⟨x,mem_univ _,mem_Iic.mpr le_rfl⟩
  have f : hits univ (Ici c) := ⟨c,mem_univ _,mem_Ici.mpr le_rfl⟩
  norm_num [many,lone,cover,a,e,f,hitsOne]

lemma bigBlock {A : Fin m → Fin n} {v : Fin n → Goods m → ℝ}
    (ef : allocation_is_efc k v A) (i : Fin n) (U : Goods m) (J : Finset (Fin n))
    (h : ∀ x ∈ U, A x ∈ J) (size : J.card*k < U.card)
    (w : ℝ) (low : ∀ S, hits S U → w ≤ v i S) : w ≤ v i (allocation_bundle A i) := by
  classical
  choose R sub small ok using ef i
  by_contra! weak
  have all : U ⊆ J.biUnion R := by
    intro x hx
    refine mem_biUnion.mpr ⟨A x,h x hx,?_⟩
    by_contra out
    exact weak.not_ge ((low (allocation_bundle A (A x) \ R (A x)) ⟨x,mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,out⟩,hx⟩).trans (ok _))
  exact size.not_ge (calc
    _ ≤ (J.biUnion R).card := card_le_card all
    _ ≤ ∑ j ∈ J, (R j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ J, k := sum_le_sum fun j _ => small j
    _ = J.card*k := by rw [sum_const,smul_eq_mul])

lemma between {A : Fin m → Fin n} (con : is_connected_allocation A)
    {x y z : Fin m} (eq : A x = A y) (xz : x ≤ z) (zy : z ≤ y) : A z = A y :=
  (mem_filter.mp (con _ x (mem_filter.mpr ⟨mem_univ _,eq⟩)
    y (mem_filter.mpr ⟨mem_univ _,rfl⟩) z xz zy)).2

lemma bound (bc : b < c) (cd : c < d) (last : ∀ x, x ≤ d)
    (s₁ : (n-1)*k < (Iic c).card) (s₂ : k < (Icc b c).card) (s₃ : k < (Ici c).card)
    (hn : 3 ≤ n) (A : Fin m → Fin n) (con : is_connected_allocation A)
    (v : Fin n → Goods m → ℝ) (z : Fin n)
    (hz : v z = lone b c) (reg : ∀ i, i ≠ z → v i = many b c d)
    (ef : allocation_is_efc k v A) :
    ∃ j, j ≠ z ∧ v z (allocation_bundle A z) + v j (allocation_bundle A j) + 1 =
      v z (allocation_bundle A j) + v j (allocation_bundle A z) := by
  classical
  let B := allocation_bundle A
  have one (i x) : hits (B i) {x} ↔ A x = i := by simp [hitsOne,B,allocation_bundle]
  have touch (x : Fin m) : x ∈ B (A x) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have mid (x : Fin m) (hx : b ≤ x) (hy : x ≤ c) : hits (B (A x)) (Icc b c) :=
    ⟨x,touch x,mem_Icc.mpr ⟨hx,hy⟩⟩
  have early (x y : Fin m) (h : x ≤ y) : hits (B (A x)) (Iic y) :=
    ⟨x,touch x,mem_Iic.mpr h⟩
  have post (x : Fin m) (h : c ≤ x) : hits (B (A x)) (Ici c) :=
    ⟨x,touch x,mem_Ici.mpr h⟩
  have noleft (e : A b ≠ A c) : ¬ hits (B (A c)) (Iic b) := by
    rintro ⟨x,hx,l⟩
    exact e (between con ((mem_filter.mp hx).2) (mem_Iic.mp l) bc.le)
  have noright (e : A c ≠ A d) : ¬ hits (B (A d)) (Iic c) := by
    rintro ⟨x,hx,l⟩
    exact e (between con ((mem_filter.mp hx).2) (mem_Iic.mp l) cd.le)
  have diff : A b ≠ A c := by
    intro eq
    have ex : ∃ i, i ≠ z ∧ i ≠ A c := by
      by_contra! h
      have a : (univ : Finset (Fin n)) ⊆ {z,A c} := by
        intro x _
        by_cases e : x = z
        · simp [e]
        simp [h x e]
      have p := card_le_card a
      have r := card_insert_le z ({A c} : Finset (Fin n))
      rw [card_univ,Fintype.card_fin] at p
      rw [card_singleton] at r
      omega
    obtain ⟨i,iz,ic⟩ := ex
    have hi : 7 ≤ v i (B i) := by
      apply bigBlock ef i (Icc b c) {A c} _ _ 7
      · intro S hs
        obtain ⟨x,hx,le⟩ := hs
        have f : hits S (Iic c) := ⟨x,hx,mem_Iic.mpr (mem_Icc.mp le).2⟩
        have g : hits S (Icc b c) := ⟨x,hx,le⟩
        rw [reg i iz]
        simp only [many,cover,if_pos f,if_pos g]
        split <;> norm_num
      · intro x hx
        exact mem_singleton.mpr (between con eq (mem_Icc.mp hx).1 (mem_Icc.mp hx).2)
      · simpa using s₂
    have e : ¬ hits (B i) (Icc b c) := by
      rintro ⟨x,hx,l⟩
      exact ic ((mem_filter.mp hx).2.symm.trans (between con eq (mem_Icc.mp l).1 (mem_Icc.mp l).2))
    have dis : hits (B i) (Iic c) → ¬ hits (B i) {d} := by
      rintro ⟨x,hx,le⟩ hd
      have ed := (one i d).mp hd
      have ec := between con ((mem_filter.mp hx).2.trans ed.symm) (mem_Iic.mp le) cd.le
      exact ic (ec.trans ed).symm
    rw [reg i iz] at hi
    by_cases h : hits (B i) (Iic c)
    · norm_num [many,cover,e,h,dis h] at hi
    simp only [many,cover,if_neg e,if_neg h] at hi
    split at hi <;> norm_num at hi
  by_cases eq : A c = A d
  · have hi : 5 ≤ v z (B z) := by
      apply bigBlock ef z (Ici c) {A d} _ _ 5
      · intro S hs
        rw [hz]
        simp only [lone,cover,if_pos hs]
        split_ifs <;> norm_num
      · intro x hx
        exact mem_singleton.mpr (between con eq (mem_Ici.mp hx) (last x))
      · simpa using s₃
    have own : A c = z := by
      by_contra h
      have no : ¬ hits (B z) (Ici c) := by
        rintro ⟨x,hx,l⟩
        exact h (eq.trans ((between con eq (mem_Ici.mp l) (last x)).symm.trans (mem_filter.mp hx).2))
      rw [hz] at hi
      simp only [lone,cover,if_neg no,one,if_neg h] at hi
      split_ifs at hi <;> norm_num at hi
    have no : ¬ hits (B (A b)) (Ici c) := by
      rintro ⟨x,hx,l⟩
      exact diff (((mem_filter.mp hx).2.symm.trans (between con eq (mem_Ici.mp l) (last x))).trans eq.symm)
    have bn : A b ≠ z := own ▸ diff
    have db : A d ≠ A b := by rw [← eq]; exact diff.symm
    refine ⟨A b,bn,?_⟩
    change v z (B z) + v (A b) (B (A b)) + 1 = v z (B (A b)) + v (A b) (B z)
    rw [reg _ bn,hz,← own]
    norm_num [many,lone,cover,one,diff,diff.symm,db,eq.symm,noleft diff,no,
      early b b le_rfl,early b c bc.le,early c c le_rfl,post c le_rfl,
      mid b le_rfl bc.le,mid c bc.le le_rfl]
  have own : A d = z := by
    by_contra h
    have hi : 6 ≤ v (A d) (B (A d)) := by
      apply bigBlock ef (A d) (Iic c) (univ.erase (A d)) _ _ 6
      · intro S hs
        rw [reg _ h]
        simp only [many,cover,if_pos hs]
        split_ifs <;> norm_num
      · intro x hx
        apply mem_erase.mpr
        exact ⟨fun p => eq (between con p (mem_Iic.mp hx) cd.le),mem_univ _⟩
      · simpa [card_erase_of_mem] using s₁
    have no : ¬ hits (B (A d)) (Icc b c) := by
      rintro ⟨x,hx,l⟩
      exact noright eq ⟨x,hx,mem_Iic.mpr (mem_Icc.mp l).2⟩
    rw [reg _ h] at hi
    norm_num [many,cover,noright eq,no,one] at hi
  have n₁ : ¬ hits (B (A d)) (Icc b c) := by
    rintro ⟨x,hx,l⟩
    exact noright eq ⟨x,hx,mem_Iic.mpr (mem_Icc.mp l).2⟩
  have n₂ : ¬ hits (B (A d)) (Iic b) := by
    rintro ⟨x,hx,l⟩
    exact noright eq ⟨x,hx,mem_Iic.mpr ((mem_Iic.mp l).trans bc.le)⟩
  have bd : A b ≠ A d := fun h => eq (between con h bc.le cd.le)
  have cn : A c ≠ z := own ▸ eq
  refine ⟨A c,cn,?_⟩
  change v z (B z) + v (A c) (B (A c)) + 1 = v z (B (A c)) + v (A c) (B z)
  rw [reg _ cn,hz,← own]
  norm_num [many,lone,cover,one,diff,bd,eq,Ne.symm eq,noleft diff,noright eq,n₁,n₂,
    early c c le_rfl,post c le_rfl,post d cd.le,mid c bc.le le_rfl]

end TwoRows

open TwoRows PathBudget Finset

theorem path_one_outlier_efc_swap_gap {n m k : ℕ} (hn : 3 ≤ n)
    (hk : 0 < k) (hm : n*k < m) (z : Fin n) :
    ∃ v : Fin n → Finset (Fin m) → ℝ,
      (∀ i, v i ∅ = 0 ∧ v i univ = 12 ∧ is_monotone_valuation (v i) ∧ is_submodular (v i)) ∧
      (∀ i j, i ≠ z → j ≠ z → v i = v j) ∧
      (∀ i, i ≠ z → v i ≠ v z) ∧
      ∀ A : Fin m → Fin n, is_connected_allocation A → allocation_is_efc k v A →
        ¬ allocation_is_envy_freeable v A ∧ ∃ j, j ≠ z ∧
          v z (allocation_bundle A z) + v j (allocation_bundle A j) + 1 =
          v z (allocation_bundle A j) + v j (allocation_bundle A z) := by
  classical
  have size := (Nat.mul_le_mul_right k hn).trans_lt hm
  let b : Fin m := ⟨m-1-2*k,by omega⟩
  let c : Fin m := ⟨m-1-k,by omega⟩
  let d : Fin m := ⟨m-1,by omega⟩
  have bc : b < c := by simp only [Fin.lt_def,b,c]; omega
  have cd : c < d := by simp only [Fin.lt_def,c,d]; omega
  let v := fun i : Fin n => if i = z then lone b c else many b c d
  have hz : v z = lone b c := if_pos rfl
  have reg (i) (ne : i ≠ z) : v i = many b c d := if_neg ne
  obtain ⟨mf,lf⟩ := TwoRows.full b c d bc.le
  refine ⟨v,?_,fun i j ni nj => (reg i ni).trans (reg j nj).symm,?_,?_⟩
  · intro i
    have g : Good (v i) ∧ v i univ = 12 := by
      by_cases ne : i = z
      · rw [ne,hz]
        exact ⟨(((cover_good _ _).add (cover_good _ _)).add (cover_good _ _)).add (cover_good _ _),lf⟩
      rw [reg _ ne]
      exact ⟨((cover_good _ _).add (cover_good _ _)).add (cover_good _ _),mf⟩
    exact ⟨g.1.1,g.2,g.1.2⟩
  · intro i ni e
    rw [reg _ ni,hz] at e
    have p := congrFun e {b}
    norm_num [many,lone,cover,hits,bc.ne,bc.le,bc.not_ge,(bc.trans cd).ne] at p
  intro A h ef
  obtain ⟨j,ne,swap⟩ := TwoRows.bound b c d bc cd (fun x => by simp only [Fin.le_def,d]; omega)
    (k:=k) (by rw [Fin.card_Iic,Nat.sub_mul]; simp only [c,one_mul]; omega)
    (by rw [Fin.card_Icc]; simp only [b,c]; omega)
    (by rw [Fin.card_Ici]; simp only [c]; omega) hn A h v z hz reg ef
  refine ⟨?_,j,ne,swap⟩
  rintro ⟨p,_,paid⟩
  linarith only [paid z j,paid j z,swap]
