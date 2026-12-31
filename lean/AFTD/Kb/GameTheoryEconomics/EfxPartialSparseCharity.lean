import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxSparesBoundedByUnenviedOutsiders
import AFTD.Kb.GameTheoryEconomics.EfxPartialReplacementBarrier
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.EfxSlotAugment
import AFTD.Kb.GameTheoryEconomics.EfxSlotAccepts
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationEraseOfMem
import AFTD.Kb.Tcs.G

/-!
# efx_partial_sparse_charity

Topic: fair_division   Node: 772df68e9da7

Provenance: original. Related work: OP-7, IN-3602, N40. Compare arXiv:2102.10654 Theorem 4.1 on n−2 and arXiv:1907.04596 §2 on charity. The count uses the simultaneous seatings of the vacancy maximum. The perturbation step follows efx_exists_of_positive_perturbations.

Let n and m be arbitrary natural numbers with n positive. For any function u from Fin n to Fin m to the reals with every entry nonnegative, there exists a function X from Fin n to finite subsets of Fin m such that all three conditions below hold. First the bundles in X are disjoint, meaning is_partial_allocation X. Second, for all distinct agents i and j and for every g in X(j), the additive valuation with weights u(i) of X(j) with g erased is at most the additive valuation with weights u(i) of X(i). Third, either the cardinality k of EfxReach.spare X is zero or n + 2 times k + 2 is at most m. This counts all goods belonging to no bundle. Use the explicit allocation type Fin n → Finset (Fin m) and write the three conditions directly, with additive_valuation and EfxReach.spare. Do not abbreviate them using a helper predicate or a table type.
-/

set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
namespace EfxCharityCount
open Finset EfxReach
variable {n m : ℕ} (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 < u i g)
  (X : Table n m) (e : Fin n)
abbrev V (i : Fin n) := additive_valuation (u i)
abbrev pass (Y : Table n m) :=
  is_partial_allocation Y ∧ (∀ i j, i ≠ j → ∀ g ∈ Y j,
    V u i ((Y j).erase g) ≤ V u i (Y i)) ∧
    ((spare Y).card = 0 ∨ n + 2 * (spare Y).card + 2 ≤ m)

lemma small {T : Finset (Fin m)} (ht : T.card ≤ 1) {g x : Fin m} (ng : g ∉ T)
    (hx : x ∈ insert g T) (i : Fin n) (r : ℝ) (a : V u i T ≤ r) (b : u i g ≤ r) :
    V u i ((insert g T).erase x) ≤ r := by
  by_cases h : x = g
  · subst x;rw [erase_insert ng];exact a
  have mem := (mem_insert.mp hx).resolve_left h
  have eq : T = {x} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr mem) (by simpa using ht)).symm
  subst T
  rw [erase_insert_of_ne (Ne.symm h),erase_singleton]
  simpa [V,additive_valuation] using b

include hu
lemma positive (hn : 0 < n) : ∃ Y : Table n m, pass u Y := by
  classical
  let e : Fin n := ⟨0,hn⟩
  let f : Fin n → ℝ := fun _ => 0
  have nn (i g) := (hu i g).le
  have nonneg (i) (T : Finset (Fin m)) : 0 ≤ V u i T := sum_nonneg fun g _ => nn i g
  by_cases complete : ∃ σ, is_efx_goods u σ ∧ ∀ i, f i ≤ V u i (bundle_of σ i)
  · obtain ⟨σ,hs,_⟩ := complete
    refine ⟨bundle_of σ,?_,hs,Or.inl (card_eq_zero.mpr ?_)⟩
    · intro i j ne
      exact disjoint_left.mpr fun g a b => ne ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
    refine eq_empty_of_forall_notMem fun g h => ?_
    exact (mem_filter.mp h).2 (σ g) (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  let empty : Table n m := fun _ => ∅
  have hd : is_partial_allocation empty := by intro i j _;simp [empty]
  have h0 (i) : efx_slot_accepts u f empty univ i (empty i) := by
    exact ⟨nonneg _ _,fun _ _ _ h => (notMem_empty _ h).elim⟩
  obtain ⟨X,hx,opt,ng,he,⟨p,hp,out⟩,⟨a,ha,acc⟩,rej,low,_,step⟩ :=
    efx_partial_replacement_barrier u nn f e empty hd h0 complete
  let S := group u f X e
  let G := spare X
  let U := univ.filter fun j => j ∉ S ∧ ∀ i, i ≠ e → V u i (X j) ≤ V u i (X i)
  have num : G.card ≤ U.card := efx_spares_bounded_by_unenvied_outsiders u hu f e X hx opt
  obtain ⟨g,hg⟩ := ng
  have fresh := (mem_filter.mp hg).2
  obtain ⟨T,ts,tg,_,⟨w,wo,_⟩,tr⟩ := step g hg
  have lone (i) (hi : i ≠ e) : u i g ≤ V u i (X i) := by
    have le : V u i {g} ≤ V u i G :=
      sum_le_sum_of_subset_of_nonneg (singleton_subset_iff.mpr hg) (fun x _ _ => nn _ _)
    simpa [V,additive_valuation] using le.trans (low i hi).2
  have bigE : 2 ≤ (X e).card := by
    by_contra! h
    have ok : safe u e X (insert g (X e)) := fun i hi _ h' =>
      small u (by omega) (fresh e) h' i _ (low i hi).1 (lone i hi)
    have le : V u a (X e) ≤ V u a (insert g (X e)) :=
      sum_le_sum_of_subset_of_nonneg (subset_insert _ _) (fun x _ _ => nn _ _)
    have lt := (change_vacancy u f e X nn hx opt
      (insert_subset (mem_union_right _ hg) subset_union_left) ok ha
      ⟨acc.1.trans le,fun j hj x h' => (acc.2 j hj x h').trans le⟩).1
    rw [card_insert_of_notMem (fresh e)] at lt
    omega
  have bigU (b) (inU : b ∈ U) : 2 ≤ (X b).card := by
    obtain ⟨bo,bestb⟩ := (mem_filter.mp inU).2
    have ne : b ≠ e := by rintro rfl;exact bo he
    by_contra! h
    let Y := Function.update X b (insert g (X b))
    have eq : Y b = insert g (X b) := Function.update_self _ _ _
    have same (i) (hi : i ≠ b) : Y i = X i := Function.update_of_ne hi _ _
    have up (i) (hi : i ≠ e) : V u i (X i) ≤ V u i (Y i) := by
      by_cases ib : i = b
      · subst i;rw [eq]
        exact sum_le_sum_of_subset_of_nonneg (subset_insert _ _) (fun x _ _ => nn _ _)
      rw [same _ ib]
    have diag (i) (hi : i ≠ e) : efx_slot_accepts u f Y univ i (Y i) := by
      apply transfer u f Y _ (up i hi)
      apply EfxReach.update u f X b (restrict u f X b (hx.2.1 i hi))
      exact fun x hx' => small u (by omega) (fresh b) hx' i _ (bestb i hi) (lone i hi)
    have all (i) : efx_slot_accepts u f Y univ i (Y (p i)) := by
      by_cases hi : i ∈ S
      · have ne' : p i ≠ b := fun h' => bo ((p.injective (h'.trans (out b bo).symm)) ▸ hi)
        rw [same _ ne']
        apply EfxReach.update u f X b (restrict u f X b (hp i))
        have xb : V u i (X b) ≤ V u i (X (p i)) := by
          by_contra! lt
          exact rej i hi b bo (restrict u f X e (transfer u f X (hp i) lt.le))
        have single : u i g ≤ V u i (X (p i)) := by
          have le : V u i {g} ≤ V u i T :=
            sum_le_sum_of_subset_of_nonneg (singleton_subset_iff.mpr tg) (fun x _ _ => nn _ _)
          have t : V u i T ≤ V u i (X (p i)) := by
            by_contra! lt
            exact tr i hi (restrict u f X e (transfer u f X (hp i) lt.le))
          simpa [V,additive_valuation] using le.trans t
        exact fun x hx' => small u (by omega) (fresh b) hx' i _ xb single
      rw [out i hi]
      exact diag i (by rintro rfl;exact hi he)
    have hy : legal u f e Y := ⟨separate b X hx.1
      (insert_subset (mem_union_right _ hg) subset_union_left),diag,p,all⟩
    have le := (opt Y hy up).1 b ne
    rw [eq] at le
    simp only [additive_valuation,sum_insert (fresh b)] at le
    exact not_lt_of_ge le (lt_add_of_pos_left _ (hu b g))
  have many (i) : 1 ≤ (X i).card := by
    by_cases ie : i = e
    · subst i;omega
    obtain ⟨x,xm⟩ := card_pos.mp (show 0 < (X e).card by omega)
    have pos : 0 < V u i ((X e).erase x) := by
      apply sum_pos (fun y _ => hu i y)
      apply card_pos.mp
      rw [card_erase_of_mem xm];omega
    have gt := pos.trans_le ((hx.2.1 i ie).2 e (mem_univ _) x xm)
    by_contra! lt
    rw [card_eq_zero.mp (show (X i).card = 0 by omega)] at gt
    simp [additive_valuation] at gt
  have extra : ∃ j ∈ S, j ≠ e ∧ 2 ≤ (X j).card := by
    by_contra! no
    let O := univ \ S
    obtain ⟨j,hj,top⟩ := O.exists_max_image (fun b => V u e (X b))
      ⟨w,mem_sdiff.mpr ⟨mem_univ _,wo⟩⟩
    refine rej e he j (mem_sdiff.mp hj).2 ⟨nonneg _ _,fun k hk x hx' => ?_⟩
    by_cases sk : k ∈ S
    · have tiny := no k sk (mem_erase.mp hk).1
      have empty' : (X k).erase x = ∅ := card_eq_zero.mp (by
        rw [card_erase_of_mem hx'];omega)
      rw [empty'];simpa [V,additive_valuation] using nonneg e (X j)
    rw [additive_valuation_erase_of_mem _ _ _ hx']
    exact (sub_le_self _ (nn _ _)).trans (top k (mem_sdiff.mpr ⟨mem_univ _,sk⟩))
  obtain ⟨j,js,je,jbig⟩ := extra
  have ej : e ∉ U := fun h => (mem_filter.mp h).2.1 he
  have jn : j ∉ insert e U := fun h => (mem_insert.mp h).elim je
    (fun h' => (mem_filter.mp h').2.1 js)
  let A := insert j (insert e U)
  have ca : A.card = U.card + 1 + 1 := by
    unfold A;rw [card_insert_of_notMem jn,card_insert_of_notMem ej]
  have more (i : Fin n) (_ : i ∈ univ) :
      1 + (if i ∈ A then 1 else 0) ≤ (X i).card := by
    split_ifs with hi
    · rcases mem_insert.mp hi with rfl|h
      · exact jbig
      rcases mem_insert.mp h with rfl|h'
      · exact bigE
      exact bigU _ h'
    exact many i
  have count := sum_le_sum more
  rw [sum_add_distrib,← sum_filter] at count
  have eq : univ.filter (fun i => i ∈ A) = A := by ext;simp
  rw [eq] at count
  simp only [sum_const,smul_eq_mul,mul_one,card_univ,Fintype.card_fin] at count
  have total : (∑ i, (X i).card) + G.card ≤ m := by
    have dis : Disjoint (univ.biUnion X) G := by
      apply disjoint_left.mpr
      intro t ht h
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
      exact (mem_filter.mp h).2 i hi
    have h := card_le_univ ((univ.biUnion X) ∪ G)
    rw [card_union_of_disjoint dis,card_biUnion (by exact fun i _ j _ ne => hx.1 i j ne),
      Fintype.card_fin] at h
    exact h
  let Y := fun i => X (p i)
  have same : spare Y = G := by
    ext t
    simp only [G,spare,mem_filter,mem_univ,true_and,Y]
    exact ⟨fun h i => by simpa using h (p.symm i),fun h i => h _⟩
  exact ⟨Y,fun i j ne => hx.1 _ _ (p.injective.ne ne),
    fun i j _ => (hp i).2 (p j) (mem_univ _),Or.inr (by rw [same];omega)⟩
end EfxCharityCount
open Finset EfxReach EfxCharityCount

theorem efx_partial_sparse_charity {n m : ℕ} (hn : 0 < n)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g) :
    ∃ X : Fin n → Finset (Fin m), is_partial_allocation X ∧
      (∀ i j, i ≠ j → ∀ g ∈ X j, additive_valuation (u i) ((X j).erase g) ≤
        additive_valuation (u i) (X i)) ∧
      ((EfxReach.spare X).card = 0 ∨ n + 2 * (EfxReach.spare X).card + 2 ≤ m) := by
  classical
  have hX (Y : Table n m) :
      IsClosed {r : ℝ | pass (fun i g => u i g + r) Y} := by
    unfold EfxCharityCount.pass
    simp only [Set.ofPred_and,Set.ofPred_forall]
    refine IsClosed.inter (isClosed_const) (IsClosed.inter ?_ isClosed_const)
    refine isClosed_iInter (fun i => isClosed_iInter (fun j => isClosed_iInter
      (fun ne => isClosed_iInter (fun g => isClosed_iInter (fun hg => ?_)))))
    dsimp [EfxCharityCount.V,additive_valuation]
    apply isClosed_le <;> fun_prop
  have hC : IsClosed {r : ℝ | ∃ Y : Table n m, pass (fun i g => u i g + r) Y} := by
    simp only [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite hX
  have hz : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by
    rw [closure_Ioi];exact (show (0 : ℝ) ≤ 0 from le_rfl)
  have h : Set.Ioi (0 : ℝ) ⊆ {r : ℝ | ∃ Y : Table n m, pass (fun i g => u i g + r) Y} :=
    fun r hr => EfxCharityCount.positive _ (fun i g => add_pos_of_nonneg_of_pos (hu i g) hr) hn
  have hh := (closure_minimal h hC) hz
  change ∃ Y, pass (fun i g => u i g + 0) Y at hh
  simpa only [add_zero] using hh
