import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxPriorityDoubleInsertion
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.EfxRainbowForcedOrder
import AFTD.Kb.GameTheoryEconomics.EfxCyclicOfferDecomposition
import AFTD.Kb.GameTheoryEconomics.EfxMixedStockSink

/-!
# efx_mixed_stock_matching

Topic: fair_division   Node: 2d89170ede2f

Provenance: helper lemma. OP-7, IN-3667, line 3. Partial EFX improvements at increased deletion thresholds. Compare arXiv:2102.10654, Sections 3–4, and efx_five_two_spares_safe_transfer_barrier.

There is a partial matching of cores to distinct stocks, satisfying the mixed deletion tests at the new utilities of recipients and old utilities of everyone else, with at least half as many recipients as there are acyclic stocks.
-/

-- Outside S, Y records only thresholds. Those bundles do not occupy goods.
namespace EfxRot
open Finset EfxReach EfxPriorityPool
variable {n m : ℕ}
structure Plan (u : Fin n → Fin m → ℝ) (X C L Y : Table n m)
    (S : Finset (Fin n)) (f : Fin n → Fin n) : Prop where
  distinct : ∀ i ∈ S, ∀ k ∈ S, f i = f k → i = k
  sub : ∀ i ∈ S, Y i ⊆ C i ∪ L (f i)
  gains : ∀ i ∈ S, win u X i (Y i)
  fixed : ∀ i ∉ S, Y i = X i
  tests : ∀ i ∈ S, safe u Y (Y i)

variable {u : Fin n → Fin m → ℝ} {X C L Y : Table n m}
    {S : Finset (Fin n)} {f : Fin n → Fin n}
lemma Plan.rise (H : Plan u X C L Y S f) (k) : own u X k ≤ own u Y k := by
  by_cases hk : k ∈ S
  · exact (H.gains k hk).le
  unfold own;rw [H.fixed _ hk]

lemma Plan.step (H : Plan u X C L Y S f) {i j : Fin n} {A : Bag m}
    (free : j ∉ S.image f) (sub : A ⊆ C i ∪ L j) (gain : gets u Y i A) :
    ∃ Z, Plan u X C L Z (insert i S) (Function.update f i j) ∧
      ∑ k, own u Y k < ∑ k, own u Z k := by
  classical
  let Z := Function.update Y i A
  let h := Function.update f i j
  have ze : Z i = A := Function.update_self _ _ _
  have zo (k) (ne : k ≠ i) : Z k = Y k := Function.update_of_ne ne _ _
  have he : h i = j := Function.update_self _ _ _
  have ho (k) (ne : k ≠ i) : h k = f k := Function.update_of_ne ne _ _
  have strict : own u Y i < own u Z i := by unfold own;rw [ze];exact gain.2
  have up (k) : own u Y k ≤ own u Z k := by
    by_cases eq : k = i
    · subst k;exact strict.le
    unfold own; rw [zo k eq]
  refine ⟨Z,⟨?_,?_,?_,?_,?_⟩,sum_lt_sum (fun k _ => up k) ⟨i,mem_univ _,strict⟩⟩
  · intro k hk l hl eq
    change h k = h l at eq
    by_cases ki : k = i
    · subst k
      by_cases li : l = i
      · exact li.symm
      rw [he,ho _ li] at eq
      exact (free (mem_image.mpr ⟨l,(mem_insert.mp hl).resolve_left li,eq.symm⟩)).elim
    have ks := (mem_insert.mp hk).resolve_left ki
    by_cases li : l = i
    · subst l;rw [ho _ ki,he] at eq
      exact (free (mem_image.mpr ⟨k,ks,eq⟩)).elim
    rw [ho _ ki, ho _ li] at eq
    exact H.distinct k ks l ((mem_insert.mp hl).resolve_left li) eq
  · intro k hk
    change Z k ⊆ C k ∪ L (h k)
    by_cases ki : k = i
    · subst k;rw [ze,he];exact sub
    rw [zo _ ki,ho _ ki]
    exact H.sub _ ((mem_insert.mp hk).resolve_left ki)
  · intro k hk
    by_cases ki : k = i
    · subst k;exact lt_of_le_of_lt (H.rise _) strict
    rw [zo _ ki];exact H.gains _ ((mem_insert.mp hk).resolve_left ki)
  · intro k hk
    have no := not_or.mp (mt mem_insert.mpr hk)
    rw [zo _ no.1,H.fixed _ no.2]
  · intro k hk
    have old : safe u Y (Z k) := by
      by_cases ki : k = i
      · subst k;rw [ze];exact gain.1
      rw [zo _ ki];exact H.tests _ ((mem_insert.mp hk).resolve_left ki)
    exact fun a g hg => (old a g hg).trans (up a)
end EfxRot

open Finset EfxReach EfxPriorityPool EfxRot
set_option maxHeartbeats 1200000

theorem efx_mixed_stock_matching {n m : ℕ} {u : Fin n → Fin m → ℝ}
    {X C L : Table n m} (P : Parts u X C L)
    (J : Finset (Fin n)) (ok : ∀ j ∈ J, orderly u X C L j) :
    ∃ Y S f, Plan u X C L Y S f ∧ J.card ≤ 2 * S.card := by
  classical
  let W := univ.filter fun Y => ∃ S f, Plan u X C L Y S f
  have start : Plan u X C L X ∅ id := by
    constructor <;> simp
  have ne : W.Nonempty := ⟨X,mem_filter.mpr ⟨mem_univ _,∅,id,start⟩⟩
  obtain ⟨Y,hy,opt⟩ := W.exists_max_image (fun Y => ∑ k, own u Y k) ne
  obtain ⟨S,f,H⟩ := (mem_filter.mp hy).2
  refine ⟨Y,S,f,H,?_⟩
  have cover : J ⊆ S ∪ S.image f := by
    intro j hj
    by_contra bad
    have no := not_or.mp (mt mem_union.mpr bad)
    have low : win u Y j (C j ∪ L j) := by
      unfold win own;rw [H.fixed _ no.1];exact P.desire j
    obtain ⟨i,A,sub,gain⟩ := efx_mixed_stock_sink P H.rise (ok j hj) low
    obtain ⟨Z,hz,better⟩ := H.step no.2 sub gain
    exact (not_lt_of_ge (opt Z (mem_filter.mpr ⟨mem_univ _,_,_,hz⟩))) better
  rw [two_mul]
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
