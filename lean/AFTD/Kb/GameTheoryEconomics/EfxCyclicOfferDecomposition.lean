import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxPriorityDoubleInsertion
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.EfxRainbowForcedOrder
import AFTD.Kb.GameTheoryEconomics.EfxPriorityCompressedTour

/-!
# efx_cyclic_offer_decomposition

Topic: fair_division   Node: 61b19eb29d21

Provenance: helper lemma. OP-7, IN-3667, line 3. Partial EFX improvements at increased deletion thresholds. Compare arXiv:2102.10654, Sections 3–4, and efx_five_two_spares_safe_transfer_barrier.

In an envy-free cyclic allocation with positive values, at least two agents, a nonempty pool, and only the successor winning offers inside each donor bundle augmented by any one unused good, there are disjoint cores indexed by recipients and stocks indexed by donors as in EfxRot.Parts. Each core is a proper subset of some old seat and each stock lies inside the corresponding old seat.
-/

-- C is indexed by its intended recipient. L is indexed by its original owner.
namespace EfxRot
open Finset EfxReach EfxPriorityPool EfxRainbow
variable {n m : ℕ}
structure Parts (u : Fin n → Fin m → ℝ) (X C L : Table n m) : Prop where
  pos : ∀ i g, 0 < u i g
  cores : is_partial_allocation C
  stocks : is_partial_allocation L
  cross : ∀ i j, Disjoint (C i) (L j)
  freeC : ∀ i, Disjoint (C i) (spare X)
  freeL : ∀ i, Disjoint (L i) (spare X)
  low : ∀ i j, val u i (L j) ≤ own u X i
  fav : ∀ i j, val u i (C j) ≤ val u i (C i)
  desire : ∀ i, win u X i (C i ∪ L i)
  ready : ∀ i, ∀ g ∈ spare X, ∃ T ⊆ insert g (C i), gets u X i T

lemma mono {u : Fin n → Fin m → ℝ} (hu : ∀ i g, 0 < u i g)
    (i : Fin n) {A B : Bag m} (h : A ⊆ B) : val u i A ≤ val u i B :=
  sum_le_sum_of_subset_of_nonneg h (fun g _ _ => (hu i g).le)

end EfxRot
open Finset EfxReach EfxPriorityPool EfxRainbow EfxRot
set_option maxHeartbeats 1800000
set_option maxRecDepth 2500

theorem efx_cyclic_offer_decomposition {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (X : Table n m) (p : ℕ → Fin n) (hn : 2 ≤ n)
    (hu : ∀ i g, 0 < u i g) (hx : is_partial_allocation X)
    (ef : ∀ i j, ¬win u X i (X j)) (ne : (spare X).Nonempty)
    (cy : tour univ p)
    (only : ∀ r : ℕ, ∀ g ∈ spare X, ∀ j, sends u X (p r) g j → j = p (r+1)) :
    ∃ C L : Table n m, Parts u X C L ∧
      (∀ i, ∃ j, C i ⊂ X j) ∧ (∀ i, L i ⊆ X i) := by
  classical
  have sz : (univ : Finset (Fin n)).card = n := by simp
  have ex (i : Fin n) : ∃ r : ℕ, p (r+1) = i := by
    obtain ⟨a,_,ha⟩ := cy.2.2 i (mem_univ _)
    refine ⟨a + n - 1,?_⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a + n)]
    simpa only [sz] using (cy.2.1 a).trans ha
  choose t ht using ex
  let d (i : Fin n) := p (t i)
  have unique i (g) (hg : g ∈ spare X) j (h : sends u X (d i) g j) : j = i :=
    (only (t i) g hg j h).trans (ht i)
  have ni (i) : d i ≠ i := by
    have seq := segment cy (t i) (show 2 ≤ (univ : Finset (Fin n)).card by omega)
    intro e
    have bad := seq.2 0 (by decide) 1 (by decide)
      (by simpa only [Nat.add_zero,ht] using (show p (t i) = i from e))
    omega
  have inj : Function.Injective d := by
    intro i j eq
    obtain ⟨g,hg⟩ := ne
    obtain ⟨k,hk⟩ := basic u X hu (d i) hg
    exact (unique i g hg k hk).symm.trans (unique j g hg k (by rw [← eq];exact hk))
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective d (Finite.injective_iff_bijective.mp inj)
  have get (i : Fin n) : ∃ h ∈ spare X, (∀ g ∈ spare X, u i h ≤ u i g) ∧
      ∃ C ⊆ X (d i), gets u X i (insert h C) := by
    obtain ⟨h,hh,minh⟩ := (spare X).exists_min_image (u i) ne
    obtain ⟨a,A,sub,ga⟩ := basic u X hu (d i) hh
    have eq := unique i h hh a ⟨A,sub,ga⟩
    subst a
    have mem : h ∈ A := by
      by_contra hm
      have s : A ⊆ X (d i) := fun g hg =>
        (mem_insert.mp (sub hg)).resolve_left (fun eq => hm (eq ▸ hg))
      exact ef i (d i) (lt_of_lt_of_le ga.2 (EfxRot.mono hu i s))
    refine ⟨h,hh,minh,A.erase h,?_,by rw [insert_erase mem];exact ga⟩
    exact fun g hg => (mem_insert.mp (sub (mem_erase.mp hg).2)).resolve_left (mem_erase.mp hg).1
  choose h hh small C sub gc using get
  have calcV (i j) {g} (hg : g ∈ spare X) :
      val u i (insert g (C j)) = u i g + val u i (C j) :=
    sum_insert (fun bad => (mem_filter.mp hg).2 (d j) (sub j bad))
  have high (i) : own u X i < u i (h i) + val u i (C i) := by
    rw [← calcV i i (hh i)];exact (gc i).2
  have low (i j) (neij : i ≠ j) : u i (h j) + val u i (C j) ≤ own u X i := by
    rw [← calcV i j (hh j)]
    exact le_of_not_gt (fun w => neij (unique j _ (hh j) i
      ⟨_,insert_subset_insert _ (sub j),(gc j).1,w⟩))
  have better (i j) (ij : i ≠ j) : val u i (C j) < val u i (C i) :=
    lt_of_add_lt_add_left ((add_le_add_left (small i _ (hh j)) _).trans_lt
      ((low i j ij).trans_lt (high i)))
  have proper (i) : C i ⊂ X (d i) := by
    refine ⟨sub i,fun rev => ?_⟩
    have q := low (d i) i (ni i)
    have le : own u X (d i) ≤ val u (d i) (C i) := EfxRot.mono hu _ rev
    exact (not_lt_of_ge q) (le.trans_lt (lt_add_of_pos_left _ (hu _ _)))
  let L i := X i \ C (e.symm i)
  have sl (i) : L i ⊆ X i := sdiff_subset
  have sep (i j) : Disjoint (C i) (L j) := by
    by_cases eq : d i = j
    · subst j
      change Disjoint (C i) (X (e i) \ C (e.symm (e i)))
      rw [e.symm_apply_apply]; exact disjoint_sdiff_self_right
    exact (hx _ _ eq).mono (sub _) (sl _)
  have free i : Disjoint (X i) (spare X) :=
    disjoint_left.mpr (fun _ hg he => (mem_filter.mp he).2 i hg)
  refine ⟨C,L,⟨hu,fun i j ij => (hx _ _ (inj.ne ij)).mono (sub _) (sub _),
    fun i j ij => (hx _ _ ij).mono (sl _) (sl _),sep,
    fun i => (free _).mono_left (sub i),fun i => (free _).mono_left (sl i),
    fun i j => (EfxRot.mono hu _ (sl j)).trans (le_of_not_gt (ef i j)),?_,?_,?_⟩,
    fun i => ⟨_,proper i⟩,sl⟩
  · intro i j
    by_cases ij : i = j
    · subst i;exact le_rfl
    exact (better i j ij).le
  · intro i
    have de : d (e.symm i) = i := e.apply_symm_apply i
    have ie : i ≠ e.symm i := fun bad => ni (e.symm i) (de.trans bad)
    have sc : C (e.symm i) ⊆ X i := by simpa only [de] using sub (e.symm i)
    have sum : val u i (L i) + val u i (C (e.symm i)) = own u X i := sum_sdiff sc
    have join : val u i (C i ∪ L i) = val u i (C i) + val u i (L i) := sum_union (sep i i)
    unfold win; rw [join,← sum,add_comm]; exact add_lt_add_left (better _ _ ie) _
  · intro i g hg
    have w : win u X i (insert g (C i)) := by
      unfold win;rw [calcV _ _ hg]
      exact (high i).trans_le (add_le_add_left (small i _ hg) _)
    obtain ⟨T,ts,b,gb⟩ := shrink u X w
    have eq := unique i g hg b ⟨T,ts.trans (insert_subset_insert _ (sub _)),gb⟩
    exact ⟨T,ts,eq ▸ gb⟩
