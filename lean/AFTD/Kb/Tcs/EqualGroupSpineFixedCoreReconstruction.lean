import AFTD.Prelude
import AFTD.Kb.Tcs.SpineCountPermutationLift
import AFTD.Kb.Tcs.UniformSpinePrefixCoupling
import AFTD.Kb.Tcs.UniformSpineTerminalFlagReconstruction
import AFTD.Kb.Tcs.SpineBlockWidthCriterion
import AFTD.Kb.Tcs.SpineSymbolFromRecord
import AFTD.Kb.Tcs.FixedCoreHullRecordCoupling
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.TerminalPermutationSlotCard
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.FixedCoreTerminalMassFlagLaw

/-!
# equal_group_spine_fixed_core_reconstruction

Topic: graphs   Node: 157d0a470531

Provenance: original. Related work: Equal-group spine application of arXiv:2612.02091v1, Corollary 4.6, with the path orientation ambiguity of Theorem G.4.

For every known unit-edge core consisting of a path of one or more hubs with the same number of at least two adjacent terminals at each hub, two placements positive on every terminal with identical full original subtree-length record laws are related by one core automorphism and one permutation of the leaf labels. The hub counts may vanish, and all terminal or hub masses may repeat.
-/

open Finset SimpleGraph
/-- Read a permutation assigning terminal sites to positions in increasing order
of discovery, beginning at the last column of the last row. -/
def spineReverseOrder (n t : ℕ) : Equiv.Perm (Fin n × Fin t) ≃ Equiv.Perm (Fin (n*t)) :=
  (Equiv.symmEquiv _ _).trans ((finProdFinEquiv.trans Fin.revPerm).equivCongr finProdFinEquiv)

def spineInitialSites {n t : ℕ} (p : Equiv.Perm (Fin n × Fin t)) (j : ℕ) :
    Finset (Fin n × Fin t) := univ.filter fun z => (finProdFinEquiv (p z)).rev.val < j

theorem spine_prefix_sites_geometry {v n t : ℕ} (e : Fin n × Fin t ↪ Fin v)
    (p : Equiv.Perm (Fin n × Fin t)) (j : ℕ) :
    coreDrawPrefix (fun i => e (finProdFinEquiv.symm (spineReverseOrder n t p i))) j =
      (spineInitialSites p j).map e := by
  classical
  ext x
  rw [coreDrawPrefix_mem,mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    refine ⟨_,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    change (finProdFinEquiv (p (finProdFinEquiv.symm (finProdFinEquiv (p.symm (finProdFinEquiv.symm i.rev)))))).rev.val < j
    simpa only [Equiv.apply_symm_apply,Equiv.symm_apply_apply,Fin.rev_rev] using hi
  · rintro ⟨z,hz,rfl⟩
    refine ⟨(finProdFinEquiv (p z)).rev,(mem_filter.mp hz).2,?_⟩
    simp [spineReverseOrder,Equiv.equivCongr,Equiv.symmEquiv,Equiv.trans_apply]

theorem spine_initial_block {n t : ℕ} (p : Equiv.Perm (Fin n × Fin t)) (i : Fin n) :
    spineInitialSites p ((n-i.val)*t) = spine_block_suffix p i := by
  ext z
  simp only [spineInitialSites,spine_block_suffix,mem_filter,mem_univ,true_and]
  have hsub : (n-i.val)*t + t*i.val = n*t := by
    rw [Nat.mul_comm t i.val,←Nat.add_mul,Nat.sub_add_cancel i.isLt.le]
  have hd : (finProdFinEquiv (p z)).val < n*t := (finProdFinEquiv (p z)).isLt
  change n*t-((p z).2.val+t*(p z).1.val+1)<(n-i.val)*t ↔ i.val ≤ (p z).1.val
  change (p z).2.val + t*(p z).1.val < n*t at hd
  constructor
  · intro h
    by_contra! hh
    have he := Nat.mul_le_mul_left t (show (p z).1.val + 1 ≤ i.val from hh)
    rw [Nat.mul_add,Nat.mul_one] at he
    have := (p z).2.isLt
    omega
  · intro h
    have he := Nat.mul_le_mul_left t h
    omega

theorem spine_initial_erase {n t : ℕ} [NeZero t] (p : Equiv.Perm (Fin n × Fin t)) (i : Fin n) :
    spineInitialSites p ((n-i.val)*t-1) = (spine_block_suffix p i).erase (p.symm (i,0)) := by
  classical
  rw [←spine_initial_block]
  ext z
  simp only [spineInitialSites,mem_erase,mem_filter,mem_univ,true_and]
  have hsub : (n-i.val)*t + t*i.val = n*t := by
    rw [Nat.mul_comm t i.val,←Nat.add_mul,Nat.sub_add_cancel i.isLt.le]
  have hd := (finProdFinEquiv (p z)).isLt
  have boundary : z=p.symm (i,0) ↔ (finProdFinEquiv (p z)).val = t*i.val := by
    rw [← p.apply_eq_iff_eq]
    simp only [Equiv.apply_symm_apply]
    have hf : (finProdFinEquiv (i,(0:Fin t))).val = t*i.val := by simp [finProdFinEquiv]
    rw [←hf,Fin.val_inj,finProdFinEquiv.injective.eq_iff]
  change n*t-((finProdFinEquiv (p z)).val+1)<(n-i.val)*t-1 ↔ ¬z=p.symm (i,0) ∧
    n*t-((finProdFinEquiv (p z)).val+1)<(n-i.val)*t
  rw [boundary]
  omega


theorem spine_initial_singleton {n k : ℕ} (p : Equiv.Perm (Fin n × Fin (k+2)))
    (i : Fin n) (hi : i.val+1=n) :
    spineInitialSites p 1 = {p.symm (i, Fin.last (k+1))} := by
  classical
  ext z
  simp only [spineInitialSites,mem_filter,mem_univ,true_and,mem_singleton]
  have eqv : z=p.symm (i, Fin.last (k+1)) ↔
      (finProdFinEquiv (p z)).val=(finProdFinEquiv (i,Fin.last (k+1))).val := by
    rw [Fin.val_inj,finProdFinEquiv.injective.eq_iff]
    exact p.eq_symm_apply
  rw [eqv]
  have hb := (finProdFinEquiv (p z)).isLt
  have max_ : (finProdFinEquiv (i,Fin.last (k+1))).val+1 = n*(k+2) := by
    change (k+1)+(k+2)*i.val+1 = n*(k+2)
    calc _ = (i.val+1)*(k+2) := by ring
         _ = _ := congrArg (· * (k+2)) hi
  change n*(k+2)-((finProdFinEquiv (p z)).val+1)<1 ↔ _
  omega

open Finset SimpleGraph

def uniformSpineTermList {n t v : ℕ} (E : SpineSite n t ≃ Fin v) : Fin (n*t) ↪ Fin v :=
  finProdFinEquiv.symm.toEmbedding.trans (spineTerminalEmbedding E)

def spineHubWeights {n t v m : ℕ} (E : SpineSite n t ≃ Fin v) (a : Fin m → Fin v) (i : Fin n) : ℕ :=
  spineFiberWeight a (E (.inl i))

def spineTerminalWeights {n t v m : ℕ} (E : SpineSite n t ≃ Fin v) (a : Fin m → Fin v)
    (i : Fin n) (j : Fin t) : ℕ := spineFiberWeight a (E (.inr (i,j)))

noncomputable def spineSetPair {n t v m : ℕ} (E : SpineSite n t ≃ Fin v) (a : Fin m → Fin v)
    (U : Finset (SpineTerminal n t)) : ℕ × ℕ :=
  ((spineTerminalHubs U).card + U.card,spine_subset_mass (spineHubWeights E a) (spineTerminalWeights E a) U)

theorem uniform_spine_prefix_pair {n t v m : ℕ} (G : SimpleGraph (Fin v))
    [DecidableRel G.Adj] (ht : G.IsTree) (E : SpineSite n t ≃ Fin v)
    (hd : ∀ u : SpineTerminal n t, G.degree (E (.inr u))=1)
    (hm : ∀ x y, G.dist (E x) (E y) = spineSiteDistance x y)
    (a : Fin m → Fin v) (p : Equiv.Perm (Fin n × Fin t)) (j : ℕ) :
    spinePrefixPair G (uniformSpineTermList E) a (spineReverseOrder n t p) j =
      spineSetPair E a (spineInitialSites p j) := by
  classical
  unfold spinePrefixPair terminalHullMass coreDrawHull uniformSpineTermList
  change ((tree_metric_hull G (coreDrawPrefix
    (fun i => spineTerminalEmbedding E (finProdFinEquiv.symm (spineReverseOrder n t p i))) j)).card,
    (univ.filter (fun k => a k ∈ tree_metric_hull G (coreDrawPrefix
    (fun i => spineTerminalEmbedding E (finProdFinEquiv.symm (spineReverseOrder n t p i))) j))).card) = _
  rw [spine_prefix_sites_geometry]
  apply Prod.ext
  · simp only [uniform_spine_metric_terminal_hull G ht E hd hm,card_map,card_disjSum,spineSetPair]
  · exact uniform_spine_hull_mass G ht E hd hm a _

theorem uniform_spine_flag_to_windows {n k v m : ℕ} (E : SpineSite n (k+2) ≃ Fin v)
    (a b : Fin m → Fin v) (p h : Equiv.Perm (Fin n × Fin (k+2)))
    (he : ∀ j, 1 ≤ j → j ≤ n*(k+2) →
      spineSetPair E b (spineInitialSites h j) = spineSetPair E a (spineInitialSites p j)) :
    spine_terminal_observed (spineHubWeights E b) (spineTerminalWeights E b) 0 (Fin.last (k+1)) h =
    spine_terminal_observed (spineHubWeights E a) (spineTerminalWeights E a) 0 (Fin.last (k+1)) p := by
  classical
  funext i
  let j := (n-i.val)*(k+2)
  have hpos : 2 ≤ j := by
    have hh : 1 ≤ n-i.val := by omega
    simpa [j] using (show 1*2 ≤ (n-i.val)*(k+2) from Nat.mul_le_mul hh (by omega))
  have hle : j ≤ n*(k+2) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have H := he j (by omega) hle
  have H' := he (j-1) (by omega) (by omega)
  dsimp only [j] at H H'
  rw [spine_initial_block,spine_initial_block] at H
  rw [spine_initial_erase,spine_initial_erase] at H'
  have wh := congrArg Prod.fst H
  have hc (f : Equiv.Perm (Fin n × Fin (k+2))) : 2 ≤ (spine_block_suffix f i).card := by
    simpa [spine_block_suffix_card] using hpos
  simp only [spineSetPair,spineTerminalHubs,spine_block_suffix_card,Fintype.card_fin,if_pos (show 2 ≤ (n-i.val)*(k+2) from hpos),Nat.add_right_cancel_iff] at wh
  apply Prod.ext wh
  apply Prod.ext (congrArg Prod.snd H)
  apply Prod.ext (congrArg Prod.snd H')
  by_cases hi : i.val+1=n
  · simp only [spine_terminal_observed,if_pos hi]
    have hlast := he 1 le_rfl (by omega)
    rw [spine_initial_singleton _ _ hi,spine_initial_singleton _ _ hi] at hlast
    simpa [spineSetPair,spine_subset_mass] using congrArg Prod.snd hlast
  · simp [spine_terminal_observed,hi]

theorem uniform_spine_original_length_reconstruction {n k v m : ℕ} (hn : 0<n) (hv : 2 ≤ v)
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (E : SpineSite n (k+2) ≃ Fin v) (hm : ∀ x y, G.dist (E x) (E y) = spineSiteDistance x y)
    (hd : ∀ x, G.degree x = 1 ↔ ∃ u : SpineTerminal n (k+2), E (.inr u)=x)
    (a b : Fin m → Fin v)
    (ha : ∀ u : SpineTerminal n (k+2), ∃ i, a i=E (.inr u))
    (hb : ∀ u : SpineTerminal n (k+2), ∃ i, b i=E (.inr u))
    (hlaw : ∀ w, fixed_core_record_count G a w = fixed_core_record_count G b w) :
    (∀ i, spineHubWeights E a i=spineHubWeights E b i ∧ ∃ s : Equiv.Perm (Fin (k+2)),
      ∀ j, spineTerminalWeights E a i j=spineTerminalWeights E b i (s j)) ∨
    (∀ i, spineHubWeights E a i=spineHubWeights E b i.rev ∧ ∃ s : Equiv.Perm (Fin (k+2)),
      ∀ j, spineTerminalWeights E a i j=spineTerminalWeights E b i.rev (s j)) := by
  classical
  let t := uniformSpineTermList E
  have en (x) : G.degree x=1 ↔ ∃ j, t j=x := by
    rw [hd]; constructor
    · rintro ⟨u,rfl⟩
      exact ⟨finProdFinEquiv u,by simp [t,uniformSpineTermList,spineTerminalEmbedding]⟩
    · rintro ⟨j,rfl⟩; exact ⟨finProdFinEquiv.symm j,rfl⟩
  have ht' (u : SpineTerminal n (k+2)) := (hd _).mpr ⟨u,rfl⟩
  obtain ⟨L,hL⟩ := uniform_spine_prefix_coupling hv G ht t en a b
    (fun j => ha (finProdFinEquiv.symm j)) (fun j => hb (finProdFinEquiv.symm j)) hlaw
  let R := spineReverseOrder n (k+2)
  let C := (R.trans L).trans R.symm
  have hC (p j) (hj : 1≤ j) (hj' : j≤ n*(k+2)) :
      spineSetPair E b (spineInitialSites (C p) j) = spineSetPair E a (spineInitialSites p j) := by
    rw [←uniform_spine_prefix_pair G ht E ht' hm,←uniform_spine_prefix_pair G ht E ht' hm]
    have eqp : R (C p) = L (R p) := R.apply_symm_apply _
    exact eqp ▸ hL (R p) j hj hj'
  apply uniform_spine_terminal_flag_reconstruction hn 0 (Fin.last (k+1))
  intro r
  apply terminal_filter_card_relabel _ _ _ _ C
  intro p
  rw [uniform_spine_flag_to_windows E a b p (C p) (hC p)]
open Finset SimpleGraph

open Finset SimpleGraph in
theorem equal_group_spine_fixed_core_reconstruction {n k v m : ℕ} (hn : 0<n)
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (E : SpineSite n (k+2) ≃ Fin v)
    (hm : ∀ x y, G.dist (E x) (E y) = spineSiteDistance x y)
    (a b : Fin m → Fin v)
    (ha : ∀ u : SpineTerminal n (k+2), ∃ i, a i = E (.inr u))
    (hb : ∀ u : SpineTerminal n (k+2), ∃ i, b i = E (.inr u))
    (hlaw : ∀ w, fixed_core_record_count G a w = fixed_core_record_count G b w) :
    ∃ (f : G ≃g G) (p : Equiv.Perm (Fin m)), ∀ i, b (p i) = f (a i) := by
  classical
  let i₀ : Fin n := ⟨0,hn⟩
  have hne : E (.inl i₀) ≠ E (.inr (i₀,0)) := by intro h; cases E.injective h
  have hv : 2 ≤ v := by
    have hh : Nontrivial (Fin v) := ⟨_,_,hne⟩
    have hgt : 1 < v := by simpa using (Fintype.one_lt_card_iff_nontrivial.mpr hh)
    omega
  have hex := uniform_spine_original_length_reconstruction hn hv G ht E hm
    (spine_metric_exact_terminals G E hm) a b ha hb hlaw
  have lift_ (e : Equiv.Perm (Fin n))
      (hd : ∀ i j, Nat.dist (e i).val (e j).val = Nat.dist i.val j.val)
      (h : ∀ i, spineHubWeights E a i=spineHubWeights E b (e i) ∧ ∃ s : Equiv.Perm (Fin (k+2)),
         ∀ j, spineTerminalWeights E a i j=spineTerminalWeights E b (e i) (s j)) :
      ∃ (f : G ≃g G) (p : Equiv.Perm (Fin m)), ∀ i, b (p i) = f (a i) := by
    choose s hs using fun i => (h i).2
    exact spine_count_permutation_lift G E hm a b e s hd (fun i => (h i).1) hs
  rcases hex with h|h
  · exact lift_ (Equiv.refl _) (fun _ _ => rfl) h
  · apply lift_ Fin.revPerm _ h
    intro i j
    change Nat.dist (n-(i.val+1)) (n-(j.val+1)) = Nat.dist i.val j.val
    have hi := i.isLt
    have hj := j.isLt
    unfold Nat.dist; omega
