import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsFailureIffDoubleSplit
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.Tcs.V

/-!
# epmms_sort_pair

Topic: fair_division   Node: 87dab4be4bb8

Provenance: helper lemma. Helper for OP-3130. Compare arXiv:2612.06515 Section 6 and arXiv:2612.28336 Section 3. Insertion by two alternative deletions.

Fix a set of goods Y. Choose two goods g,h either both inside or both outside Y. Independently for each voter put the lower of the two values on g and the higher on h. If the remaining goods can now be divided between three voters into bundles each accepts in the full instance, then they could be so divided before the comparison.
-/

set_option maxHeartbeats 3000000
open E3130 Finset E3130.Spare
namespace E3130.Ordering
variable {m n : ℕ} {u v : Fin n → Fin m → ℝ} {a b c : Fin n} {A B C X Y : Goods m}
  {g h : Fin m}
abbrev Relabel (e : Equiv.Perm (Fin m)) (A : Goods m) := A.map e.toEmbedding

lemma move (e : Equiv.Perm (Fin m)) (hu : ∀ k j, 0 ≤ u k j)
    (w : takes v a A) (up : ∀ j ∈ A, v a j ≤ u a (e j))
    (down : ∀ j ∉ A, u a (e j) ≤ v a j) : takes u a (Relabel e A) := by
  obtain ⟨x,p,k,rfl,t⟩ := w
  have q : part (fun j => Relabel e (x j)) := by
    constructor
    · exact fun i j ne => (disjoint_map _).mpr (p.1 _ _ ne)
    apply eq_univ_of_forall
    intro z
    obtain ⟨i,_,w⟩ := mem_biUnion.mp (show e.symm z ∈ univ.biUnion x by rw [p.2]; simp)
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_map.mpr ⟨_,w,e.apply_symm_apply z⟩⟩
  refine ⟨_,q,k,rfl,?_⟩
  intro j
  by_cases kj : k = j
  · subst j
    exact own _ (hu a) _
  have lift {U T : Goods m} (s : U ⊆ Relabel e T) : ∃ V ⊆ T, Relabel e V = U := by
    refine ⟨T.filter fun j => e j ∈ U,filter_subset _ _,?_⟩
    ext z
    constructor
    · intro zf
      obtain ⟨l,hl,rfl⟩ := mem_map.mp zf
      exact (mem_filter.mp hl).2
    intro zu
    obtain ⟨l,hl,rfl⟩ := mem_map.mp (s zu)
    exact mem_map_of_mem _ (mem_filter.mpr ⟨hl,zu⟩)
  have better {R : Goods m} (s : R ⊆ x k) : worth (v a) R ≤ worth (u a) (Relabel e R) := by
    simp only [worth,additive_valuation,Relabel,sum_map]
    exact sum_le_sum fun i hi => up _ (s hi)
  have worse {R : Goods m} (s : R ⊆ x j) : worth (u a) (Relabel e R) ≤ worth (v a) R := by
    simp only [worth,additive_valuation,Relabel,sum_map]
    exact sum_le_sum fun i hi => down _ (fun it => disjoint_left.mp (p.1 _ _ kj) it (s hi))
  by_contra no
  obtain ⟨R,r,S,s,h1,h2⟩ := (epmms_failure_iff_double_split _ _ _ (q.1 k j kj)).mp no
  obtain ⟨D,d,rfl⟩ := lift r
  obtain ⟨E,f,rfl⟩ := lift s
  apply (epmms_failure_iff_double_split _ _ _ (p.1 k j kj)).mpr _ (t j)
  refine ⟨D,d,E,f,lt_of_le_of_lt (better d) (lt_of_lt_of_le h1 (worse f)),?_⟩
  unfold Relabel at h2
  rw [← Finset.map_sdiff,← Finset.map_sdiff] at h2
  exact lt_of_le_of_lt (better sdiff_subset) (lt_of_lt_of_le h2 (worse sdiff_subset))

noncomputable def comparePair (u : Fin n → Fin m → ℝ) (g h : Fin m) (i : Fin n) (j : Fin m) :=
  if u i g ≤ u i h then u i j else u i (Equiv.swap g h j)

lemma sameSet (t : g ∈ A ↔ h ∈ A) : Relabel (Equiv.swap g h) A = A := by
  ext z
  have mem : z ∈ Relabel (Equiv.swap g h) A ↔ Equiv.swap g h z ∈ A := by
    simp only [Relabel,mem_map,Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨k,w,rfl⟩
      simpa using w
    intro w
    exact ⟨_,w,Equiv.swap_apply_self _ _ _⟩
  rw [mem]
  by_cases a : z = g
  · simpa [a] using t.symm
  by_cases b : z = h
  · simpa [b] using t
  rw [Equiv.swap_apply_of_ne_of_ne a b]

lemma restore (hu : ∀ k j, 0 ≤ u k j) (w : takes (comparePair u g h) a A)
    (s : h ∈ A → g ∈ A ∨ u a g ≤ u a h) : takes u a A := by
  by_cases low : u a g ≤ u a h
  · have eq : comparePair u g h a = u a := by funext j; simp [comparePair,low]
    simpa [takes,eq] using w
  by_cases ga : g ∈ A
  · by_cases ha : h ∈ A
    · rw [← sameSet (g:=g) (h:=h) (A:=A) (by simp [ga,ha])]
      exact move _ hu w (by simp [comparePair,low]) (by simp [comparePair,low])
    have t : takes u a (Relabel (Equiv.refl _) A) := by
      apply move _ hu w
      · intro i hi
        by_cases ig : i = g
        · simpa [comparePair,low,ig] using (le_of_not_ge low)
        have ih : i ≠ h := by rintro rfl; contradiction
        simp [comparePair,low,Equiv.swap_apply_of_ne_of_ne ig ih]
      intro i hi
      by_cases ih : i = h
      · simpa [comparePair,low,ih] using (le_of_not_ge low)
      have ig : i ≠ g := by rintro rfl; contradiction
      simp [comparePair,low,Equiv.swap_apply_of_ne_of_ne ig ih]
    simpa [Relabel] using t
  have ha : h ∉ A := fun t => (s t).elim ga low
  rw [← sameSet (g:=g) (h:=h) (A:=A) (by simp [ga,ha])]
  exact move _ hu w (by simp [comparePair,low]) (by simp [comparePair,low])

lemma restoreSwap (hu : ∀ k j, 0 ≤ u k j) (w : takes (comparePair u g h) a A)
    (s : h ∈ A → g ∈ A ∨ u a h ≤ u a g) : takes u a (Relabel (Equiv.swap g h) A) := by
  by_cases low : u a g ≤ u a h
  · by_cases ha : h ∈ A
    · rcases s ha with ga|rev
      · rw [sameSet (by simp [ga,ha])]
        exact restore hu w (fun _ => .inr low)
      apply move _ hu w <;> intro j _
      all_goals
        by_cases jg : j = g
        · simp [comparePair,jg,le_antisymm low rev]
        by_cases jh : j = h
        · simp [comparePair,jh,le_antisymm low rev]
        simp [comparePair,low,Equiv.swap_apply_of_ne_of_ne jg jh]
    by_cases ga : g ∈ A
    · apply move _ hu w
      · intro i hi
        by_cases ig : i = g
        · simpa [comparePair,ig,low] using low
        have ih : i ≠ h := by rintro rfl; contradiction
        simp [comparePair,low,Equiv.swap_apply_of_ne_of_ne ig ih]
      intro i hi
      by_cases ih : i = h
      · simpa [comparePair,ih,low] using low
      have ig : i ≠ g := by rintro rfl; contradiction
      simp [comparePair,low,Equiv.swap_apply_of_ne_of_ne ig ih]
    rw [sameSet (by simp [ga,ha])]
    exact restore hu w (fun _ => .inr low)
  exact move _ hu w (by simp [comparePair,low]) (by simp [comparePair,low])

lemma pullWin (hu : ∀ k j, 0 ≤ u k j) (same : g ∈ Y ↔ h ∈ Y)
    (w : win (comparePair u g h) a b c Y) : win u a b c Y := by
  obtain ⟨A,B,C,r,wa,wb,wc⟩ := w
  have swapAll (sa : h ∈ A → u a h ≤ u a g) (sb : h ∈ B → u b h ≤ u b g)
      (sc : h ∈ C → u c h ≤ u c g) : win u a b c Y := by
    refine ⟨_,_,_,?_,restoreSwap hu wa (fun t => .inr (sa t)),
      restoreSwap hu wb (fun t => .inr (sb t)),restoreSwap hu wc (fun t => .inr (sc t))⟩
    have mem (z : Fin m) (D : Goods m) :
        z ∈ Relabel (Equiv.swap g h) D ↔ Equiv.swap g h z ∈ D := by
      simp only [Relabel,mem_map,Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨k,w,rfl⟩
        simpa using w
      intro w
      exact ⟨_,w,Equiv.swap_apply_self _ _ _⟩
    intro z
    have t := mem z Y
    rw [sameSet same] at t
    simp only [mem,t]
    exact r _
  by_cases sa : h ∈ A → u a g ≤ u a h
  · by_cases sb : h ∈ B → u b g ≤ u b h
    · by_cases sc : h ∈ C → u c g ≤ u c h
      · exact ⟨A,B,C,r,restore hu wa (fun t => .inr (sa t)),
          restore hu wb (fun t => .inr (sb t)),restore hu wc (fun t => .inr (sc t))⟩
      push Not at sc
      exact swapAll (fun t => (disjoint_left.mp r.bc.dj t sc.1).elim)
        (fun t => (disjoint_left.mp r.ab.bc.dj t sc.1).elim) (fun _ => sc.2.le)
    push Not at sb
    exact swapAll (fun t => (disjoint_left.mp r.dj t sb.1).elim)
      (fun _ => sb.2.le) (fun t => (disjoint_left.mp r.ab.bc.dj sb.1 t).elim)
  push Not at sa
  exact swapAll (fun _ => sa.2.le) (fun t => (disjoint_left.mp r.dj sa.1 t).elim)
    (fun t => (disjoint_left.mp r.bc.dj sa.1 t).elim)

end E3130.Ordering
open E3130.Ordering

theorem epmms_sort_pair {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ k j, 0 ≤ u k j) (a b c : Fin n) (g h : Fin m) (Y : Goods m)
    (same : g ∈ Y ↔ h ∈ Y)
    (w : win (comparePair u g h) a b c Y) : win u a b c Y := by
  exact pullWin hu same w
