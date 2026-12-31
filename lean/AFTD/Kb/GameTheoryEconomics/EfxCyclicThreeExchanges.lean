import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxPriorityDoubleInsertion
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.EfxCyclicFragmentReturn
import AFTD.Kb.GameTheoryEconomics.EfxCyclicDuo
import AFTD.Kb.GameTheoryEconomics.EfxCyclicOfferDecomposition

/-!
# efx_cyclic_three_exchanges

Topic: fair_division   Node: 9eb07b55aca4

Provenance: helper lemma. OP-7, IN-3667, line 3. Three alternatives found from the mixed-core example in experiments 96162 and 96172. Compare arXiv:2102.10654, Sections 3–4.

Take at least five agents with positive additive values and a partial EFX, envy-free table X with EfxRot.Parts and at least n−4 spare goods. Take distinct a,b,c,d with C b inside X a, X b = C c ∪ L b and X c = C d ∪ L c. Write C b as disjoint A and B. Take D inside C d, T inside L d and a spare h. Agent a strictly wants C a with B and d strictly wants A with T. Agent b strictly wants D with T but does not strictly want A with T. Every deletion of each proposed bundle must be covered at old utilities by all agents other than its intended recipient, with the following exceptions. For the proposal A with T to d, observer a may use the value of C a with L b. For X a minus B plus L b to a, omit observer b. The other proposals are C a with B to a, C c with B to b, D with L b and h to b, and C c with L c to c. Under these conditions some nonempty partial EFX change strictly benefits every changed agent.
-/

-- The two agents compare the returned fragment with the same stock.
-- The other two alternatives cover the two weak comparisons, including ties.
open Finset EfxReach EfxPriorityPool EfxRot
set_option maxHeartbeats 2400000

theorem efx_cyclic_three_exchanges {n m : ℕ} {u : Fin n → Fin m → ℝ}
    {X C L : Table n m} (P : Parts u X C L) (hx : pass u X)
    (ef : ∀ i j, ¬win u X i (X j)) (hn : 5 ≤ n) (many : n ≤ (spare X).card + 4)
    {a b c d : Fin n} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (xa : C b ⊆ X a) (xb : X b = C c ∪ L b) (xc : X c = C d ∪ L c)
    {A B D T : Bag m} (splitC : C b = A ∪ B) (sep : Disjoint A B)
    (sd : D ⊆ C d) (st : T ⊆ L d) {h : Fin m} (hg : h ∈ spare X)
    (wa : win u X a (C a ∪ B)) (wd : win u X d (A ∪ T))
    (lose : ¬win u X b (A ∪ T)) (take : win u X b (D ∪ T))
    (ca : ∀ i, i ≠ a → covered u X i (C a ∪ B))
    (cdel : ∀ i, i ≠ a → i ≠ d → covered u X i (A ∪ T))
    (cap : ∀ g ∈ A ∪ T, EfxPriorityPool.val u a ((A ∪ T).erase g) ≤
        EfxPriorityPool.val u a (C a ∪ L b))
    (covera : ∀ i, i ≠ a → i ≠ b → covered u X i (X a \ B ∪ L b))
    (coverb : ∀ i, i ≠ b → covered u X i (C c ∪ B))
    (altb : ∀ i, i ≠ b → covered u X i (insert h (D ∪ L b)))
    (altc : ∀ i, i ≠ c → covered u X i (C c ∪ L c)) :
    improves u X := by
  classical
  have sa : A ⊆ C b := by rw [splitC];exact subset_union_left
  have sb : B ⊆ C b := by rw [splitC];exact subset_union_right
  have cb : C c ⊆ X b := by rw [xb];exact subset_union_left
  have lb : L b ⊆ X b := by rw [xb];exact subset_union_right
  have dc : D ⊆ X c := sd.trans (by rw [xc];exact subset_union_left)
  have lc : L c ⊆ X c := by rw [xc];exact subset_union_right
  have ba := sb.trans xa
  by_cases ha : EfxPriorityPool.val u a (L b) ≤ EfxPriorityPool.val u a B
  · have eq₁ : EfxPriorityPool.val u a (C a ∪ L b) =
        EfxPriorityPool.val u a (C a) + EfxPriorityPool.val u a (L b) := sum_union (P.cross _ _)
    have eq₂ : EfxPriorityPool.val u a (C a ∪ B) =
        EfxPriorityPool.val u a (C a) + EfxPriorityPool.val u a B :=
      sum_union ((P.cores _ _ ab).mono_right sb)
    apply efx_cyclic_fragment_return P hx hn many ab ac ad bc bd cd xb xc splitC sep st wa wd ca cdel
    intro g mem
    apply (cap g mem).trans
    rw [eq₁,eq₂];exact add_le_add le_rfl ha
  by_cases hb : EfxPriorityPool.val u b B ≤ EfxPriorityPool.val u b (L b)
  · have above : EfxPriorityPool.val u b A < EfxPriorityPool.val u b D := by
      have eqA : EfxPriorityPool.val u b (A ∪ T) =
          EfxPriorityPool.val u b A + EfxPriorityPool.val u b T :=
        sum_union ((P.cross _ _).mono sa st)
      have eqD : EfxPriorityPool.val u b (D ∪ T) =
          EfxPriorityPool.val u b D + EfxPriorityPool.val u b T :=
        sum_union ((P.cross _ _).mono sd st)
      have less := (le_of_not_gt lose).trans_lt take
      rw [eqA,eqD] at less
      exact lt_of_add_lt_add_right less
    have free (i) : h ∉ X i := (mem_filter.mp hg).2 i
    have wh : win u X b (insert h (D ∪ L b)) := by
      obtain ⟨W,sw,gw⟩ := P.ready b h hg
      apply lt_of_lt_of_le gw.2
      apply (EfxRot.mono P.pos b sw).trans
      have old : EfxPriorityPool.val u b (insert h (C b)) =
          u b h + EfxPriorityPool.val u b (C b) := sum_insert (fun bad => free a (xa bad))
      have new : EfxPriorityPool.val u b (insert h (D ∪ L b)) =
          u b h + EfxPriorityPool.val u b (D ∪ L b) :=
        sum_insert (fun bad => (mem_union.mp bad).elim
          (fun x => free c (dc x)) (fun x => free b (lb x)))
      have sumA : EfxPriorityPool.val u b (C b) =
          EfxPriorityPool.val u b A + EfxPriorityPool.val u b B := by
        rw [splitC];exact sum_union sep
      have sumD : EfxPriorityPool.val u b (D ∪ L b) =
          EfxPriorityPool.val u b D + EfxPriorityPool.val u b (L b) :=
        sum_union ((P.cross _ _).mono_left sd)
      rw [old,new,sumA,sumD];exact add_le_add le_rfl (add_le_add above.le hb)
    have dis : Disjoint (insert h (D ∪ L b)) (C c ∪ L c) := by
      apply disjoint_insert_left.mpr
      refine ⟨fun bad => (mem_union.mp bad).elim (fun x => free b (cb x))
        (fun x => free c (lc x)),?_⟩
      exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr
        ⟨(P.cores _ _ cd.symm).mono_left sd,(P.cross _ _).mono_left sd⟩,
        disjoint_union_right.mpr ⟨(P.cross _ _).symm,P.stocks _ _ bc⟩⟩
    refine efx_cyclic_duo P.pos hx bc dis ?_ ?_ wh (P.desire c) altb altc
    · intro j jb jc
      exact disjoint_insert_left.mpr ⟨free j,disjoint_union_left.mpr
        ⟨(hx.1 _ _ jc.symm).mono_left dc,(hx.1 _ _ jb.symm).mono_left lb⟩⟩
    intro j jb jc
    exact disjoint_union_left.mpr
      ⟨(hx.1 _ _ jb.symm).mono_left cb,(hx.1 _ _ jc.symm).mono_left lc⟩
  have diff : Disjoint (X a \ B) (L b) := (hx.1 _ _ ab).mono sdiff_subset lb
  have old (i) : EfxPriorityPool.val u i (X a \ B) + EfxPriorityPool.val u i B =
      EfxPriorityPool.val u i (X a) := sum_sdiff ba
  have new (i) : EfxPriorityPool.val u i (X a \ B ∪ L b) =
      EfxPriorityPool.val u i (X a \ B) + EfxPriorityPool.val u i (L b) := sum_union diff
  have changeA : win u X a (X a \ B ∪ L b) := by
    unfold win own
    rw [new,← old];exact add_lt_add_right (lt_of_not_ge ha) _
  have disCB : Disjoint (C c) B := (P.cores _ _ bc.symm).mono_right sb
  have changeB : win u X b (C c ∪ B) := by
    have before : own u X b =
        EfxPriorityPool.val u b (C c) + EfxPriorityPool.val u b (L b) := by
      unfold own;rw [xb];exact sum_union (P.cross _ _)
    have after : EfxPriorityPool.val u b (C c ∪ B) =
        EfxPriorityPool.val u b (C c) + EfxPriorityPool.val u b B := sum_union disCB
    unfold win
    rw [before,after];exact add_lt_add_right (lt_of_not_ge hb) _
  have dis : Disjoint (X a \ B ∪ L b) (C c ∪ B) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr
      ⟨(hx.1 _ _ ab).mono sdiff_subset cb,disjoint_sdiff_self_left⟩,
      disjoint_union_right.mpr ⟨(P.cross _ _).symm,((P.cross _ _).mono_left sb).symm⟩⟩
  refine efx_cyclic_duo P.pos hx ab dis ?_ ?_ changeA changeB ?_ coverb
  · intro j ja jb
    exact disjoint_union_left.mpr
      ⟨(hx.1 _ _ ja.symm).mono_left sdiff_subset,(hx.1 _ _ jb.symm).mono_left lb⟩
  · intro j ja jb
    exact disjoint_union_left.mpr
      ⟨(hx.1 _ _ jb.symm).mono_left cb,(hx.1 _ _ ja.symm).mono_left ba⟩
  intro i ia g hg'
  by_cases ib : i = b
  · subst i
    apply (EfxRot.mono P.pos b (erase_subset _ _)).trans
    apply le_trans _ (le_of_not_gt (ef b a))
    rw [new,← old];exact add_le_add le_rfl (lt_of_not_ge hb).le
  exact covera i ia ib g hg'
