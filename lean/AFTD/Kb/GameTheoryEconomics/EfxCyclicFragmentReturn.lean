import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxPriorityDoubleInsertion
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.EfxCyclicResidualMatch
import AFTD.Kb.GameTheoryEconomics.EfxCyclicOfferDecomposition

/-!
# efx_cyclic_fragment_return

Topic: fair_division   Node: 7d8ca4224533

Provenance: helper lemma. OP-7, IN-3667, line 3. Three alternatives found from the mixed-core example in experiments 96162 and 96172. Compare arXiv:2102.10654, Sections 3–4.

Suppose n ≥ 5, the starting table is partial EFX, the cores and stocks satisfy EfxRot.Parts and at least n−4 goods are spare. Take distinct a,b,c,d with X b = C c ∪ L b and X c = C d ∪ L c. Split C b into disjoint A and B, and take T inside L d. Agent a wants C a with B and d wants A with T strictly. All outsiders to each new bundle cover its deletions at old utilities, allowing a to use her new utility when looking at d. Then there is a partial EFX change strictly benefiting everyone whose seat changes.
-/

namespace EfxRot
open Finset EfxReach EfxPriorityPool
variable {n m : ℕ}
def covered (u : Fin n → Fin m → ℝ) (X : Table n m) (i : Fin n) (A : Bag m) : Prop :=
  ∀ g ∈ A, EfxPriorityPool.val u i (A.erase g) ≤ own u X i
def improves (u : Fin n → Fin m → ℝ) (X : Table n m) : Prop :=
  ∃ Z, pass u Z ∧ (∀ i, Z i = X i ∨ win u X i (Z i)) ∧ ∃ i, win u X i (Z i)
end EfxRot
open Finset EfxReach EfxPriorityPool EfxRot
set_option maxHeartbeats 2000000

theorem efx_cyclic_fragment_return {n m : ℕ} {u : Fin n → Fin m → ℝ}
    {X C L : Table n m} (P : Parts u X C L) (hx : pass u X)
    (hn : 5 ≤ n) (many : n ≤ (spare X).card + 4)
    {a b c d : Fin n} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (xb : X b = C c ∪ L b) (xc : X c = C d ∪ L c)
    {A B T : Bag m} (splitC : C b = A ∪ B) (sep : Disjoint A B) (st : T ⊆ L d)
    (wa : win u X a (C a ∪ B)) (wd : win u X d (A ∪ T))
    (ca : ∀ i, i ≠ a → covered u X i (C a ∪ B))
    (cdel : ∀ i, i ≠ a → i ≠ d → covered u X i (A ∪ T))
    (cap : ∀ g ∈ A ∪ T, EfxPriorityPool.val u a ((A ∪ T).erase g) ≤
        EfxPriorityPool.val u a (C a ∪ B)) : improves u X := by
  classical
  let S : Finset (Fin n) := {a,b,c,d}
  let Y (i) := if i = a then C a ∪ B else if i = d then A ∪ T else X i
  have ya : Y a = C a ∪ B := if_pos rfl
  have yd : Y d = A ∪ T := by simp [Y,ad.symm]
  have fix (i) (ia : i ≠ a) (id : i ≠ d) : Y i = X i := by simp [Y,ia,id]
  have yb : Y b = C c ∪ L b := (fix _ ab.symm bd).trans xb
  have yc : Y c = C d ∪ L c := (fix _ ac.symm cd).trans xc
  have gain (i) : Y i = X i ∨ win u X i (Y i) := by
    by_cases ia : i = a
    · subst i;rw [ya];exact Or.inr wa
    by_cases id : i = d
    · subst i;rw [yd];exact Or.inr wd
    exact Or.inl (fix _ ia id)
  have up (i) : own u X i ≤ own u Y i := by
    rcases gain i with h|h
    · unfold own;rw [h]
    exact h.le
  have test (i) : EfxPriorityPool.safe u Y (Y i) := by
    intro j g hg
    by_cases ji : j = i
    · subst j;exact EfxRot.mono P.pos _ (erase_subset _ _)
    by_cases ia : i = a
    · subst i;rw [ya] at hg ⊢;exact (ca j ji g hg).trans (up j)
    by_cases id : i = d
    · subst i;rw [yd] at hg ⊢
      by_cases ja : j = a
      · subst j;unfold own;rw [ya];exact cap g hg
      exact (cdel j ja ji g hg).trans (up j)
    rw [fix i ia id] at hg ⊢
    exact (hx.2 j i g hg).trans (up j)
  have sa : A ⊆ C b := by rw [splitC];exact subset_union_left
  have sb : B ⊆ C b := by rw [splitC];exact subset_union_right
  have suba : Y a ⊆ C a ∪ C b := by rw [ya];exact union_subset_union (Subset.refl _) sb
  have subd : Y d ⊆ C b ∪ L d := by rw [yd];exact union_subset_union sa st
  have mab : Disjoint (Y a) (Y b) := by
    rw [yb];apply Disjoint.mono_left suba
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨P.cores _ _ ac,P.cross _ _⟩,
      disjoint_union_right.mpr ⟨P.cores _ _ bc,P.cross _ _⟩⟩
  have mac : Disjoint (Y a) (Y c) := by
    rw [yc];apply Disjoint.mono_left suba
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨P.cores _ _ ad,P.cross _ _⟩,
      disjoint_union_right.mpr ⟨P.cores _ _ bd,P.cross _ _⟩⟩
  have mad : Disjoint (Y a) (Y d) := by
    rw [ya,yd]
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr
      ⟨(P.cores _ _ ab).mono_right sa,(P.cross _ _).mono_right st⟩,
      disjoint_union_right.mpr ⟨sep.symm,(P.cross _ _).mono sb st⟩⟩
  have mbc : Disjoint (Y b) (Y c) := by
    rw [fix b ab.symm bd,fix c ac.symm cd];exact hx.1 _ _ bc
  have mbd : Disjoint (Y b) (Y d) := by
    rw [yb];apply Disjoint.mono_right subd
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨P.cores _ _ bc.symm,P.cross _ _⟩,
      disjoint_union_right.mpr ⟨(P.cross _ _).symm,P.stocks _ _ bd⟩⟩
  have mcd : Disjoint (Y c) (Y d) := by
    rw [yc];apply Disjoint.mono_right subd
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨P.cores _ _ bd.symm,P.cross _ _⟩,
      disjoint_union_right.mpr ⟨(P.cross _ _).symm,P.stocks _ _ cd⟩⟩
  have separate (i) (hi : i ∈ S) (j) (hj : j ∈ S) (ne : i ≠ j) : Disjoint (Y i) (Y j) := by
    simp only [S,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;>
      first | exact (ne rfl).elim | assumption | exact mab.symm | exact mac.symm |
        exact mad.symm | exact mbc.symm | exact mbd.symm | exact mcd.symm
  have free (i) (hi : i ∈ S) :
      Disjoint (Y i) (spare X) ∧ ∀ j ∉ S, Disjoint (Y i) (C j) := by
    simp only [S,mem_insert,mem_singleton] at hi
    constructor
    · rcases hi with rfl|rfl|rfl|rfl
      · exact (disjoint_union_left.mpr ⟨P.freeC _, P.freeC _⟩).mono_left suba
      · rw [yb];exact disjoint_union_left.mpr ⟨P.freeC _,P.freeL _⟩
      · rw [yc];exact disjoint_union_left.mpr ⟨P.freeC _,P.freeL _⟩
      exact (disjoint_union_left.mpr ⟨P.freeC _,P.freeL _⟩).mono_left subd
    intro j hj
    simp only [S,mem_insert,mem_singleton,not_or] at hj
    rcases hi with rfl|rfl|rfl|rfl
    · exact (disjoint_union_left.mpr ⟨P.cores _ _ (Ne.symm hj.1),
        P.cores _ _ (Ne.symm hj.2.1)⟩).mono_left suba
    · rw [yb];exact disjoint_union_left.mpr ⟨P.cores _ _ (Ne.symm hj.2.2.1),(P.cross _ _).symm⟩
    · rw [yc];exact disjoint_union_left.mpr ⟨P.cores _ _ (Ne.symm hj.2.2.2),(P.cross _ _).symm⟩
    exact (disjoint_union_left.mpr ⟨P.cores _ _ (Ne.symm hj.2.1),(P.cross _ _).symm⟩).mono_left subd
  have sz : S.card = 4 := by simp [S,ab,ac,ad,bc,bd,cd]
  have fixed (i) (hi : i ∉ S) : Y i = X i := by
    simp only [S,mem_insert,mem_singleton,not_or] at hi
    exact fix i hi.1 hi.2.2.2
  obtain ⟨Z,hz,weak,w,_⟩ := efx_cyclic_residual_match P Y S (spare X)
    (Subset.refl _) (by omega) (by omega) fixed (fun i _ => gain i)
    (fun i _ => test i) separate free
  exact ⟨Z,hz,weak,w⟩
