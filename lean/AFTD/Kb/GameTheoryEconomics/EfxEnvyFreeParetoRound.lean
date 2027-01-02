import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxThreeSpareShape
import AFTD.Kb.GameTheoryEconomics.FiniteEnvyCycleImprovement
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# efx_envy_free_pareto_round

Topic: fair_division   Node: ca127575c074

Provenance: helper lemma. OP-7, IN-3999. Completion route from efx_three_spare_shape using finite_envy_cycle_improvement. Compare arXiv:2612.45371 Theorems 9 and 11 and the restrictions in arXiv:2612.11073.

For any number n of agents with nonnegative additive values, take an envy-free partial allocation with at most n unassigned goods. Assume it is Pareto efficient among all partial allocations with the same multiset of bundle sizes, allowing different unused goods and arbitrary permutations of the sizes. It extends to complete EFX without moving any assigned good, with at most one new good per agent.
-/

set_option maxHeartbeats 1300000
namespace EfxRound
open Finset EfxTwin
variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {X : Fin n → Bag m} {U D : Bag m}
  {R : Finset (Fin n)} {g : Fin m}

def FullEff (u : Fin n → Fin m → ℝ) (X : Fin n → Bag m) (D : Bag m) :=
  ∀ (Y : Fin n → Bag m) (p : Equiv.Perm (Fin n)), is_partial_allocation Y →
    (∀ i, Y i ⊆ D) → (∀ i, (Y i).card = (X (p i)).card) →
    (∀ i, EfxTwin.V (u i) (X i) ≤ EfxTwin.V (u i) (Y i)) →
    ∀ i, EfxTwin.V (u i) (Y i) ≤ EfxTwin.V (u i) (X i)

def Calm (u : Fin n → Fin m → ℝ) (X : Fin n → Bag m) :=
  ∀ i j, EfxTwin.V (u i) (X j) ≤ EfxTwin.V (u i) (X i)

lemma FullEff.cheap (opt : FullEff u X D) (dis : is_partial_allocation X) (sub : ∀ i, X i ⊆ D)
    (gd : g ∈ D) (free : ∀ i, g ∉ X i) (i : Fin n) (x) (xi : x ∈ X i) : u i g ≤ u i x := by
  by_contra! lt
  let Y := fun a => if a = i then insert g ((X i).erase x) else X a
  have win : EfxTwin.V (u i) (X i) < EfxTwin.V (u i) (Y i) := by
    have z : g ∉ (X i).erase x := fun t => free i (mem_erase.mp t).2
    simp only [Y,if_pos rfl,EfxTwin.V,additive_valuation,sum_insert z]
    rw [← sum_erase_add _ (u i) xi,add_comm]
    exact add_lt_add_left lt _
  refine win.not_ge (opt Y (Equiv.refl _) ?_ ?_ ?_ ?_ i)
  · intro a b ab
    have d := dis a b ab
    simp only [Y]
    split_ifs with ha hb hb
    · exact (ab (ha.trans hb.symm)).elim
    · subst a
      exact disjoint_insert_left.mpr ⟨free b,d.mono_left (erase_subset _ _)⟩
    · subst b
      exact disjoint_insert_right.mpr ⟨free a,d.mono_right (erase_subset _ _)⟩
    exact d
  · intro a
    simp only [Y]
    split
    · exact insert_subset gd ((erase_subset _ _).trans (sub i))
    exact sub a
  · intro a
    by_cases ai : a = i
    · subst a
      have z : g ∉ (X i).erase x := fun t => free i (mem_erase.mp t).2
      simpa only [Y,if_pos rfl,Equiv.refl_apply,card_insert_of_notMem z] using card_erase_add_one xi
    simp [Y,ai]
  · intro a
    by_cases ai : a = i
    · subst a;exact win.le
    simp [Y,ai]

lemma FullEff.stable (opt : FullEff u X D) (dis : is_partial_allocation X) (sub : ∀ i, X i ⊆ D)
    (non : R.Nonempty) (x : ↥R → Fin m) (hx : ∀ i : ↥R, x i ∈ X i) :
    ∃ j : ↥R, ∀ i : ↥R, EfxTwin.V (u i) ((X j).erase (x j)) ≤
      EfxTwin.V (u i) ((X i).erase (x i)) := by
  classical
  let : Nonempty ↥R := non.to_subtype
  by_contra! bad
  obtain ⟨p,weak,z,strict⟩ := finite_envy_cycle_improvement
    (fun i j : ↥R => EfxTwin.V (u i) ((X j).erase (x j))) bad
  let q : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype p
  let K : Fin n → Bag m := fun i => if e : i ∈ R then {x ⟨i,e⟩} else ∅
  let L := fun i => X i \ K i
  have ks (i) : K i ⊆ X i := by
    unfold K
    split
    · exact singleton_subset_iff.mpr (hx _)
    exact empty_subset _
  have ls (i) : L i ⊆ X i := sdiff_subset
  have dl (i j) : Disjoint (K i) (L j) := by
    by_cases e : i = j
    · subst j
      exact disjoint_left.mpr fun _ t l => (mem_sdiff.mp l).2 t
    exact (dis i j e).mono (ks i) (ls j)
  let Y := fun i => K i ∪ L (q i)
  have di : is_partial_allocation Y := by
    intro i j ne
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr
      ⟨(dis i j ne).mono (ks i) (ks j),dl i _⟩,disjoint_union_right.mpr
      ⟨(dl j _).symm,(dis _ _ (q.injective.ne ne)).mono (ls _) (ls _)⟩⟩
  have inD (i) : Y i ⊆ D := union_subset ((ks i).trans (sub _)) ((ls _).trans (sub _))
  have qp (i : ↥R) : q i = (p i).val := Equiv.Perm.ofSubtype_apply_of_mem p i.property
  have qf (i) (e : i ∉ R) : q i = i := Equiv.Perm.ofSubtype_apply_of_not_mem p e
  have cut (i : ↥R) : L i = (X i).erase (x i) := by ext a; simp [L,K,i.property, and_comm]
  have sz (i) : (Y i).card = (X (q i)).card := by
    have same : (K i).card = (K (q i)).card := by
      by_cases e : i ∈ R
      · have eq := qp ⟨i,e⟩
        simp only at eq
        rw [eq]
        simp [K,e]
      rw [qf i e]
    unfold Y
    rw [card_union_of_disjoint (dl _ _),same]
    unfold L
    rw [card_sdiff_of_subset (ks _)]
    have := card_le_card (ks (q i))
    omega
  have val (i) : EfxTwin.V (u i) (Y i) = EfxTwin.V (u i) (K i) + EfxTwin.V (u i) (L (q i)) :=
    sum_union (dl _ _)
  have old (i) : EfxTwin.V (u i) (X i) = EfxTwin.V (u i) (K i) + EfxTwin.V (u i) (L i) := by
    rw [add_comm]
    exact (sum_sdiff (ks i) (f := u i)).symm
  have le (i) : EfxTwin.V (u i) (X i) ≤ EfxTwin.V (u i) (Y i) := by
    rw [old,val]
    apply add_le_add le_rfl
    by_cases e : i ∈ R
    · let r : ↥R := ⟨i,e⟩
      change EfxTwin.V (u r) (L r) ≤ EfxTwin.V (u r) (L (q r))
      rw [qp,cut,cut]
      exact weak r
    rw [qf i e]
  have inv := opt Y q di inD sz le z
  rw [val,old,qp,cut,cut] at inv
  exact (add_lt_add_right strict _).not_ge inv

lemma FullEff.choose (opt : FullEff u X D) (dis : is_partial_allocation X)
    (sub : ∀ i, X i ⊆ D) (ef : Calm u X) (non : R.Nonempty) :
    ∃ j ∈ R, ∀ i ∈ R, ∀ g ∈ D, (∀ a, g ∉ X a) → Pass (u i) (X i) (insert g (X j)) := by
  classical
  by_contra! bad
  unfold Pass at bad
  push Not at bad
  have step (j : ↥R) : ∃ x ∈ X j, ∃ i : ↥R, ∀ y ∈ X i,
      EfxTwin.V (u i) ((X i).erase y) < EfxTwin.V (u i) ((X j).erase x) := by
    obtain ⟨i,hi,g,gd,free,x,hx,win⟩ := bad j j.property
    have ne : x ≠ g := by
      rintro rfl
      rw [erase_insert (free _)] at win
      exact win.not_ge (ef _ _)
    have xj := (mem_insert.mp hx).resolve_left ne
    refine ⟨x,xj,⟨i,hi⟩,?_⟩
    intro y hy
    have small := opt.cheap dis sub gd free i y hy
    rw [erase_insert_of_ne ne.symm] at win
    have eq : EfxTwin.V (u i) (insert g ((X j).erase x)) =
        u i g + EfxTwin.V (u i) ((X j).erase x) :=
      sum_insert (fun h => free j (mem_erase.mp h).2)
    rw [eq] at win
    change EfxTwin.V (u i) ((X i).erase y) < EfxTwin.V (u i) ((X j).erase x)
    have yy : EfxTwin.V (u i) ((X i).erase y) + u i y = EfxTwin.V (u i) (X i) := sum_erase_add _ _ hy
    linarith only [yy,small,win]
  choose x hx hi using step
  obtain ⟨j,hj⟩ := opt.stable dis sub non x hx
  obtain ⟨i,lt⟩ := hi j
  exact (lt _ (hx i)).not_ge (hj i)

/-- All bonus sets have size at most one. Agents with no turn get the empty set. -/
def Round (u : Fin n → Fin m → ℝ) (X : Fin n → Bag m) (R : Finset (Fin n))
    (U : Bag m) (B : Fin n → Bag m) :=
  is_partial_allocation B ∧ (∀ i, B i ⊆ U) ∧ (∀ i, (B i).card ≤ 1) ∧
  (∀ i, i ∉ R → B i = ∅) ∧ (∀ g ∈ U, ∃ i, g ∈ B i) ∧
  ∀ i ∈ R, ∀ j, ∀ g ∈ B j, Pass (u i) (X i) (insert g (X j)) ∨
    ∃ b ∈ B i, u i g ≤ u i b

lemma run (opt : FullEff u X D) (dis : is_partial_allocation X) (sub : ∀ i, X i ⊆ D)
    (ef : Calm u X) (pool : U ⊆ D) (free : ∀ i, Disjoint U (X i)) (cnt : U.card ≤ R.card) :
    ∃ B, Round u X R U B := by
  classical
  induction U using Finset.strongInductionOn generalizing R with
  | _ U ih =>
    by_cases empty : U = ∅
    · subst U
      refine ⟨fun _ => ∅,?_⟩
      simp [Round,is_partial_allocation]
    have ne := nonempty_iff_ne_empty.mpr empty
    obtain ⟨s,sr,safe⟩ := opt.choose dis sub ef (card_pos.mp ((card_pos.mpr ne).trans_le cnt))
    obtain ⟨g,gu,top⟩ := U.exists_max_image (u s) ne
    have small : (U.erase g).card ≤ (R.erase s).card := by
      rw [card_erase_of_mem gu,card_erase_of_mem sr]
      omega
    obtain ⟨B,db,sb,cb,out,every,prev⟩ := ih (U.erase g) (erase_ssubset gu)
      ((erase_subset _ _).trans pool) (fun i => (free i).mono_left (erase_subset _ _)) small
    have old : B s = ∅ := out _ (notMem_erase _ _)
    have lost (i) : g ∉ B i := fun e => (mem_erase.mp (sb i e)).1 rfl
    let C := fun i => if i = s then ({g} : Bag m) else B i
    have cs : C s = {g} := if_pos rfl
    have other (i) (e : i ≠ s) : C i = B i := if_neg e
    refine ⟨C,?_,?_,?_,?_,?_,?_⟩
    · intro i j ij
      by_cases a : i = s
      · subst i
        rw [cs,other j ij.symm]
        exact disjoint_singleton_left.mpr (lost _)
      rw [other _ a]
      by_cases b : j = s
      · subst j
        rw [cs]
        exact disjoint_singleton_right.mpr (lost _)
      rw [other _ b]
      exact db _ _ ij
    · intro i
      by_cases e : i = s
      · rw [e,cs];exact singleton_subset_iff.mpr gu
      rw [other _ e]
      exact (sb i).trans (erase_subset _ _)
    · intro i
      by_cases e : i = s
      · simp only [e,cs,card_singleton,le_refl]
      rw [other _ e];exact cb _
    · intro i h
      rw [other i (fun e => h (e.symm ▸ sr))]
      exact out _ (fun z => h (mem_erase.mp z).2)
    · intro b bu
      by_cases eq : b = g
      · exact ⟨s,by simp [cs,eq]⟩
      obtain ⟨i,bi⟩ := every _ (mem_erase.mpr ⟨eq,bu⟩)
      have e : i ≠ s := by rintro rfl;rw [old] at bi;exact notMem_empty _ bi
      exact ⟨i,by rw [other _ e];exact bi⟩
    intro i ir j b bj
    by_cases js : j = s
    · rw [js,cs,mem_singleton] at bj
      subst b;subst j
      exact .inl (safe i ir g (pool gu) (fun a => disjoint_left.mp (free a) gu))
    rw [other _ js] at bj
    by_cases eq : i = s
    · subst i
      exact .inr ⟨g,by simp [cs],top b (mem_erase.mp (sb j bj)).2⟩
    rw [other _ eq]
    exact prev i (mem_erase.mpr ⟨eq,ir⟩) j b bj

lemma finishRound (hu : ∀ i g, 0 ≤ u i g)
    (ef : Calm u X) (dis : is_partial_allocation X) (free : ∀ i, Disjoint U (X i))
    (B : Fin n → Bag m) (r : Round u X univ U B) :
    is_partial_allocation (fun i => X i ∪ B i) ∧
    ∀ i j, Pass (u i) (X i ∪ B i) (X j ∪ B j) := by
  have sep (i j) : Disjoint (B i) (X j) := (free j).mono_left (r.2.1 i)
  refine ⟨fun i j ne => disjoint_union_left.mpr ⟨disjoint_union_right.mpr
    ⟨dis _ _ ne,(sep j i).symm⟩,disjoint_union_right.mpr ⟨sep i j,r.1 _ _ ne⟩⟩,?_⟩
  intro i j
  have mono {A C : Bag m} (s : A ⊆ C) : EfxTwin.V (u i) A ≤ EfxTwin.V (u i) C :=
    sum_le_sum_of_subset_of_nonneg s (fun t _ _ => hu i t)
  have up := mono (show X i ⊆ X i ∪ B i from subset_union_left)
  by_cases e : B j = ∅
  · rw [e,union_empty]
    exact fun x _ => (mono (erase_subset x _)).trans ((ef i j).trans up)
  have card := r.2.2.1 j
  have nz := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  obtain ⟨g,hg⟩ := card_eq_one.mp (show (B j).card = 1 by omega)
  rw [hg,union_comm (X j),singleton_union]
  rcases r.2.2.2.2.2 i (mem_univ i) j g (by simp [hg]) with ok|⟨b,bi,le⟩
  · exact fun x hx => (ok _ hx).trans up
  have nj := disjoint_left.mp (sep j j) (show g ∈ B j by simp [hg])
  have ni := disjoint_left.mp (sep i i) bi
  have sub : insert b (X i) ⊆ X i ∪ B i :=
    insert_subset (mem_union_right _ bi) subset_union_left
  intro x _
  apply (mono (erase_subset _ _)).trans
  apply le_trans _ (mono sub)
  unfold EfxTwin.V additive_valuation
  rw [sum_insert nj,sum_insert ni]
  exact add_le_add le (ef _ _)

end EfxRound
open EfxRound EfxTwin Finset

theorem efx_envy_free_pareto_round {m n : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (X : Fin n → Bag m) (U : Bag m)
    (dis : is_partial_allocation X) (ef : Calm u X)
    (free : ∀ i, Disjoint U (X i)) (full : ∀ g, g ∈ U ∨ ∃ i, g ∈ X i)
    (cnt : U.card ≤ n) (opt : FullEff u X univ) :
    ∃ σ, is_efx_goods u σ ∧ ∀ i, X i ⊆ bundle_of σ i ∧ (bundle_of σ i \ X i).card ≤ 1 := by
  classical
  obtain ⟨B,r⟩ := run opt dis (fun _ => subset_univ _) ef (subset_univ _) free
    (show U.card ≤ (univ : Finset (Fin n)).card by simpa using cnt)
  obtain ⟨dx,h⟩ := finishRound hu ef dis free B r
  have all (g) : ∃ i, g ∈ X i ∪ B i := by
    rcases full g with gu|⟨i,gi⟩
    · obtain ⟨i,gi⟩ := r.2.2.2.2.1 g gu
      exact ⟨i,mem_union_right _ gi⟩
    exact ⟨i,mem_union_left _ gi⟩
  choose σ hs using all
  have eq (i) : bundle_of σ i = X i ∪ B i := by
    ext g
    constructor
    · intro hg
      have hh := (mem_filter.mp hg).2
      exact hh ▸ hs g
    intro hg
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra hn
    exact disjoint_left.mp (dx _ _ hn) (hs g) hg
  refine ⟨σ,?_,?_⟩
  · intro i j _ g hg
    rw [eq] at hg
    rw [eq,eq]
    exact h _ _ g hg
  intro i
  rw [eq]
  exact ⟨subset_union_left,(card_le_card (show (X i ∪ B i) \ X i ⊆ B i from
    fun _ t => (mem_union.mp (mem_sdiff.mp t).1).resolve_left (mem_sdiff.mp t).2)).trans (r.2.2.1 i)⟩
