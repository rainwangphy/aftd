import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AllocationIsEfc
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.PartialEfxEnvyFreeableFewLeftovers
import AFTD.Kb.GameTheoryEconomics.BinaryMarginalsExceptionalAgents
import AFTD.Kb.GameTheoryEconomics.CommonRankBelowTopEfxEnvyFreeable

/-!
# common_insertion_efc_envy_freeable

Topic: fair_division   Node: d2f2b8cb5c69

Provenance: original. Related work: OP-4563, IN-3118. Uses the partial market and tight cycles of partial_efx_envy_freeable_few_leftovers and binary_marginals_exceptional_agents, and the assignment argument in common_rank_below_top_efx_envy_freeable. Compare arXiv:1912.02797 and arXiv:2610.14994. Experiment 93100.

Fix positive natural n and c, any natural m and n normalized nonnegative monotone real valuations on subsets of m goods. Let H be a set of at most n times c goods. Consider all indexed menus of n pairwise disjoint bundles covering H, each bundle containing at most c elements of H, with fewer than n goods left unused. Assume the following for every such menu B, every unused good g outside H, and every real payment vector p such that each i weakly prefers its own bundle B_i with payment p_i to every B_j with payment p_j. After adding the same g to every bundle of B, there exists a possibly different real payment vector eliminating all envy with that same assignment of bundles. Then there is a complete allocation that is EF up to c+1 goods and envy-freeable by nonnegative subsidies. Moreover for each bundle there is a single subset of at most c+1 of its goods whose removal suffices for all observers at once before payments.
-/

namespace EfcInsertion
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

variable {n m : ℕ} {v : Fin n → Finset (Fin m) → ℝ}

/- The score of an extra good is the change in each recipient's paid utility
when that same good is offered on every original bundle. Match the extras
by these scores, allowing empty slots. -/
private lemma singletonMarket (hn : 0 < n) (P : Finset (Fin m)) (few : P.card ≤ n)
    (w : Fin n → Fin m → ℝ) :
    ∃ (D : Fin n → Finset (Fin m)) (p : Fin n → ℝ),
      (∀ j, D j ⊆ P) ∧ (∀ g ∈ P, ∃! j, g ∈ D j) ∧
      (∀ j, (D j).card ≤ 1) ∧
      ∀ i j, (∑ g ∈ D j, w i g) + p j ≤ (∑ g ∈ D i, w i g) + p i := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card P ≤ Fintype.card (Fin n) by
      simpa only [Fintype.card_coe,Fintype.card_fin] using few)
  let A (g : Fin m) := if h : g ∈ P then e ⟨g,h⟩ else (⟨0,hn⟩ : Fin n)
  let W := fun i (S : Finset (Fin m)) => ∑ g ∈ S ∩ P, w i g
  obtain ⟨π,p,_,paid⟩ := PersonalTop.reassign A W
  let D j := allocation_bundle A (π j) ∩ P
  have mem (j g) : g ∈ D j ↔ A g = π j ∧ g ∈ P := by simp [D,allocation_bundle]
  refine ⟨D,p,fun _ => inter_subset_right,?_,?_,paid⟩
  · intro g hg
    refine ⟨π.symm (A g),(mem _ _).mpr ⟨(π.apply_symm_apply _).symm,hg⟩,?_⟩
    intro j hj
    exact π.injective (((mem _ _).mp hj).1.symm.trans (π.apply_symm_apply _).symm)
  intro j
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨xj,xp⟩ := (mem _ _).mp hx
  obtain ⟨yj,yp⟩ := (mem _ _).mp hy
  have h := xj.trans yj.symm
  simp only [A,dif_pos xp,dif_pos yp] at h
  exact congrArg Subtype.val (e.injective h)

private lemma attach {B D : Fin n → Finset (Fin m)} (apart : Charity.Apart B)
    (sub : ∀ i, D i ⊆ Charity.pool B)
    (cover : ∀ g ∈ Charity.pool B, ∃! i, g ∈ D i) :
    ∃ A : Fin m → Fin n, ∀ i, allocation_bundle A i = B i ∪ D i := by
  have dis (i j) (ne : i ≠ j) : Disjoint (B i ∪ D i) (B j ∪ D j) := by
    refine disjoint_left.mpr ?_
    intro g h k
    rcases mem_union.mp h with h|h <;> rcases mem_union.mp k with k|k
    · exact disjoint_left.mp (apart i j ne) h k
    · exact disjoint_left.mp (Charity.apart_pool B i) (sub j k) h
    · exact disjoint_left.mp (Charity.apart_pool B j) (sub i h) k
    · exact ne ((cover g (sub i h)).unique h k)
  have all (g : Fin m) : ∃ j, g ∈ B j ∪ D j := by
    by_cases h : g ∈ univ.biUnion B
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      exact ⟨i,mem_union_left _ hi⟩
    obtain ⟨j,hj,_⟩ := cover g (mem_compl.mpr h)
    exact ⟨j,mem_union_right _ hj⟩
  choose A hA using all
  refine ⟨A,fun i => ?_⟩
  ext g
  constructor
  · intro h
    exact (mem_filter.mp h).2 ▸ hA g
  · intro h
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra ne
    exact disjoint_left.mp (dis _ _ ne) (hA g) h

/- Combine the comparison on each old column, or on the column with
its one new good, with the independent assignment of extras. -/
private lemma combine (hn : 0 < n) {A : Fin m → Fin n}
    {B D : Fin n → Finset (Fin m)} {p : Fin n → ℝ}
    (paid : ∀ i j, v i (B j) + p j ≤ v i (B i) + p i)
    (q : Fin m → Fin n → ℝ)
    (extended : ∀ g ∈ Charity.pool B, ∀ i j,
      v i (insert g (B j)) + q g j ≤ v i (insert g (B i)) + q g i)
    (sub : ∀ j, D j ⊆ Charity.pool B) (size : ∀ j, (D j).card ≤ 1)
    (fiber : ∀ j, allocation_bundle A j = B j ∪ D j)
    (u : Fin n → ℝ) (hu : ∀ i, u i = v i (B i) + p i)
    (w : Fin n → Fin m → ℝ)
    (hw : ∀ i g, w i g = v i (insert g (B i)) + q g i - u i)
    (r : Fin n → ℝ)
    (matchPay : ∀ i j, (∑ g ∈ D j, w i g) + r j ≤ (∑ g ∈ D i, w i g) + r i) :
    allocation_is_envy_freeable v A := by
  let U i := u i + (∑ g ∈ D i, w i g) + r i
  have step (i j) : v i (allocation_bundle A j) - v j (allocation_bundle A j) ≤
      (u i + ∑ g ∈ D j, w i g) - (u j + ∑ g ∈ D j, w j g) := by
    rw [fiber]
    rcases (D j).eq_empty_or_nonempty with e|⟨g,hg⟩
    · rw [e,union_empty,sum_empty,sum_empty,hu,hu]
      linarith only [paid i j]
    have e : D j = {g} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hg)
      (by simpa using size j)).symm
    have eq : B j ∪ D j = insert g (B j) := by ext x; simp [e]
    rw [eq,e,sum_singleton,sum_singleton,hw,hw]
    linarith only [extended g (sub j hg) i j]
  have pref (i j) : v i (allocation_bundle A j) - v j (allocation_bundle A j) ≤ U i - U j := by
    unfold U
    linarith only [step i j,matchPay i j]
  let charge i := v i (allocation_bundle A i) - U i
  obtain ⟨a,_,best⟩ := exists_max_image univ charge ⟨⟨0,hn⟩,mem_univ _⟩
  refine ⟨fun i => charge a - charge i,fun i => sub_nonneg.mpr (best i (mem_univ _)),?_⟩
  intro i j
  unfold charge
  linarith only [pref i j]

end
end EfcInsertion

namespace EfcReserve
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n m : ℕ}

structure Safe (q : ℕ) (v : Fin n → Finset (Fin m) → ℝ) (B : Fin n → Finset (Fin m))
    (u : Fin n → ℝ) : Prop where
  nn : ∀ i, 0 ≤ u i
  low : ∀ i, u i ≤ v i (B i)
  clears : ∀ i j, v i (B j) - u i ≤ v j (B j) - u j
  hide : ∀ j, ∃ R ⊆ B j, R.card ≤ q ∧ ∀ i, v i (B j \ R) ≤ u i

variable {q : ℕ} {v : Fin n → Finset (Fin m) → ℝ}
  {B : Fin n → Finset (Fin m)} {u : Fin n → ℝ}

/- The exceptional goods alone can be placed in blocks of size q.
Reassign the blocks and lower every paid utility by the largest subsidy. -/
private lemma start (hn : 0 < n) (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (H : Finset (Fin m)) (hs : H.card ≤ n * q) :
    ∃ B, Charity.Apart B ∧ Disjoint H (Charity.pool B) ∧ (∀ j, (B j ∩ H).card ≤ q) ∧ ∃ u, Safe q v B u := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card H ≤ Fintype.card (Fin n × Fin q) by
      simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] using hs)
  let A (g : Fin m) := if h : g ∈ H then (e ⟨g,h⟩).1 else (⟨0,hn⟩ : Fin n)
  obtain ⟨π,p,_,paid⟩ := PersonalTop.reassign A (fun i S => v i (S ∩ H))
  let D j := allocation_bundle A (π j) ∩ H
  have mem (j g) : g ∈ D j ↔ A g = π j ∧ g ∈ H := by simp [D,allocation_bundle]
  have size (j) : (D j).card ≤ q := by
    let f (x : D j) := (e ⟨x.val,((mem _ _).mp x.property).2⟩).2
    have inj : Function.Injective f := by
      intro x y eq
      obtain ⟨xj,xh⟩ := (mem _ _).mp x.property
      obtain ⟨yj,yh⟩ := (mem _ _).mp y.property
      have a := xj.trans yj.symm
      simp only [A,dif_pos xh,dif_pos yh] at a
      have b : e ⟨x.val,xh⟩ = e ⟨y.val,yh⟩ := Prod.ext a eq
      exact Subtype.ext (congrArg (fun z : H => z.val) (e.injective b))
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f inj
  change ∀ i j, v i (D j) + p j ≤ v i (D i) + p i at paid
  obtain ⟨k,_,mx⟩ := exists_max_image univ p ⟨⟨0,hn⟩,mem_univ _⟩
  let b i := v i (D i) + p i - p k
  have nn (i) : 0 ≤ b i := by
    unfold b
    linarith only [paid i k,(hv i).1,(hv i).2.2 _ (D k) (empty_subset _)]
  refine ⟨D,?_,?_,fun j => (card_le_card inter_subset_left).trans (size j),b,nn,?_,?_,?_⟩
  · intro i j ne
    exact disjoint_left.mpr fun _ hi hj => ne (π.injective
      (((mem _ _).mp hi).1.symm.trans ((mem _ _).mp hj).1))
  · apply disjoint_left.mpr
    intro x hx hy
    exact (mem_compl.mp hy) (mem_biUnion.mpr ⟨π.symm (A x),mem_univ _,
      (mem _ _).mpr ⟨(π.apply_symm_apply _).symm,hx⟩⟩)
  · intro i
    unfold b
    linarith only [mx i (mem_univ _)]
  · intro i j
    unfold b
    linarith only [paid i j]
  intro j
  refine ⟨D j,Subset.refl _,size j,fun i => ?_⟩
  rw [sdiff_self]
  change v i ∅ ≤ b i
  rw [(hv i).1]
  exact nn i


private lemma normalize (init : ∃ u, Safe q v B u) :
    ∃ u, Safe q v B u ∧ ∃ r : Fin n → ℕ, ∀ j, ¬ v j (B j) = u j →
      ∃ i, v i (B j) - u i = v j (B j) - u j ∧ r i < r j := by
  classical
  obtain ⟨w,h⟩ := init
  let C := fun i : Fin n => ({i} : Finset (Fin n))
  let f := fun (i : Fin n) (S : Finset (Fin n)) =>
    if S = ∅ then w i else ∑ j ∈ S, v i (B j)
  have e (i j) : f i (C j) = v i (B j) := by simp [f,C]
  have lower (i j) (g) (hg : g ∈ C j) : f i ((C j).erase g) = w i := by
    have eq : g = j := mem_singleton.mp hg
    simp [C,f,eq]
  have ok : Charity.OK f C w := by
    refine ⟨h.nn,fun i => (h.low i).trans (e i i).ge,?_,?_⟩
    · intro i j
      rw [e,e]
      linarith only [h.clears i j]
    exact fun i j g hg => (lower i j g hg).le
  obtain ⟨u,good,esc⟩ := Charity.bestNet f C ⟨w,ok⟩
  have inc (i) : w i ≤ u i :=
    (lower i i i (mem_singleton_self _)).ge.trans (good.2.2.2 i i i (mem_singleton_self _))
  refine ⟨u,⟨good.1,fun i => (good.2.1 i).trans (e i i).le,?_,?_⟩,?_⟩
  · intro i j
    have c := good.2.2.1 i j
    rw [e,e] at c
    linarith only [c]
  · intro j
    obtain ⟨R,hr,hc,low⟩ := h.hide j
    exact ⟨R,hr,hc,fun i => (low i).trans (inc i)⟩
  obtain ⟨r,down⟩ := Charity.rank (fun j => f j (C j) = u j)
    (fun j i => f i (C j) = u i + (f j (C j) - u j)) esc
  refine ⟨r,?_⟩
  intro j hj
  obtain ⟨i,eq,lt⟩ := down j (by rw [e]; exact hj)
  rw [e,e] at eq
  exact ⟨i,by linarith only [eq],lt⟩


private lemma exchange (hn : 0 < n) (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (r : Fin n → ℕ)
    (down : ∀ j, ¬ v j (B j) = u j →
      ∃ i, v i (B j) - u i = v j (B j) - u j ∧ r i < r j)
    (enough : n ≤ (Charity.pool B).card) :
    ∃ (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (g : Fin n → Fin m), S.Nonempty ∧
      (∀ j ∈ S, g j ∈ Charity.pool B ∧ v j (B j) = u j ∧ ExceptionalMarket.Offer v B u j (g j) (π j)) ∧
      (∀ j ∈ S, ∀ k ∈ S, g j = g k → j = k) ∧
      ∀ j, j ∉ S → v (π j) (B j) - u (π j) = v j (B j) - u j := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card (Charity.pool B) by simpa using enough)
  let g (j : Fin n) := (e j).val
  let Z j := v j (B j) = u j
  have next (j) : ∃ i, (Z j → ExceptionalMarket.Offer v B u j (g j) i) ∧
      (¬ Z j → v i (B j) - u i = v j (B j) - u j ∧ r i < r j) := by
    by_cases h : Z j
    · obtain ⟨i,hi⟩ := ExceptionalMarket.offer hv j h (g j)
      exact ⟨i,fun _ => hi,fun ne => (ne h).elim⟩
    obtain ⟨i,hi⟩ := down j h
    exact ⟨i,fun yes => (h yes).elim,fun _ => hi⟩
  choose f pos neg using next
  obtain ⟨s,π,⟨b,bs,bz⟩,hit,miss⟩ := Charity.rotate hn Z r f (fun j h => (neg j h).2)
  refine ⟨π,s.filter Z,g,⟨b,mem_filter.mpr ⟨bs,bz⟩⟩,?_,?_,?_⟩
  · intro j hj
    obtain ⟨js,z⟩ := mem_filter.mp hj
    rw [hit _ js]
    exact ⟨(e j).property,z,pos j z⟩
  · exact fun _ _ _ _ eq => e.injective (Subtype.ext eq)
  intro j hj
  by_cases js : j ∈ s
  · rw [hit _ js]
    exact (neg j (fun z => hj (mem_filter.mpr ⟨js,z⟩))).1
  rw [miss _ js]

lemma reserve (hn : 0 < n) (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (hq : 1 ≤ q) (H : Finset (Fin m)) (hs : H.card ≤ n * q) :
    ∃ B : Fin n → Finset (Fin m), Charity.Apart B ∧ Disjoint H (Charity.pool B) ∧ (∀ j, (B j ∩ H).card ≤ q) ∧
      (Charity.pool B).card < n ∧ ∃ u, Safe q v B u := by
  let F := univ.filter fun D : Fin n → Finset (Fin m) =>
    Charity.Apart D ∧ Disjoint H (Charity.pool D) ∧ (∀ j, (D j ∩ H).card ≤ q) ∧ ∃ u, Safe q v D u
  obtain ⟨D,init⟩ := start hn hv H hs
  obtain ⟨B,hB,minB⟩ := exists_min_image F (fun B => (Charity.pool B).card)
    ⟨D,mem_filter.mpr ⟨mem_univ _,init⟩⟩
  obtain ⟨apart,keep,thin,legal⟩ := (mem_filter.mp hB).2
  refine ⟨B,apart,keep,thin,?_,legal⟩
  by_contra! many
  obtain ⟨u,ok,r,down⟩ := normalize legal
  obtain ⟨π,S,g,active,win,inj,same⟩ := exchange hn hv r down many

  let D := fun j => if j ∈ S then insert (g j) (B j) else B j
  let C := fun i => D (π.symm i)
  have cp (j) : C (π j) = D j := by simp [C]
  have plus (j) (js : j ∈ S) : C (π j) = insert (g j) (B j) := by simp [cp,D,js]
  have rest (j) (js : j ∉ S) : C (π j) = B j := by simp [cp,D,js]
  have free (j) (js : j ∈ S) (k) : g j ∉ B k :=
    disjoint_left.mp (Charity.apart_pool B k) (win j js).1
  have test (j x) : x ∈ C (π j) ↔ (x = g j ∧ j ∈ S) ∨ x ∈ B j := by
    by_cases js : j ∈ S <;> simp [cp,D,js]
  have dc : Charity.Apart C := by
    intro i j ij
    obtain ⟨a,rfl⟩ := π.surjective i
    obtain ⟨b,rfl⟩ := π.surjective j
    have ab : a ≠ b := fun eq => ij (congrArg π eq)
    refine disjoint_left.mpr ?_
    intro x hx hy
    rcases (test a x).mp hx with ⟨eq,as'⟩|ha
    · rcases (test b x).mp hy with ⟨e,bs⟩|hb
      · exact ab (inj a as' b bs (eq.symm.trans e))
      exact free a as' b (eq ▸ hb)
    rcases (test b x).mp hy with ⟨eq,bs⟩|hb
    · exact free b bs a (eq ▸ ha)
    exact disjoint_left.mp (apart a b ab) ha hb
  have thinC (i) : (C i ∩ H).card ≤ q := by
    obtain ⟨j,rfl⟩ := π.surjective i
    apply le_trans _ (thin j)
    apply card_le_card
    intro y hy
    obtain ⟨h,hH⟩ := mem_inter.mp hy
    rcases (test j y).mp h with ⟨eq,js⟩|b
    · subst y
      exact (disjoint_left.mp keep hH (win j js).1).elim
    exact mem_inter.mpr ⟨b,hH⟩
  have good : Safe q v C u := by
    refine ⟨ok.nn,?_,?_,?_⟩
    · intro k
      obtain ⟨j,rfl⟩ := π.surjective k
      by_cases js : j ∈ S
      · rw [plus j js]; exact (win j js).2.2.1
      rw [rest j js]
      exact sub_nonneg.mp ((sub_nonneg.mpr (ok.low j)).trans (same j js).ge)
    · intro i k
      obtain ⟨j,rfl⟩ := π.surjective k
      by_cases js : j ∈ S
      · rw [plus j js]; exact (win j js).2.2.2.1 i
      rw [rest j js,same j js]
      exact ok.clears i j
    · intro k
      obtain ⟨j,rfl⟩ := π.surjective k
      by_cases js : j ∈ S
      · rw [plus j js]
        refine ⟨{g j},singleton_subset_iff.mpr (mem_insert_self _ _),by simpa using hq,fun i => ?_⟩
        rw [sdiff_singleton_eq_erase,erase_insert (free j js j)]
        linarith only [ok.clears i j,(win j js).2.1]
      rw [rest j js]
      exact ok.hide j
  have strict : Charity.pool C ⊂ Charity.pool B := by
    constructor
    · intro x hx
      refine mem_compl.mpr ?_
      intro a
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp a
      exact disjoint_left.mp (Charity.apart_pool C (π i)) hx ((test i _).mpr (Or.inr hi))
    intro back
    obtain ⟨j,js⟩ := active
    exact disjoint_left.mp (Charity.apart_pool C (π j)) (back (win j js).1)
      ((test j _).mpr (.inl ⟨rfl,js⟩))
  exact (card_lt_card strict).not_ge (minB C (mem_filter.mpr ⟨mem_univ _,dc,keep.mono_right strict.1,thinC,u,good⟩))


end
end EfcReserve
namespace EfcInsertion
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000

variable {n m : ℕ} {v : Fin n → Finset (Fin m) → ℝ}

private lemma fair {A : Fin m → Fin n} {B D : Fin n → Finset (Fin m)}
    {q : ℕ} {u : Fin n → ℝ}
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (ok : EfcReserve.Safe q v B u)
    (size : ∀ j, (D j).card ≤ 1) (fiber : ∀ j, allocation_bundle A j = B j ∪ D j) :
    ∀ j, ∃ R ⊆ allocation_bundle A j, R.card ≤ q+1 ∧
      ∀ i, v i (allocation_bundle A j \ R) ≤ v i (allocation_bundle A i) := by
  intro j
  rw [fiber]
  obtain ⟨R,hr,hc,light⟩ := ok.hide j
  refine ⟨R ∪ D j,union_subset_union hr (Subset.refl _),
    (card_union_le _ _).trans (Nat.add_le_add hc (size j)),fun i => ?_⟩
  have sub : (B j ∪ D j) \ (R ∪ D j) ⊆ B j \ R := by
    intro x hx
    obtain ⟨h,h'⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_union.mp h).resolve_right (fun he => h' (mem_union_right _ he)),
      fun he => h' (mem_union_left _ he)⟩
  rw [fiber]
  exact ((hv i).2.2 _ _ sub).trans ((light i).trans
    ((ok.low i).trans ((hv i).2.2 _ _ subset_union_left)))

end
end EfcInsertion

open Finset in
theorem common_insertion_efc_envy_freeable {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (c : ℕ) (hc : 1 ≤ c) (H : Finset (Fin m)) (hs : H.card ≤ n * c)
    (preserve : ∀ (B : Fin n → Finset (Fin m)) (g : Fin m), g ∉ H →
      (∀ j, (B j ∩ H).card ≤ c) →
      H ⊆ univ.biUnion B → ((univ.biUnion B)ᶜ).card < n →
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) → (∀ i, g ∉ B i) →
      ∀ p : Fin n → ℝ, (∀ i j, v i (B j) + p j ≤ v i (B i) + p i) →
      ∃ q : Fin n → ℝ, ∀ i j,
        v i (insert g (B j)) + q j ≤ v i (insert g (B i)) + q i) :
    ∃ A : Fin m → Fin n, allocation_is_efc (c+1) v A ∧ allocation_is_envy_freeable v A ∧
      ∀ j, ∃ R ⊆ allocation_bundle A j, R.card ≤ c+1 ∧
        ∀ i, v i (allocation_bundle A j \ R) ≤ v i (allocation_bundle A i) := by
  classical
  obtain ⟨B,apart,keep,thin,few,x,ok⟩ := EfcReserve.reserve hn hv hc H hs
  let p i := x i - v i (B i)
  have paid (i j) : v i (B j) + p j ≤ v i (B i) + p i := by
    unfold p
    linarith only [ok.clears i j]

  have ext (g : Fin m) : ∃ q : Fin n → ℝ, g ∈ Charity.pool B → ∀ i j,
      v i (insert g (B j)) + q j ≤ v i (insert g (B i)) + q i := by
    by_cases h : g ∈ Charity.pool B
    · obtain ⟨q,hq⟩ := preserve B g (fun hH => disjoint_left.mp keep hH h) thin
        (fun y hy => Classical.byContradiction fun a => disjoint_left.mp keep hy (mem_compl.mpr a)) few apart
        (fun j hj => disjoint_left.mp (Charity.apart_pool B j) h hj) p paid
      exact ⟨q,fun _ => hq⟩
    · exact ⟨fun _ => 0,fun a => (h a).elim⟩
  choose q hq using ext
  let u i := v i (B i) + p i
  let w i g := v i (insert g (B i)) + q g i - u i
  obtain ⟨D,r,sub,cover,size,matchPay⟩ :=
    EfcInsertion.singletonMarket hn (Charity.pool B) few.le w
  obtain ⟨A,fiber⟩ := EfcInsertion.attach apart sub cover
  have donePay := EfcInsertion.combine hn paid q hq sub size fiber u
    (fun _ => rfl) w (fun _ _ => rfl) r matchPay
  have cut := EfcInsertion.fair hv ok size fiber
  refine ⟨A,?_,donePay,cut⟩
  intro i j
  obtain ⟨R,hr,hc,low⟩ := cut j
  exact ⟨R,hr,hc,low i⟩
