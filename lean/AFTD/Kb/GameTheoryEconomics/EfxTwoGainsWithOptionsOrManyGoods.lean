import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxFailedCompletionFreePair
import AFTD.Kb.GameTheoryEconomics.EfxFailedCompletionTriangle
import AFTD.Kb.GameTheoryEconomics.EfxSeated
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationEraseOfMem
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# efx_two_gains_with_options_or_many_goods

Topic: fair_division   Node: c65196fa2186

Provenance: original. Related work: OP-7, IN-3744. Combine the simultaneous strict gains in efx_failed_completion_two_gains with two payment options for a winner in efx_failed_completion_free_pair. Compare arXiv:2002.05119 Section 4 and arXiv:2102.10654 Section 3. See experiments 98490, 98669, 98671, 98672. This strengthens the earlier size calculation in the draft efx_two_gains_or_three_large_sources, where no second option was required.

Let n be a positive number of agents, with strictly positive real item values on m goods and additive bundle values. Suppose X is a partial allocation with pairwise disjoint bundles. Write c_i for the value of X(i) to agent i. For every i and every distinct j and each item x in X(j), i values X(j) with x removed at most c_i. Assume that for every partial allocation Y with pairwise disjoint bundles, if every agent i values every one-item deletion of every Y bundle (including her own) at most c_i and values her Y bundle at least c_i, then every agent i values her Y bundle at most c_i and the total number of goods in the Y bundles is at most that in the X bundles. Let g be an unassigned good of X. Then at least one of the following alternatives holds. First, there exist an assignment of all goods and a distinguished agent e. Every agent i other than e is seated (i passes the EFX tests against all other bundles, including the one at e) and receives at least c_i. Some r different from e values both her assigned bundle and the bundle at e strictly above c_r, and r values the bundle at e strictly above every one-item deletion from each bundle at j other than e, including j=r. Also two agents a and b, distinct from each other and from e, receive strictly more than their respective c_a and c_b. There is no further distinctness requirement on r. Second, all of the following hold simultaneously in X. Every agent values her own bundle at least as much as every whole bundle. Every bundle contains at least two goods. At least 2n+3 goods are assigned. There is a set W of at least three agents whose bundles have total size at least three times the size of W.
-/

set_option maxHeartbeats 700000

namespace EfxCombo
open Finset EfxLocal
variable {n m : ℕ}

def achieves (u : Fin n → Fin m → ℝ) (X : EfxLocal.Table n m) : Prop :=
  ∃ (σ : Fin m → Fin n) (e : Fin n),
    (∀ i, i ≠ e → efx_seated u σ i ∧
      EfxLocal.v u i (X i) ≤ EfxLocal.v u i (bundle_of σ i)) ∧
    EfxFlow.pair u e X σ ∧ ∃ a b, a ≠ e ∧ b ≠ e ∧ a ≠ b ∧
      EfxLocal.v u a (X a) < EfxLocal.v u a (bundle_of σ a) ∧
      EfxLocal.v u b (X b) < EfxLocal.v u b (bundle_of σ b)

lemma seatSpare {u : Fin n → Fin m → ℝ} {X : EfxLocal.Table n m}
    (hu : ∀ i g, 0 < u i g) (hx : EfxLocal.valid u X)
    {g} (hg : EfxLocal.free X g) {z} (hz : EfxLocal.free X z) {e a b} (ea : e ≠ a) (eb : e ≠ b) (ab : a ≠ b)
    {A B : Finset (Fin m)}
    (sa : A ⊆ insert g (insert z (X e ∪ X a))) (sb : B ⊆ insert g (insert z (X e ∪ X a)))
    (left : ∃ y ∈ insert g (X e ∪ X a), y ∉ A ∧ y ∉ B)
    (ds : Disjoint A B) (oa : EfxLocal.ok u X A) (ob : EfxLocal.ok u X B)
    (wa : EfxLocal.v u a (X a) < EfxLocal.v u a A)
    (wb : EfxLocal.v u b (X b) < EfxLocal.v u b B) : achieves u X := by
  classical
  let Y : Table n m := fun i =>
    if i = e then ∅ else if i = a then A else if i = b then B else X i
  have ye : Y e = ∅ := by simp [Y]
  have ya : Y a = A := by simp [Y,ea.symm]
  have yb : Y b = B := by simp [Y,eb.symm,ab.symm]
  have old (i) (ie : i ≠ e) (ia : i ≠ a) (ib : i ≠ b) :
      Y i = X i := by simp [Y,ie,ia,ib]
  have away (i) (ie : i ≠ e) (ia : i ≠ a) (_ib : i ≠ b) :
      Disjoint (insert g (insert z (X e ∪ X a))) (X i) := by
    simp [disjoint_insert_left,hg i,hz i,disjoint_union_left,
      hx.1 e i ie.symm,hx.1 a i ia.symm]
  have apart (j) (ja : j ≠ a) : Disjoint A (Y j) := by
    by_cases je : j = e
    · subst j; simp [ye]
    by_cases jb : j = b
    · subst j; rw [yb]; exact ds
    rw [old j je ja jb]
    exact (away j je ja jb).mono_left sa
  have dy : is_partial_allocation Y := by
    intro i j ij
    by_cases ie : i = e
    · subst i; simp [ye]
    by_cases je : j = e
    · subst j; simp [ye]
    by_cases ia : i = a
    · subst i; rw [ya]; exact apart j ij.symm
    by_cases ja : j = a
    · subst j; rw [ya]; exact (apart i ia).symm
    by_cases ib : i = b
    · subst i; rw [yb,old j je ja ij.symm]
      exact (away j je ja ij.symm).mono_left sb
    rw [old i ie ia ib]
    by_cases jb : j = b
    · subst j; rw [yb]; exact ((away i ie ia ib).mono_left sb).symm
    rw [old j je ja jb]
    exact hx.1 i j ij
  have kept (i) (ie : i ≠ e) :
      EfxLocal.ok u X (Y i) ∧ EfxLocal.v u i (X i) ≤ EfxLocal.v u i (Y i) := by
    by_cases ia : i = a
    · subst i; rw [ya]; exact ⟨oa,wa.le⟩
    by_cases ib : i = b
    · subst i; rw [yb]; exact ⟨ob,wb.le⟩
    rw [old i ie ia ib]
    exact ⟨hx.2 i,le_rfl⟩
  obtain ⟨σ₀,_,same⟩ := EfxFlow.begin_seating e Y dy
  have base : EfxFlow.good u e Y σ₀ := by
    intro i ie
    rw [same i ie]
    refine ⟨le_rfl,fun j je => ?_⟩
    rw [same j je]
    intro x hx'
    exact ((kept j je).1 i x hx').trans (kept i ie).2
  have orig : EfxFlow.pair u e X σ₀ := by
    obtain ⟨z',zmem,na,nb⟩ := left
    let H := insert g (insert z (X e ∪ X a))
    have consume (x) (h : x ∈ H) (xa : x ∉ A) (xb : x ∉ B) :
        x ∈ bundle_of σ₀ e := by
      by_contra out
      have ne : σ₀ x ≠ e := fun eq => out (mem_filter.mpr ⟨mem_univ _,eq⟩)
      have hit : x ∈ Y (σ₀ x) := by rw [← same _ ne];simp [bundle_of]
      by_cases eq : σ₀ x = a
      · rw [eq,ya] at hit;exact xa hit
      by_cases eq' : σ₀ x = b
      · rw [eq',yb] at hit;exact xb hit
      rw [old _ ne eq eq'] at hit
      exact disjoint_left.mp (away _ ne eq eq') h hit
    have sep : Disjoint H (X b) := by
      simp [H,disjoint_insert_left,hg b,hz b,disjoint_union_left,hx.1 e b eb,hx.1 a b ab]
    have ex : z' ∈ H := (insert_subset_insert _ (subset_insert _ _)) zmem
    have sub : X b ⊆ bundle_of σ₀ e := by
      intro t ht
      have he : σ₀ t = e := by
        by_contra ne
        have hit : t ∈ Y (σ₀ t) := by rw [← same _ ne];simp [bundle_of]
        by_cases eq : σ₀ t = a
        · rw [eq,ya] at hit;exact disjoint_left.mp sep (sa hit) ht
        by_cases eq' : σ₀ t = b
        · rw [eq',yb] at hit;exact disjoint_left.mp sep (sb hit) ht
        rw [old _ ne eq eq'] at hit
        exact disjoint_left.mp (hx.1 _ _ eq') hit ht
      exact mem_filter.mpr ⟨mem_univ _,he⟩
    have grow : v u b (X b) < v u b (bundle_of σ₀ e) :=
      sum_lt_sum_of_subset sub (consume z' ex na nb) (disjoint_left.mp sep ex) (hu b z') (fun y _ _ => (hu b y).le)
    refine ⟨b,eb.symm,by rw [same b eb.symm,yb]; exact wb,grow,?_⟩
    intro i ie x h
    rw [same i ie] at h ⊢
    exact ((kept i ie).1 b x h).trans_lt grow
  let F := univ.filter fun σ => EfxFlow.good u e Y σ ∧ EfxFlow.pair u e X σ
  obtain ⟨σ,hσ,opt⟩ := F.exists_max_image
    (fun σ => ∑ i ∈ univ.erase e, EfxLocal.v u i (bundle_of σ i))
    ⟨σ₀,mem_filter.mpr ⟨mem_univ _,base,orig⟩⟩
  have good := (mem_filter.mp hσ).2.1
  have done : ∀ i, i ≠ e → efx_seated u σ i := by
    by_contra no
    obtain ⟨ρ,hρ,⟨l,le,wl,el,del⟩,ge,c,ce,lt⟩ := EfxFlow.step u e Y hu σ good no
    apply not_lt_of_ge (opt ρ (mem_filter.mpr ⟨mem_univ _,hρ,l,le,(kept l le).2.trans_lt wl,(kept l le).2.trans_lt el,del⟩))
    exact sum_lt_sum (fun i hi => ge i (mem_erase.mp hi).1)
      ⟨c,mem_erase.mpr ⟨ce,mem_univ _⟩,lt⟩
  refine ⟨σ,e,fun i ie => ⟨done i ie,(kept i ie).2.trans (good i ie).1⟩,
    (mem_filter.mp hσ).2.2,a,b,ea.symm,eb.symm,ab,?_,?_⟩
  · have ha := (good a ea.symm).1
    rw [ya] at ha
    exact wa.trans_le ha
  · have hb := (good b eb.symm).1
    rw [yb] at hb
    exact wb.trans_le hb

lemma seat {u : Fin n → Fin m → ℝ} {X : EfxLocal.Table n m}
    (hu : ∀ i g, 0 < u i g) (hx : EfxLocal.valid u X)
    {g} (hg : EfxLocal.free X g) {e a b} (ea : e ≠ a) (eb : e ≠ b) (ab : a ≠ b)
    {A B : Finset (Fin m)}
    (sa : A ⊆ insert g (X e ∪ X a)) (sb : B ⊆ insert g (X e ∪ X a))
    (left : ∃ y ∈ insert g (X e ∪ X a), y ∉ A ∧ y ∉ B)
    (ds : Disjoint A B) (oa : EfxLocal.ok u X A) (ob : EfxLocal.ok u X B)
    (wa : EfxLocal.v u a (X a) < EfxLocal.v u a A)
    (wb : EfxLocal.v u b (X b) < EfxLocal.v u b B) : achieves u X := by
  exact seatSpare hu hx hg hg ea eb ab
    (sa.trans (subset_insert _ _)) (sb.trans (subset_insert _ _)) left ds oa ob wa wb

end EfxCombo


namespace EfxCombo
open Finset

lemma count {n : ℕ} (S : Finset (Fin n)) (f : Fin n → Fin n) (c t : Fin n → ℕ)
    (hs : S.Nonempty) (hf : ∀ i ∈ S, f i ∈ S)
    (hne : ∀ i ∈ S, f i ≠ i) (h2 : ∀ i ∈ S, f (f i) ≠ i)
    (hc : ∀ i, 2 ≤ c i) (hit : ∀ i ∈ S, 3 + t (f i) ≤ t i + c (f i)) :
    (2 * n + 3 ≤ ∑ i, c i) ∧ ∃ W ⊆ S, 3 ≤ W.card ∧ 3 * W.card ≤ ∑ i ∈ W, c i := by
  classical
  let pool := S.powerset.filter fun C => C.Nonempty ∧ ∀ i ∈ C, f i ∈ C
  have seed : S ∈ pool := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hs, hf⟩
  obtain ⟨C, hC, least⟩ := pool.exists_min_image card ⟨S, seed⟩
  obtain ⟨cs, nonempty, closed⟩ := mem_filter.mp hC
  have sub : C ⊆ S := mem_powerset.mp cs
  have inside : C.image f ⊆ C := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact closed i hi
  obtain ⟨a, ha⟩ := nonempty
  have image_mem : C.image f ∈ pool := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (inside.trans sub),
      ⟨f a, mem_image_of_mem f ha⟩, ?_⟩
    exact fun i hi => mem_image_of_mem f (inside hi)
  have cycle : C.image f = C := eq_of_subset_of_card_le inside (least _ image_mem)
  have inj : Set.InjOn f (↑C : Set (Fin n)) := card_image_iff.mp (congrArg card cycle)
  have cycle_sum (w : Fin n → ℕ) : (∑ i ∈ C, w (f i)) = ∑ i ∈ C, w i := by
    calc
      _ = ∑ i ∈ C.image f, w i := (sum_image inj).symm
      _ = _ := by rw [cycle]
  have size : 3 ≤ C.card := by
    have fa := closed a ha
    have ffa := closed _ fa
    have triple : ({f (f a), f a, a} : Finset (Fin n)) ⊆ C := by
      simp [insert_subset_iff, ha, fa, ffa]
    have fresh : f (f a) ∉ ({f a, a} : Finset (Fin n)) := by
      simp [hne (f a) (sub fa), h2 a (sub ha)]
    have diff : f a ∉ ({a} : Finset (Fin n)) := by simp [hne a (sub ha)]
    have bound := card_le_card triple
    rw [card_insert_of_notMem fresh, card_insert_of_notMem diff, card_singleton] at bound
    exact bound
  have cost : (∑ i ∈ C, (3 + t (f i))) ≤ ∑ i ∈ C, (t i + c (f i)) :=
    sum_le_sum fun i hi => hit i (sub hi)
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, cycle_sum t, cycle_sum c] at cost
  have rest : 2 * (univ \ C).card ≤ ∑ i ∈ univ \ C, c i := by
    simpa [mul_comm] using (sum_le_sum (s := univ \ C) (f := fun _ => (2 : ℕ)) (g := c)
      (fun i _ => hc i))
  have total := sum_sdiff (f := c) (subset_univ C)
  have number := card_sdiff_add_card_eq_card (subset_univ C)
  rw [card_univ, Fintype.card_fin] at number
  exact ⟨by omega, C, sub, size, by omega⟩

end EfxCombo


namespace EfxCombo
open EfxLocal Finset
variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {X : Table n m} {g : Fin m}
def unenvied (u : Fin n → Fin m → ℝ) (X : Table n m) (p : Fin n) :=
  ∀ i, v u i (X p) ≤ v u i (X i)

lemma missed (hu : ∀ i g, 0 < u i g) (hg : free X g) (i) {T}
    (gt : g ∈ T) (lost : v u i T ≤ v u i (X i)) : ∃ x ∈ X i, x ∉ T := by
  apply not_subset.mp
  intro sub
  have lt : v u i (X i) < v u i (insert g (X i)) := by
    unfold EfxLocal.v additive_valuation
    rw [sum_insert (hg i)]
    exact lt_add_of_pos_left _ (hu i g)
  exact lt.not_ge ((EfxLocal.mono u (fun i x => (hu i x).le) i (insert_subset gt sub)).trans lost)

lemma quiet (hu : ∀ i g, 0 < u i g) (hx : valid u X) (opt : peak u X)
    (hg : free X g) (no : ¬ achieves u X) (i) : unenvied u X i := by
  intro j
  by_contra! envy
  have ij : i ≠ j := by rintro rfl; exact lt_irrefl _ envy
  obtain ⟨T,ht,⟨k,win⟩,ot,reject⟩ := EfxLocal.demand u X (fun i x => (hu i x).le) hx opt j hg
  have jk : j ≠ k := by rintro rfl; exact win.not_ge reject
  have ds : Disjoint (X i) T := by
    apply Disjoint.mono_right ht
    simp [disjoint_insert_right,hg i,hx.1 i j ij]
  by_cases ik : i = k
  · subst k
    exact EfxLocal.two u X hx opt ij.symm hg (subset_union_right.trans (subset_insert _ _))
      (ht.trans (insert_subset_insert _ subset_union_left)) ds (hx.2 _) ot envy.le win
  have proper : ¬ insert g (X j) ⊆ T := by
    intro all
    have lt : v u j (X j) < v u j (insert g (X j)) := by
      unfold EfxLocal.v additive_valuation
      rw [sum_insert (hg j)]
      exact lt_add_of_pos_left _ (hu j g)
    exact lt.not_ge ((EfxLocal.mono u (fun i x => (hu i x).le) _ all).trans reject)
  obtain ⟨x,xj,xt⟩ := not_subset.mp proper
  by_cases xg : g ∈ T
  · have x' := (mem_insert.mp xj).resolve_left (fun ex => xt (ex.symm ▸ xg))
    exact no (seat hu hx hg ij ik jk
      (subset_union_left.trans (subset_insert _ _))
      (ht.trans (insert_subset_insert _ subset_union_right))
      ⟨x,mem_insert_of_mem (mem_union_right _ x'),disjoint_left.mp (hx.1 j i ij.symm) x',xt⟩ ds (hx.2 _) ot envy win)
  have ti : T ⊆ X j := fun y hy =>
    (mem_insert.mp (ht hy)).resolve_left (fun eq => xg (eq ▸ hy))
  have alt : ∃ y ∈ insert g (X i ∪ X j), y ∉ X i ∧ y ∉ T :=
    ⟨g,mem_insert_self _ _,hg i,xg⟩
  exact no (seat hu hx hg ij ik jk
    (subset_union_left.trans (subset_insert _ _))
    (ht.trans (insert_subset_insert _ subset_union_right)) alt ds
    (hx.2 _) ot envy win)

lemma hasPair (hu : ∀ i g, 0 < u i g) (hx : valid u X) (opt : peak u X)
    (hg : free X g) (no : ¬ achieves u X) (i : Fin n) : 2 ≤ (X i).card := by
  obtain ⟨T,ht,⟨j,win⟩,_,reject⟩ := EfxLocal.demand u X (fun i x => (hu i x).le) hx opt i hg
  have gt : g ∈ T := by
    by_contra h
    have ti : T ⊆ X i := fun y hy => (mem_insert.mp (ht hy)).resolve_left (fun eq => h (eq ▸ hy))
    exact win.not_ge ((EfxLocal.mono u (fun i x => (hu i x).le) _ ti).trans (quiet hu hx opt hg no i j))
  have singleton : ok u X {g} := by
    intro j x hxg
    rw [mem_singleton.mp hxg,erase_singleton]
    exact EfxLocal.mono u (fun i y => (hu i y).le) j (empty_subset _)
  have proper : T ⊂ insert g (X i) := by
    refine ⟨ht,fun rev => ?_⟩
    have lt : v u i (X i) < v u i (insert g (X i)) := by
      unfold EfxLocal.v additive_valuation
      rw [sum_insert (hg i)]
      exact lt_add_of_pos_left _ (hu i g)
    exact lt.not_ge ((EfxLocal.mono u (fun i x => (hu i x).le) _ rev).trans reject)
  have size : 1 < T.card := by
    have ss : ({g} : Finset (Fin m)) ⊂ T := by
      refine ⟨singleton_subset_iff.mpr gt,fun h => ?_⟩
      have lt := win.trans_le (EfxLocal.mono u (fun i x => (hu i x).le) _ h)
      exact lt.not_ge (EfxLocal.single u X hx opt j hg (by simp) singleton lt.le).1
    simpa only [card_singleton] using card_lt_card ss
  have h := card_lt_card proper
  rw [card_insert_of_notMem (hg i)] at h
  omega

lemma crossCost (hu : ∀ i g, 0 < u i g) (hx : valid u X) (opt : peak u X)
    (hg : free X g) (no : ¬ achieves u X) {i j k} (ij : i ≠ j) (jk : j ≠ k)
    (hi : unenvied u X i) (hj : unenvied u X j)
    {T U} (ht : T ⊆ insert g (X i)) (hU : U ⊆ insert g (X j))
    (gt : g ∈ T) (gU : g ∈ U)
    (ou : ok u X U)
    (wi : v u i T ≤ v u i (X i)) (wj : v u j U ≤ v u j (X j))
    (wt : v u j (X j) < v u j T) (wu : v u k (X k) < v u k U) :
    k ≠ i ∧ 3 + U.card ≤ T.card + (X j).card := by
  classical
  let C := (X j \ U) ∪ T.erase g
  obtain ⟨sub,price⟩ := EfxLocal.exchange u X ij.symm hx hg hU ht gU gt
  have win : v u j (X j) < v u j C := by dsimp [C];linarith [price j]
  have dis : Disjoint C U := by
    refine disjoint_union_left.mpr ⟨Finset.sdiff_disjoint,disjoint_left.mpr ?_⟩
    intro x ha hb
    have xi := (mem_insert.mp (ht (mem_erase.mp ha).2)).resolve_left (mem_erase.mp ha).1
    have xj := (mem_insert.mp (hU hb)).resolve_left (mem_erase.mp ha).1
    exact disjoint_left.mp (hx.1 i j ij) xi xj
  have u2 : U ⊆ insert g (X j ∪ X i) := hU.trans (insert_subset_insert _ subset_union_left)
  obtain ⟨z,zi,zt⟩ := missed hu hg i gt wi
  have gz : z ≠ g := fun eq => hg i (eq ▸ zi)
  have zj : z ∉ X j := disjoint_left.mp (hx.1 i j ij) zi
  have zu : z ∉ U := fun h => zj ((mem_insert.mp (hU h)).resolve_left gz)
  have zc : z ∉ C := by simp [C,zj,zt]
  have ki : k ≠ i := by
    intro eq
    subst k
    obtain ⟨B,bc,⟨b,wb⟩,ob⟩ := EfxLocal.minimal u X (D:=C) ⟨j,win⟩
    have bj : b ≠ j := by
      intro e
      subst b
      exact EfxLocal.two u X hx opt ij.symm hg ((bc.trans sub).trans (subset_insert _ _))
        u2 (dis.mono_left bc) ob ou wb.le wu
    have bi : b ≠ i := by
      intro e
      subst b
      have gt' : v u i (X i) < v u i C :=
        wb.trans_le (EfxLocal.mono u (fun i g => (hu i g).le) _ bc)
      dsimp [C] at gt'
      linarith [price i,hj i]
    exact no (seat hu hx hg ij.symm bj.symm bi.symm u2
      ((bc.trans sub).trans (subset_insert _ _))
      ⟨z,mem_insert_of_mem (mem_union_right _ zi),zu,fun h => zc (bc h)⟩
      (dis.mono_left bc).symm ou ob wu wb)
  have cannot : ¬ ok u X C := by
    intro oc
    have rev : X j ∪ X i ⊆ X i ∪ X j := by rw [union_comm]
    exact no (seat hu hx hg ij ki.symm jk
      ((sub.trans rev).trans (subset_insert _ _))
      (u2.trans (insert_subset_insert _ rev))
      ⟨z,mem_insert_of_mem (mem_union_left _ zi),zc,zu⟩ dis oc ou win wu)
  have size : 3 ≤ C.card := by
    by_contra small
    apply cannot
    intro b z hz
    have atMost : (C.erase z).card ≤ 1 := by have := card_erase_lt_of_mem hz; omega
    by_cases h : C.erase z ⊆ X j
    · exact (EfxLocal.mono u (fun i g => (hu i g).le) _ h).trans (hj b)
    by_cases h' : C.erase z ⊆ X i
    · exact (EfxLocal.mono u (fun i g => (hu i g).le) _ h').trans (hi b)
    obtain ⟨x,hx,xj⟩ := not_subset.mp h
    obtain ⟨y,hy,yi⟩ := not_subset.mp h'
    have ne : x ≠ y := by
      rintro rfl
      exact (mem_union.mp (sub (mem_erase.mp hx).2)).elim xj yi
    exact (atMost.not_gt (one_lt_card.mpr ⟨x,hx,y,hy,ne⟩)).elim
  have cu := card_union_of_disjoint dis
  have cover : C ∪ U ⊆ T ∪ X j := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · rcases mem_union.mp h with h|h
      · exact mem_union_right _ (mem_sdiff.mp h).1
      exact mem_union_left _ (mem_erase.mp h).2
    rcases mem_insert.mp (hU h) with eq|h
    · exact mem_union_left _ (eq.symm ▸ gt)
    exact mem_union_right _ h
  exact ⟨ki,by have := (card_le_card cover).trans (card_union_le _ _); omega⟩

end EfxCombo
open Finset EfxLocal EfxCombo

theorem efx_two_gains_with_options_or_many_goods {n m : ℕ} (hn : 0 < n)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 < u i g)
    (X : Fin n → Finset (Fin m)) (hd : is_partial_allocation X)
    (hs : ∀ i j, i ≠ j → ∀ x ∈ X j, additive_valuation (u i) ((X j).erase x) ≤
      additive_valuation (u i) (X i))
    (hmax : ∀ Y : Fin n → Finset (Fin m), is_partial_allocation Y →
      (∀ i j, ∀ x ∈ Y j, additive_valuation (u i) ((Y j).erase x) ≤ additive_valuation (u i) (X i)) →
      (∀ i, additive_valuation (u i) (X i) ≤ additive_valuation (u i) (Y i)) →
      (∀ i, additive_valuation (u i) (Y i) ≤ additive_valuation (u i) (X i)) ∧
      (∑ i, (Y i).card) ≤ ∑ i, (X i).card)
    (g : Fin m) (hg : ∀ i, g ∉ X i) :
    (∃ (σ : Fin m → Fin n) (e : Fin n), (∀ i, i ≠ e → efx_seated u σ i ∧
      additive_valuation (u i) (X i) ≤ additive_valuation (u i) (bundle_of σ i)) ∧
      (∃ r, r ≠ e ∧
        additive_valuation (u r) (X r) < additive_valuation (u r) (bundle_of σ r) ∧
        additive_valuation (u r) (X r) < additive_valuation (u r) (bundle_of σ e) ∧
        ∀ j, j ≠ e → ∀ y ∈ bundle_of σ j,
          additive_valuation (u r) ((bundle_of σ j).erase y) < additive_valuation (u r) (bundle_of σ e)) ∧
      ∃ a b, a ≠ e ∧ b ≠ e ∧ a ≠ b ∧
        additive_valuation (u a) (X a) < additive_valuation (u a) (bundle_of σ a) ∧
        additive_valuation (u b) (X b) < additive_valuation (u b) (bundle_of σ b)) ∨
    ((∀ i j, additive_valuation (u i) (X j) ≤ additive_valuation (u i) (X i)) ∧
      (∀ i, 2 ≤ (X i).card) ∧
      (2 * n + 3 ≤ ∑ i, (X i).card) ∧ ∃ W : Finset (Fin n), 3 ≤ W.card ∧
      3 * W.card ≤ ∑ i ∈ W, (X i).card) := by
  classical
  have hx : EfxLocal.valid u X := by
    refine ⟨hd,fun j i x h => ?_⟩
    by_cases ij : i = j
    · subst j
      unfold EfxLocal.v
      rw [additive_valuation_erase_of_mem _ _ _ h]
      exact sub_le_self _ (hu _ _).le
    exact hs _ _ ij _ h
  have opt : EfxLocal.peak u X := fun Y d fit =>
    hmax Y d (fun i j => fit j i)
  by_cases done : EfxCombo.achieves u X
  · exact Or.inl done
  right
  have hnneg (i g) := (hu i g).le
  have chooseT (i) : ∃ (T : Finset (Fin m)) (a : Fin n), T ⊆ insert g (X i) ∧
      ok u X T ∧ v u i T ≤ v u i (X i) ∧ v u a (X a) < v u a T := by
    obtain ⟨T,st,⟨a,aw⟩,ot,le⟩ := EfxLocal.demand u X hnneg hx opt i hg
    exact ⟨T,a,st,ot,le,aw⟩
  choose T f sub fit lost won using chooseT
  have diff (i) : f i ≠ i := by
    intro eq
    have w := won i
    rw [eq] at w
    exact w.not_ge (lost i)
  have quiet := EfxCombo.quiet hu hx opt hg done
  have fresh (i) := quiet (f i)
  let S := univ.filter (EfxCombo.unenvied u X)
  have fs (i) : f i ∈ S := mem_filter.mpr ⟨mem_univ _,fresh i⟩
  have used (i) (hi : i ∈ S) : g ∈ T i := by
    by_contra h
    have ti : T i ⊆ X i := by
      intro y hy
      exact (mem_insert.mp (sub i hy)).resolve_left (fun eq => h (eq ▸ hy))
    exact (won i).not_ge ((EfxLocal.mono u hnneg _ ti).trans ((mem_filter.mp hi).2 (f i)))
  have bounds (i) (hi : i ∈ S) : f (f i) ≠ i ∧
      3 + (T (f i)).card ≤ (T i).card + (X (f i)).card :=
    EfxCombo.crossCost hu hx opt hg done (diff i).symm (diff (f i)).symm
      (mem_filter.mp hi).2 (fresh i) (sub i) (sub (f i)) (used i hi) (used _ (fs i))
      (fit _) (lost _) (lost _) (won _) (won _)
  obtain ⟨size,W,_,sz,cost⟩ := EfxCombo.count S f (fun i => (X i).card) (fun i => (T i).card)
    ⟨_,fs ⟨0,hn⟩⟩ (fun i _ => fs i) (fun i _ => diff i) (fun i hi => (bounds i hi).1)
    (EfxCombo.hasPair hu hx opt hg done) (fun i hi => (bounds i hi).2)
  exact ⟨fun i j => quiet j i,EfxCombo.hasPair hu hx opt hg done,size,W,sz,cost⟩
