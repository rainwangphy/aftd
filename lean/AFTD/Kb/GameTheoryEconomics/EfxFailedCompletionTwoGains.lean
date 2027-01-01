import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxFailedCompletionFreePair
import AFTD.Kb.GameTheoryEconomics.EfxFailedCompletionTriangle
import AFTD.Kb.GameTheoryEconomics.EfxSeated
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# efx_failed_completion_two_gains

Topic: fair_division   Node: 8e5d68c21726

Provenance: original. Related work: OP-7, IN-3744. Extend the one-gain conclusion of efx_failed_completion_free_pair at a partial Pareto maximum. Compare arXiv:2002.05119 Section 4, arXiv:2102.10654 Section 3 and arXiv:2612.45371 Theorem 11. Experiments 98386, 98387, 98403, 98413, 98449, 98450, 98452 and 98490. See pair-cut.md in the campaign.

Consider n agents and m goods with strictly positive real item values, summed within bundles. Fix any designated agent p. Let X be a partial allocation with pairwise disjoint bundles. For any agent i let c_i be the value of X(i) to i. Suppose for every distinct i,j and every g in X(j), i values X(j) with g removed at most c_i. Assume there is no assignment of all goods satisfying EFX and giving every agent i value at least c_i. Then there exist an assignment of all goods and an agent e distinct from p such that every i distinct from e is seated (passes EFX against every other bundle, including that of e) and receives at least c_i, and there are two distinct agents a,b each different from e receiving strictly more than c_a and c_b respectively. The designated agent p may be among these two.
-/

set_option maxHeartbeats 700000

namespace EfxDouble
open Finset EfxLocal
variable {n m : ℕ}

def achieves (p : Fin n) (u : Fin n → Fin m → ℝ) (X : EfxLocal.Table n m) : Prop :=
  ∃ (σ : Fin m → Fin n) (e : Fin n), e ≠ p ∧
    (∀ i, i ≠ e → efx_seated u σ i ∧
      EfxLocal.v u i (X i) ≤ EfxLocal.v u i (bundle_of σ i)) ∧
    ∃ a b, a ≠ e ∧ b ≠ e ∧ a ≠ b ∧
      EfxLocal.v u a (X a) < EfxLocal.v u a (bundle_of σ a) ∧
      EfxLocal.v u b (X b) < EfxLocal.v u b (bundle_of σ b)

lemma seat {p : Fin n} {u : Fin n → Fin m → ℝ} {X : EfxLocal.Table n m}
    (hu : ∀ i g, 0 < u i g) (hx : EfxLocal.valid u X)
    {g} (hg : EfxLocal.free X g) {e a b} (ep : e ≠ p) (ea : e ≠ a) (eb : e ≠ b) (ab : a ≠ b)
    {A B : Finset (Fin m)}
    (sa : A ⊆ insert g (X e ∪ X a ∪ X b)) (sb : B ⊆ insert g (X e ∪ X a ∪ X b))
    (ds : Disjoint A B) (oa : EfxLocal.ok u X A) (ob : EfxLocal.ok u X B)
    (wa : EfxLocal.v u a (X a) < EfxLocal.v u a A)
    (wb : EfxLocal.v u b (X b) < EfxLocal.v u b B) : achieves p u X := by
  classical
  let Y : Table n m := fun i =>
    if i = e then ∅ else if i = a then A else if i = b then B else X i
  have ye : Y e = ∅ := by simp [Y]
  have ya : Y a = A := by simp [Y,ea.symm]
  have yb : Y b = B := by simp [Y,eb.symm,ab.symm]
  have old (i) (ie : i ≠ e) (ia : i ≠ a) (ib : i ≠ b) :
      Y i = X i := by simp [Y,ie,ia,ib]
  have away (i) (ie : i ≠ e) (ia : i ≠ a) (ib : i ≠ b) :
      Disjoint (insert g (X e ∪ X a ∪ X b)) (X i) := by
    simp [disjoint_insert_left,hg i,disjoint_union_left,
      hx.1 e i ie.symm,hx.1 a i ia.symm,hx.1 b i ib.symm]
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
  let F := univ.filter (EfxFlow.good u e Y)
  obtain ⟨σ,hσ,opt⟩ := F.exists_max_image
    (fun σ => ∑ i ∈ univ.erase e, EfxLocal.v u i (bundle_of σ i))
    ⟨σ₀,mem_filter.mpr ⟨mem_univ _,base⟩⟩
  have good := (mem_filter.mp hσ).2
  have done : ∀ i, i ≠ e → efx_seated u σ i := by
    by_contra no
    obtain ⟨ρ,hρ,_,ge,c,ce,lt⟩ := EfxFlow.step u e Y hu σ good no
    apply not_lt_of_ge (opt ρ (mem_filter.mpr ⟨mem_univ _,hρ⟩))
    exact sum_lt_sum (fun i hi => ge i (mem_erase.mp hi).1)
      ⟨c,mem_erase.mpr ⟨ce,mem_univ _⟩,lt⟩
  refine ⟨σ,e,ep,fun i ie => ⟨done i ie,(kept i ie).2.trans (good i ie).1⟩,
    a,b,ea.symm,eb.symm,ab,?_,?_⟩
  · have ha := (good a ea.symm).1
    rw [ya] at ha
    exact wa.trans_le ha
  · have hb := (good b eb.symm).1
    rw [yb] at hb
    exact wb.trans_le hb

variable {p : Fin n} {u : Fin n → Fin m → ℝ} {X : Table n m} {g : Fin m}
def unenvied (u : Fin n → Fin m → ℝ) (X : Table n m) (p : Fin n) :=
  ∀ i, v u i (X p) ≤ v u i (X i)

lemma quiet (hu : ∀ i g, 0 < u i g) (hx : valid u X) (opt : peak u X)
    (hg : free X g) (no : ¬ achieves p u X) (i) (ip : i ≠ p) : unenvied u X i := by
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
  exact no (seat hu hx hg ip ij ik jk
    ((subset_union_left.trans subset_union_left).trans (subset_insert _ _))
    (ht.trans (insert_subset_insert _ (subset_union_right.trans subset_union_left))) ds
    (hx.2 _) ot envy win)


lemma noReturn (hu : ∀ i g, 0 < u i g) (hx : valid u X) (opt : peak u X)
    (hg : free X g) (no : ¬ achieves p u X) {i j} (ij : i ≠ j) (jp : j ≠ p)
    {T U} (ht : T ⊆ insert g (X i)) (hU : U ⊆ insert g (X j))
    (ot : ok u X T) (ou : ok u X U)
    (wi : v u i T ≤ v u i (X i)) (wj : v u j U ≤ v u j (X j))
    (wt : v u j (X j) < v u j T) (wu : v u i (X i) < v u i U) : False := by
  have hj := quiet hu hx opt hg no j jp
  have gt : g ∈ T := by
    by_contra h
    have ti : T ⊆ X i := fun y hy =>
      (mem_insert.mp (ht hy)).resolve_left (fun eq => h (eq ▸ hy))
    have ds : Disjoint T U := by
      apply Disjoint.mono ti hU
      simp [disjoint_insert_right,hg i,hx.1 i j ij]
    exact EfxLocal.two u X hx opt ij.symm hg
      (ht.trans (insert_subset_insert _ subset_union_right))
      (hU.trans (insert_subset_insert _ subset_union_left)) ds ot ou wt.le wu
  have gU : g ∈ U := by
    by_contra h
    have uj : U ⊆ X j := fun y hy =>
      (mem_insert.mp (hU hy)).resolve_left (fun eq => h (eq ▸ hy))
    exact wu.not_ge ((EfxLocal.mono u (fun i x => (hu i x).le) _ uj).trans (hj i))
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
  have sub3 := (insert_subset_insert g (subset_union_left (s₁:=X j ∪ X i) (s₂:=X b)))
  exact no (seat hu hx hg jp ij.symm bj.symm bi.symm (u2.trans sub3)
    (((bc.trans sub).trans (subset_insert _ _)).trans sub3) (dis.mono_left bc).symm ou ob wu wb)

lemma atPeak (p : Fin n) (hu : ∀ i g, 0 < u i g) (hx : valid u X)
    (opt : peak u X) (hg : free X g) : achieves p u X := by
  classical
  by_contra no
  have hnneg (i g) := (hu i g).le
  have chooseT (i) : ∃ (T : Finset (Fin m)) (a : Fin n), T ⊆ insert g (X i) ∧
      ok u X T ∧ v u i T ≤ v u i (X i) ∧ v u a (X a) < v u a T := by
    obtain ⟨T,st,⟨a,aw⟩,ot,le⟩ := EfxLocal.demand u X hnneg hx opt i hg
    exact ⟨T,a,st,ot,le,aw⟩
  choose T f sub fit lost won using chooseT
  have diff (i) : i ≠ f i := by
    intro eq
    have w := won i
    rw [←eq] at w
    exact w.not_ge (lost i)

  have never (i) (ip : f i ≠ p) : f (f i) ≠ i := by
    intro eq
    have w := won (f i)
    rw [eq] at w
    exact noReturn hu hx opt hg no (diff i) ip (sub i) (sub _) (fit _) (fit _)
      (lost _) (lost _) (won i) w
  let i := f p
  let j := f i
  let k := f j
  have ip : i ≠ p := (diff p).symm
  have jp : j ≠ p := never p ip
  have ij : i ≠ j := diff i
  have jk : j ≠ k := diff j
  have ik : i ≠ k := (never i jp).symm
  have gj : g ∈ T j := by
    by_contra h
    have ti : T j ⊆ X j := fun y hy =>
      (mem_insert.mp (sub j hy)).resolve_left (fun eq => h (eq ▸ hy))
    exact (won j).not_ge ((EfxLocal.mono u hnneg _ ti).trans (quiet hu hx opt hg no j jp k))
  have left : ¬ X j ⊆ T j := by
    intro all
    have lt : v u j (X j) < v u j (insert g (X j)) := by
      unfold EfxLocal.v additive_valuation
      rw [sum_insert (hg j)]
      exact lt_add_of_pos_left _ (hu j g)
    exact lt.not_ge ((EfxLocal.mono u hnneg j (insert_subset gj all)).trans (lost j))
  obtain ⟨y,yj,yt⟩ := not_subset.mp left
  have yk := disjoint_left.mp (hx.1 j k jk) yj
  have better : v u k (X k) < v u k (insert y (X k)) := by
    unfold EfxLocal.v additive_valuation
    rw [sum_insert yk]
    exact lt_add_of_pos_left _ (hu k y)
  obtain ⟨B,bc,⟨a,win⟩,ob⟩ := EfxLocal.minimal u X (D:=insert y (X k)) ⟨k,better⟩
  have bs : B ⊆ X j ∪ X k := bc.trans (insert_subset (mem_union_left _ yj) subset_union_right)
  by_cases ak : a = k
  · subst a
    have ds : Disjoint (T i) B := by
      apply Disjoint.mono (sub i) bs
      simp [disjoint_insert_left,hg j,hg k,disjoint_union_right,hx.1 i j ij,hx.1 i k ik]
    have incl : X j ∪ X k ⊆ X i ∪ X j ∪ X k := by
      rw [union_assoc];exact subset_union_right
    exact no (seat hu hx hg ip ij ik jk
      ((sub i).trans (insert_subset_insert _ (subset_union_left.trans subset_union_left)))
      ((bs.trans incl).trans (subset_insert _ _)) ds (fit i) ob (won i) win)
  have apart : Disjoint (T j) B := by
    apply Disjoint.mono_right bc
    rw [disjoint_insert_right]
    refine ⟨yt,Disjoint.mono_left (sub j) ?_⟩
    simp [disjoint_insert_left,hg k,hx.1 j k jk]
  have tj : T j ⊆ insert g (X j ∪ X k) := (sub j).trans (insert_subset_insert _ subset_union_left)
  by_cases aj : a = j
  · subst a
    exact EfxLocal.two u X hx opt jk hg (bs.trans (subset_insert _ _))
      tj apart.symm ob (fit j) win.le (won j)
  exact no (seat hu hx hg jp jk (Ne.symm aj) (Ne.symm ak)
    (tj.trans (insert_subset_insert _ subset_union_left))
    ((bs.trans subset_union_left).trans (subset_insert _ _)) apart (fit j) ob (won j) win)

end EfxDouble
open Finset EfxLocal

theorem efx_failed_completion_two_gains {n m : ℕ} (p : Fin n)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 < u i g)
    (X : Fin n → Finset (Fin m)) (hd : is_partial_allocation X)
    (hs : ∀ i j, i ≠ j → ∀ g ∈ X j, additive_valuation (u i) ((X j).erase g) ≤
      additive_valuation (u i) (X i))
    (hno : ¬ ∃ σ, is_efx_goods u σ ∧ ∀ i,
        additive_valuation (u i) (X i) ≤ additive_valuation (u i) (bundle_of σ i)) :
    ∃ (σ : Fin m → Fin n) (e : Fin n), e ≠ p ∧ (∀ i, i ≠ e → efx_seated u σ i ∧
      additive_valuation (u i) (X i) ≤ additive_valuation (u i) (bundle_of σ i)) ∧
      ∃ a b, a ≠ e ∧ b ≠ e ∧ a ≠ b ∧
        additive_valuation (u a) (X a) < additive_valuation (u a) (bundle_of σ a) ∧
        additive_valuation (u b) (X b) < additive_valuation (u b) (bundle_of σ b) := by
  classical
  let : Nonempty (Fin n) := ⟨p⟩
  have hx : valid u X := by
    refine ⟨hd,fun j i g hg => ?_⟩
    by_cases h : i = j
    · subst j
      exact EfxLocal.mono u (fun i g => (hu i g).le) i (erase_subset _ _)
    exact hs i j h g hg
  obtain ⟨Y,hy,ge,opt⟩ := chosen u X hx
  have spare : ∃ g, ∀ i, g ∉ Y i := by
    by_contra! h
    choose σ hσ using h
    have eq (i) : bundle_of σ i = Y i := by
      ext g
      constructor
      · intro he
        have hi : σ g = i := (mem_filter.mp he).2
        exact hi ▸ hσ g
      intro hg
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_contra hn
      exact disjoint_left.mp (hy.1 _ _ hn) (hσ g) hg
    apply hno
    refine ⟨σ,?_,fun i => by rw [eq];exact ge i⟩
    intro i j _ g hg
    rw [eq] at hg
    rw [eq,eq]
    exact hy.2 j i g hg
  obtain ⟨g,hg⟩ := spare
  obtain ⟨σ,e,ep,pay,a,b,ae,be,ab,wa,wb⟩ :=
    EfxDouble.atPeak p hu hy opt (show EfxLocal.free Y g from hg)
  exact ⟨σ,e,ep,fun i ie => ⟨(pay i ie).1,(ge i).trans (pay i ie).2⟩,a,b,ae,be,ab,
    (ge a).trans_lt wa,(ge b).trans_lt wb⟩
