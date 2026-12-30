import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AllocationIsEfc
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.SubsidyIffDuplicateWelfare

/-!
# nearly_additive_efc_envy_freeable

Topic: fair_division   Node: 429950ec1343

Provenance: original. Related work: OP-4563, IN-3118. Iterated matching for additive goods in arXiv:1912.02797, and the EF1 obstruction for monotone valuations in arXiv:2610.14994, Theorem 5.1. Uses subsidy_iff_duplicate_welfare for reassignment.

For positive n and any natural m, let v_i be monotone nonnegative real valuations on subsets of m goods. Give each agent i strictly positive real weights w_ig and a real error bound e_i. For all bundles S,T require that v_i(S) minus the sum of its weights on S exceeds the corresponding residual on T by at most e_i. Let q be a natural number such that each agent values every q-element set at least the sum of all e_i under its additive weights. There exists a complete allocation that is EF up to q+1 goods and envy-freeable by nonnegative subsidies.
-/

namespace EfcRound
open Finset
open scoped Classical
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000

noncomputable def wt {n : ℕ} {α : Type*} (w : Fin n → α → ℝ)
    (i : Fin n) (S : Finset α) := ∑ g ∈ S, w i g

noncomputable def loss {n : ℕ} {α : Type*} (w : Fin n → α → ℝ)
    (B : Fin n → Finset α) (σ : Equiv.Perm (Fin n)) :=
  ∑ i, (wt w i (B i) - wt w i (B (σ i)))

private def fits {n : ℕ} {α : Type*} (S : Finset α) (X : Fin n → Finset α) : Prop :=
  (∀ i, X i ⊆ S) ∧ (∀ i, (X i).card ≤ 1) ∧
  ∀ i j, i ≠ j → Disjoint (X i) (X j)

private lemma remApart {n : ℕ} {α : Type*} [DecidableEq α] {S R : Finset α}
    {X : Fin n → Finset α} (hr : R ⊆ S \ univ.biUnion X) (i : Fin n) :
    Disjoint (X i) R := by
  exact disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp (hr h')).2 (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)

private lemma fitsPerm {n : ℕ} {α : Type*} {S : Finset α} {X : Fin n → Finset α}
    (hx : fits S X) (σ : Equiv.Perm (Fin n)) : fits S (fun j => X (σ j)) :=
  ⟨fun _ => hx.1 _,fun _ => hx.2.1 _,fun _ _ ne => hx.2.2 _ _ (σ.injective.ne ne)⟩

/- Changing the pick of a single agent in a permuted first round gives
a feasible competitor whenever the replacement comes from the remainder. -/
private lemma replacePick {n : ℕ} {α : Type*} [DecidableEq α] {S : Finset α}
    {w : Fin n → α → ℝ} {X : Fin n → Finset α}
    (hx : fits S X)
    (best : ∀ Z, fits S Z → (∑ j, wt w j (Z j)) ≤ ∑ j, wt w j (X j))
    (σ : Equiv.Perm (Fin n)) (i : Fin n) {R : Finset α}
    (hr : R ⊆ S \ univ.biUnion X) (hc : R.card ≤ 1) :
    wt w i R ≤ wt w i (X (σ i)) + loss w X σ := by
  let Z := fun j => if j = i then R else X (σ j)
  have hZ : fits S Z := by
    refine ⟨?_,?_,?_⟩
    · intro j
      unfold Z
      split
      · exact hr.trans sdiff_subset
      · exact hx.1 _
    · intro j
      unfold Z
      split
      · exact hc
      · exact hx.2.1 _
    · intro j k ne
      by_cases a : j = i
      · subst j
        rw [show Z i = R by simp [Z],show Z k = X (σ k) by simp [Z,Ne.symm ne]]
        exact (remApart hr _).symm
      by_cases b : k = i
      · subst k
        rw [show Z i = R by simp [Z],show Z j = X (σ j) by simp [Z,a]]
        exact remApart hr _
      simpa only [Z,if_neg a,if_neg b] using hx.2.2 _ _ (σ.injective.ne ne)
  have eq : (∑ j, wt w j (Z j)) + wt w i (X (σ i)) =
      (∑ j, wt w j (X (σ j))) + wt w i R := by
    rw [← sum_erase_add univ (fun j => wt w j (Z j)) (mem_univ i),
      ← sum_erase_add univ (fun j => wt w j (X (σ j))) (mem_univ i)]
    have e : (∑ j ∈ univ.erase i, wt w j (Z j)) =
        ∑ j ∈ univ.erase i, wt w j (X (σ j)) := by
      refine sum_congr rfl fun j hj => ?_
      rw [show Z j = X (σ j) from if_neg (mem_erase.mp hj).1]
    rw [e,show Z i = R by simp [Z],add_right_comm]
  rw [loss,sum_sub_distrib]
  linarith only [best Z hZ,eq]

lemma rounds {n : ℕ} {α : Type*} [DecidableEq α] [Fintype α] (hn : 0 < n)
    (w : Fin n → α → ℝ) (hw : ∀ i g, 0 < w i g) (S : Finset α) :
    ∃ B : Fin n → Finset α, (∀ i, B i ⊆ S) ∧ (∀ g ∈ S, ∃! i, g ∈ B i) ∧
    ∀ σ : Equiv.Perm (Fin n), 0 ≤ loss w B σ ∧ ∀ i j : Fin n,
      ∃ R ⊆ B (σ j), R.card ≤ 1 ∧
        wt w i (B (σ j) \ R) ≤ wt w i (B (σ i)) + loss w B σ := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨g,hg⟩
    · refine ⟨fun _ => ∅,fun _ => Subset.refl _,by simp,?_⟩
      intro σ
      refine ⟨by simp [loss],fun i j => ⟨∅,empty_subset _,by simp,?_⟩⟩
      simp [wt,loss]
    let F := univ.filter (fun X : Fin n → Finset α => fits S X)
    have fe : F.Nonempty := by
      refine ⟨fun _ => ∅,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      simp [fits]
    obtain ⟨X,hX,opt⟩ := exists_max_image F (fun X => ∑ i, wt w i (X i)) fe
    have hx : fits S X := (mem_filter.mp hX).2
    have best (Z) (hz : fits S Z) : (∑ i, wt w i (Z i)) ≤ ∑ i, wt w i (X i) :=
      opt Z (mem_filter.mpr ⟨mem_univ _,hz⟩)
    let T := S \ univ.biUnion X
    have strict : T ⊂ S := by
      refine ⟨sdiff_subset,fun bad => ?_⟩
      let i : Fin n := ⟨0,hn⟩
      have ei : X i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        exact (mem_sdiff.mp (bad (hx.1 i ha))).2 (mem_biUnion.mpr ⟨i,mem_univ _,ha⟩)
      have r := replacePick hx best (Equiv.refl _) i
        (show ({g} : Finset α) ⊆ T from singleton_subset_iff.mpr (bad hg)) (by simp)
      exact (hw i g).not_ge (by simpa [loss,wt,ei] using r)
    obtain ⟨Y,hy,cover,rest⟩ := ih T strict
    let B := fun i => X i ∪ Y i
    have xy (i) : Disjoint (X i) (Y i) := remApart (hy i) i
    have splitW (i j) : wt w i (B j) = wt w i (X j) + wt w i (Y j) := by
      unfold wt B
      exact sum_union (xy j)
    refine ⟨B,fun i => union_subset (hx.1 i) ((hy i).trans sdiff_subset),?_,?_⟩
    · intro a ha
      by_cases h : a ∈ univ.biUnion X
      · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
        refine ⟨i,mem_union_left _ hi,?_⟩
        intro j hj
        have hj' := (mem_union.mp hj).resolve_right (fun e => (mem_sdiff.mp (hy j e)).2 h)
        by_contra ne
        exact disjoint_left.mp (hx.2.2 j i ne) hj' hi
      obtain ⟨i,hi,ui⟩ := cover a (mem_sdiff.mpr ⟨ha,h⟩)
      refine ⟨i,mem_union_right _ hi,?_⟩
      intro j hj
      exact ui j ((mem_union.mp hj).resolve_left
        (fun e => h (mem_biUnion.mpr ⟨j,mem_univ _,e⟩)))
    intro σ
    have splitL : loss w B σ = loss w X σ + loss w Y σ := by
      unfold loss
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [splitW,splitW]
      ring
    have lx : 0 ≤ loss w X σ := by
      rw [loss,sum_sub_distrib]
      exact sub_nonneg.mpr (best _ (fitsPerm hx σ))
    obtain ⟨ly,tail⟩ := rest σ
    refine ⟨by rw [splitL]; exact add_nonneg lx ly,?_⟩
    intro i j
    obtain ⟨R,hr,hc,trim⟩ := tail i j
    have one := replacePick hx best σ i (hr.trans (hy (σ j))) hc
    have add : wt w i (Y (σ j) \ R) + wt w i R = wt w i (Y (σ j)) := by
      unfold wt
      rw [← sum_union disjoint_sdiff_self_left,sdiff_union_of_subset hr]
    refine ⟨X (σ j),subset_union_left,hx.2.1 _,?_⟩
    have remove : B (σ j) \ X (σ j) = Y (σ j) := union_sdiff_cancel_left (xy _)
    rw [remove,splitW,splitL]
    linarith only [one,trim,add]

end EfcRound

namespace EfcRound
open Finset
open scoped Classical
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

variable {n : ℕ} {α : Type*}

lemma prices (B : Fin n → Finset α) (v : Fin n → Finset α → ℝ) :
    ∃ (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ), (∀ i, 0 ≤ p i) ∧
      ∀ i j, v i (B (σ j)) + p j ≤ v i (B (σ i)) + p i := by
  let a := fun i j => v i (B j)
  let W := fun e : Fin n → Fin n => ∑ i, a i (e i)
  obtain ⟨d,_,hd⟩ := exists_max_image univ W ⟨id,mem_univ _⟩
  obtain ⟨π,p,hp,he⟩ := (subsidy_iff_duplicate_welfare a (W d - W id)).mpr (by
    intro _ _ e _
    refine ⟨Equiv.refl _,?_⟩
    change W e ≤ W id + (W d - W id)
    linarith only [hd e (mem_univ _)])
  exact ⟨π,p,fun i => (hp i).1,he⟩

/- Charge the error of the final comparison to the same agent as
the reassignment error. Only one oscillation per row is needed. -/
lemma budget (B : Fin n → Finset α) (w : Fin n → α → ℝ)
    (v : Fin n → Finset α → ℝ) (err : Fin n → ℝ)
    (approxV : ∀ i S T, (v i S - wt w i S) - (v i T - wt w i T) ≤ err i)
    (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ)
    (paid : ∀ i j, v i (B (σ j)) + p j ≤ v i (B (σ i)) + p i)
    (i : Fin n) (T : Finset α) :
    loss w B σ + ((v i T - wt w i T) - (v i (B (σ i)) - wt w i (B (σ i)))) ≤
      ∑ k, err k := by
  let z := (v i T - wt w i T) - (v i (B (σ i)) - wt w i (B (σ i)))
  have L : (∑ k, ((wt w k (B k) - wt w k (B (σ k))) + if k = i then z else 0)) ≤
      ∑ k, (err k + p k - p (σ.symm k)) := by
    refine sum_le_sum fun k _ => ?_
    have h := paid k (σ.symm k)
    rw [σ.apply_symm_apply] at h
    by_cases he : k = i
    · subst k
      rw [if_pos rfl]
      unfold z
      linarith only [h,approxV i T (B i)]
    rw [if_neg he]
    linarith only [h,approxV k (B (σ k)) (B k)]
  rw [sum_add_distrib,sum_sub_distrib (f := fun k => err k + p k),
    sum_add_distrib (f := err),Equiv.sum_comp σ.symm p,add_sub_cancel_right] at L
  simpa only [sum_ite_eq',mem_univ,if_true,loss,z] using L

lemma robust [DecidableEq α] [Fintype α] (hn : 0 < n) (w : Fin n → α → ℝ)
    (hw : ∀ i g, 0 < w i g) (v : Fin n → Finset α → ℝ)
    (least : ∀ i S, v i ∅ ≤ v i S) (err : Fin n → ℝ)
    (approxV : ∀ i S T, (v i S - wt w i S) - (v i T - wt w i T) ≤ err i)
    (q : ℕ) (cover : ∀ i (Z : Finset α), Z.card = q → (∑ k, err k) ≤ wt w i Z) :
    ∃ (B : Fin n → Finset α) (p : Fin n → ℝ), (∀ g, ∃! i, g ∈ B i) ∧
      (∀ i, 0 ≤ p i) ∧ (∀ i j, v i (B j) + p j ≤ v i (B i) + p i) ∧
      ∀ i j, ∃ R ⊆ B j, R.card ≤ q + 1 ∧ v i (B j \ R) ≤ v i (B i) := by
  obtain ⟨B,_,own,hB⟩ := rounds hn w hw univ
  obtain ⟨σ,p,hp,paid⟩ := prices B v
  refine ⟨fun i => B (σ i),p,?_,hp,paid,?_⟩
  · intro g
    obtain ⟨k,hk,uk⟩ := own g (mem_univ _)
    refine ⟨σ.symm k,by simpa using hk,fun i hi => ?_⟩
    exact σ.injective ((uk _ hi).trans (σ.apply_symm_apply k).symm)
  intro i j
  obtain ⟨R,hr,hc,trim⟩ := (hB σ).2 i j
  let U := B (σ j) \ R
  by_cases small : U.card < q
  · refine ⟨B (σ j),Subset.refl _,?_,by rw [sdiff_self]; exact least i _⟩
    have := card_sdiff_add_card_eq_card hr
    unfold U at small
    omega
  obtain ⟨Z,hz,sz⟩ := exists_subset_card_eq (le_of_not_gt small)
  refine ⟨R ∪ Z,union_subset hr (hz.trans sdiff_subset),
    (card_union_le _ _).trans (by omega),?_⟩
  have idU : B (σ j) \ (R ∪ Z) = U \ Z := by
    ext g
    simp only [U,mem_sdiff,mem_union]
    tauto
  rw [idU]
  have cut : wt w i (U \ Z) + wt w i Z = wt w i U := by
    unfold wt
    exact sum_sdiff hz
  change wt w i U ≤ _ at trim
  linarith only [cut,trim,cover i Z sz,budget B w v err approxV σ p paid i (U \ Z)]

end EfcRound

theorem nearly_additive_efc_envy_freeable {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ) (hv : ∀ i, is_monotone_valuation (v i))
    (w : Fin n → Fin m → ℝ) (hw : ∀ i g, 0 < w i g) (err : Fin n → ℝ)
    (approxV : ∀ i S T, (v i S - ∑ g ∈ S, w i g) - (v i T - ∑ g ∈ T, w i g) ≤ err i)
    (q : ℕ) (cover : ∀ i (Z : Finset (Fin m)), Z.card = q → (∑ k, err k) ≤ ∑ g ∈ Z, w i g) :
    ∃ A : Fin m → Fin n, allocation_is_efc (q + 1) v A ∧ allocation_is_envy_freeable v A := by
  obtain ⟨B,p,own,hp,paid,fair⟩ := EfcRound.robust hn w hw v
    (fun i S => (hv i).2 _ S (Finset.empty_subset _)) err approxV q cover
  choose A hA using fun g => (own g).exists
  have fiber (i : Fin n) : allocation_bundle A i = B i := by
    ext g
    simp only [allocation_bundle,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h => h ▸ hA g,fun h => (own g).unique (hA g) h⟩
  refine ⟨A,?_,p,hp,?_⟩
  · intro i j
    rw [fiber,fiber]
    exact fair i j
  intro i j
  rw [fiber,fiber]
  exact paid i j
