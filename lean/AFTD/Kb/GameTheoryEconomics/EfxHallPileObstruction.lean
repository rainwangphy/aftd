import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxHallDeficiencyCut
import AFTD.Kb.GameTheoryEconomics.EfxHallPileStart
import AFTD.Kb.GameTheoryEconomics.EfxOffersCharityBound
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.BalancedBinaryStrictHall
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.EfxHallDeficiencyTransport
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# efx_hall_pile_obstruction

Topic: fair_division   Node: 0e169f0aee22

Provenance: helper lemma. OP-7, IN-4063. Steps 91 and 93. Uses the maximum deficiency argument of epmms_extremal_hall_obstruction and balanced_binary_strict_hall. Compare arXiv:2102.10654 §4 and arXiv:2612.45371 §3. Experiment 103497.

Suppose strictly positive additive rows with m greater than n at least five admit no depth-one start. Among all full partitions with at most one seat of size at least four marked for two deletions, minimize maximum list deficiency then the number of goods in the neighbors of the largest group S attaining it. Lists pay all ordinary one-deletions and all marked two-deletions, using an ordinary seat or a marked two-deletion. At some optimum the deficiency is one. The least maximizing group K contains two distinct rows whose maximum tests come from the same seat. Exterior groups have strict surplus outside the neighborhood H of S. For every maximum test in a row of K, put that test in place of its seat as an ordinary seat, retain every other internal seat with its marking, and repartition the exterior freely. Either a new exterior test exceeds every old test in a row of S or some nonempty outside group loses its strict surplus outside H.
-/

set_option maxHeartbeats 1600000
open Finset E3130 ReserveOne EfxDeficit
open Finset E3130 ReserveOne EfxTwin EfxDeficit
namespace EfxDeficit
variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {X Y : Cut n m}

def mass (X : Cut n m) (H : Finset (Fin n)) := ∑ j ∈ H, (X.1 j).card

lemma mass_mono (Y : Cut n m) (A B : Finset (Fin n)) (ab : A ⊆ B) :
    mass Y A ≤ mass Y B := sum_le_sum_of_subset_of_nonneg ab (by intros;omega)

lemma top (u : Fin n → Fin m → ℝ) (v : valid X) (hm : n < m) (i : Fin n) :
    ∃ h B, test X h B ∧ pays u X i B := by
  classical
  let C := univ.filter (fun B : Bag m => ∃ h, test X h B)
  have ne : C.Nonempty := by
    by_cases mk : ∃ j, X.2 = some j
    · obtain ⟨j,mj⟩ := mk
      obtain ⟨B,bt⟩ := attainable v j mj
      exact ⟨B,mem_filter.mpr ⟨mem_univ _,j,bt⟩⟩
    obtain ⟨j,gj⟩ := v.2.1 (⟨0,by omega⟩ : Fin m)
    refine ⟨(X.1 j).erase ⟨0,by omega⟩,mem_filter.mpr ⟨mem_univ _,j,?_⟩⟩
    rw [test,if_neg (fun e => mk ⟨_,e⟩)]
    exact ⟨_,gj,rfl⟩
  obtain ⟨B,bc,hi⟩ := C.exists_max_image (EfxTwin.V (u i)) ne
  obtain ⟨h,bt⟩ := (mem_filter.mp bc).2
  exact ⟨h,B,bt,fun j A aj => hi A (mem_filter.mpr ⟨mem_univ _,j,aj⟩)⟩

lemma hit (hu : ∀ i g, 0 ≤ u i g) {h i : Fin n} {B : Bag m}
    (testB : test X h B) (high : pays u X i B) : h ∈ lists u X i := by
  obtain ⟨A,pa,le⟩ := covers hu i h testB
  exact edge.mpr ⟨A,pa,fun j C ct => (high j C ct).trans le⟩

def move (X Y : Cut n m) (H : Finset (Fin n)) (h : Fin n) (B : Bag m) :=
  valid Y ∧ Y.1 h = B ∧ Y.2 ≠ some h ∧
  ∀ j ∈ H, j ≠ h → Y.1 j = X.1 j ∧ (Y.2 = some j ↔ X.2 = some j)

lemma drop {H : Finset (Fin n)} {h : Fin n} {B : Bag m} (hh : h ∈ H)
    (bt : test X h B) (step : move X Y H h B) : mass Y H < mass X H := by
  have small : B.card < (X.1 h).card := by
    unfold test at bt
    split at bt
    · omega
    obtain ⟨g,gh,rfl⟩ := bt
    exact card_erase_lt_of_mem gh
  have lt : (Y.1 h).card < (X.1 h).card := by rwa [step.2.1]
  apply sum_lt_sum _ ⟨h,hh,lt⟩
  intro j jh
  by_cases e : j = h
  · exact e.symm ▸ lt.le
  rw [(step.2.2.2 j jh e).1]

lemma newInside {H : Finset (Fin n)} {h : Fin n} {B : Bag m} (hu : ∀ i g, 0 ≤ u i g)
    (bt : test X h B) (step : move X Y H h B)
    {i : Fin n} {A : Bag m} (old : pays u X i A)
    (low : ∀ j, j ∉ H → ∀ C, test Y j C → EfxTwin.V (u i) C ≤ EfxTwin.V (u i) A) :
    pays u Y i A := by
  intro j C t
  by_cases inside : j ∈ H
  · by_cases e : j = h
    · subst j
      rw [test,if_neg step.2.2.1] at t
      obtain ⟨g,gj,rfl⟩ := t
      apply (rise hu i (erase_subset _ _)).trans
      rw [step.2.1]
      exact old _ _ bt
    obtain ⟨eq,plain⟩ := step.2.2.2 j inside e
    apply old j C
    simpa only [test,plain,eq] using t
  exact low _ inside _ t
end EfxDeficit

theorem efx_hall_pile_obstruction {n m : ℕ} (hn : 5 ≤ n) (hm : n < m)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 < u i g) (bad : ¬EfxDepth.Start u 1) :
    ∃ (X : Cut n m) (S K : Finset (Fin n)),
      Opt valid (lists u) mass X S ∧ gap (lists u X) S = 1 ∧
      K.Nonempty ∧ gap (lists u X) K = 1 ∧
      (∀ T, gap (lists u X) T = 1 → K ⊆ T ∧ T ⊆ S) ∧
      extra (lists u X) S (nb (lists u X) S) ∧
      (∃ i ∈ K, ∃ k ∈ K, i ≠ k ∧ ∃ h A B,
          test X h A ∧ pays u X i A ∧ test X h B ∧ pays u X k B) ∧
      ∀ i ∈ K, ∀ h B, test X h B → pays u X i B →
        ∀ Y, move X Y (nb (lists u X) S) h B →
        (∃ r ∈ S, ∃ j ∉ nb (lists u X) S, ∃ C, test Y j C ∧
          ∀ a A, test X a A → EfxTwin.V (u r) A < EfxTwin.V (u r) C) ∨
        (∃ W : Finset (Fin n), Disjoint W S ∧ W.Nonempty ∧
          (nb (lists u Y) W \ nb (lists u X) S).card ≤ W.card) := by
  classical
  have nn (i g) := (hu i g).le
  obtain ⟨Z,vz,cap⟩ := initial (by omega) u hu
  obtain ⟨X,S,opt⟩ := optExists valid (lists u) mass ⟨Z,vz⟩
  have pk := opt.2.1
  obtain ⟨D,dp⟩ := largest (lists u Z)
  have one : gap (lists u X) S = 1 := by
    have le := (opt.2.2 Z vz D dp).1.trans (cap D)
    have pos : 0 < gap (lists u X) S := by
      by_contra! k
      exact bad (efx_hall_pile_start hn hm u nn opt.1 (fun T => (pk.1 T).trans k))
    omega
  obtain ⟨K,ne,kg,core⟩ := common pk (by omega)
  have ks := pk.2 K kg
  refine ⟨X,S,K,opt,one,ne,kg.trans one,fun T t =>
    ⟨core _ (t.trans one.symm),pk.2 _ (t.trans one.symm)⟩,surplus pk,?_,?_⟩
  · choose f A bt hi using top u opt.1 hm
    have sub : K.image f ⊆ nb (lists u X) K := by
      intro j hj
      obtain ⟨i,ik,rfl⟩ := mem_image.mp hj
      exact incl ik (hit nn (bt i) (hi i))
    have lt : (K.image f).card < K.card := by
      have := card_le_card sub
      unfold gap at kg one
      omega
    have badInj : ¬Set.InjOn f ↑K := fun inj => lt.ne (card_image_of_injOn inj)
    unfold Set.InjOn at badInj
    push Not at badInj
    obtain ⟨i,ik,k,kk,eq,ne'⟩ := badInj
    exact ⟨i,ik,k,kk,ne',_,A i,A k,bt i,hi i,by rw [eq]; exact bt k,hi k⟩
  intro i ik h B bt hi Y step
  have hh := incl (ks ik) (hit nn bt hi)
  by_cases out : ∃ r ∈ S, ∃ j ∉ nb (lists u X) S, ∃ C, test Y j C ∧
      ∀ a A, test X a A → EfxTwin.V (u r) A < EfxTwin.V (u r) C
  · exact Or.inl out
  have again {r} (rs : r ∈ S) {A} (p : pays u X r A) : pays u Y r A := by
    apply newInside nn bt step p
    intro j jn C ct
    exact le_of_not_gt fun gt => out ⟨r,rs,j,jn,C,ct,fun a L at' => (p a L at').trans_lt gt⟩
  have win : h ∈ lists u Y i :=
    edge.mpr ⟨B,by rw [prize,if_neg step.2.2.1,step.2.1],again (ks ik) hi⟩
  have keep (r) (rs : r ∈ S) (j) (jr : j ∈ lists u X r) (jh : j ≠ h) :
      j ∈ lists u Y r := by
    obtain ⟨A,pr,pa⟩ := edge.mp jr
    have js := incl rs jr
    obtain ⟨eq,plain⟩ := step.2.2.2 j js jh
    exact edge.mpr ⟨A,by simpa only [prize,plain,eq] using pr,again rs pa⟩
  obtain ⟨W,dw,nw,small,_⟩ := efx_hall_deficiency_cut opt step.1 (mass_mono Y)
    (drop hh bt step) (fun T eq _ => core T eq ik) hh win keep
  exact .inr ⟨W,dw,nw,small⟩
