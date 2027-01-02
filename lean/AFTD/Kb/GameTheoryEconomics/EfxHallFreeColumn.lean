import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxHallPileObstruction
import AFTD.Kb.GameTheoryEconomics.EfxHallDeficiencyTransport
import AFTD.Kb.GameTheoryEconomics.EfxHallDeficiencyCut
import AFTD.Kb.GameTheoryEconomics.EfxHallPileStart
import AFTD.Kb.GameTheoryEconomics.EfxOffersCharityBound
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.BalancedBinaryStrictHall

/-!
# efx_hall_free_column

Topic: fair_division   Node: 5843838ff34d

Provenance: helper lemma. OP-7, IN-4063. From steps 91 and 93 and the deficiency argument of epmms_extremal_hall_obstruction and balanced_binary_strict_hall. Compare arXiv:2102.10654 §4, arXiv:2612.45371 §3, arXiv:1811.10859 and arXiv:2612.29275. Experiments 103497, 103530 and 103550. See state/campaigns/efx_additive_exists_of_five_le/deficiency.md.

For a cut with lists computed from deletion tests, suppose every nonempty group of rows outside S has strictly more listed seats outside H than its size, and |H| < |S|. Match all outside rows injectively to listed seats outside H with paying prizes. One can do this leaving a seat p outside H unused whose every prize is valued no higher than the assigned prize by each outside row.
-/

set_option maxHeartbeats 1600000
open Finset E3130 ReserveOne EfxTwin EfxDeficit
namespace EfxDeficit
variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {X Y : Cut n m}
  {S H : Finset (Fin n)} {p : Fin n} {f : Fin n → Fin n}
def seats (d : Graph n) (S H : Finset (Fin n)) (f : Fin n → Fin n) :=
  Set.InjOn f (↑(Sᶜ) : Set (Fin n)) ∧ ∀ i, i ∉ S → f i ∈ d i \ H

lemma hasSeats {d : Graph n} (out : extra d S H) :
    ∃ f, seats d S H f := by
  classical
  let L (i : ↥(Sᶜ)) := d i.val \ H
  have h (W : Finset ↥(Sᶜ)) : W.card ≤ (W.biUnion L).card := by
    by_cases ne : W.Nonempty
    · let T := W.image Subtype.val
      have size : T.card = W.card := card_image_of_injective _ Subtype.val_injective
      have ds : Disjoint T S := by
        refine disjoint_left.mpr ?_
        intro i hi si
        obtain ⟨a,_,rfl⟩ := mem_image.mp hi
        exact (mem_compl.mp a.property) si
      have lt := out T ds (ne.image _)
      have sub : nb d T \ H ⊆ W.biUnion L := by
        intro j hj
        obtain ⟨jm,jn⟩ := mem_sdiff.mp hj
        obtain ⟨i,ti,ij⟩ := mem_biUnion.mp jm
        obtain ⟨a,aw,rfl⟩ := mem_image.mp ti
        exact mem_biUnion.mpr ⟨a,aw,mem_sdiff.mpr ⟨ij,jn⟩⟩
      exact size.ge.trans (lt.le.trans (card_le_card sub))
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨g,inj,ok⟩ := (all_card_le_biUnion_card_iff_exists_injective L).mp h
  let r (i : Fin n) := if a : i ∈ Sᶜ then g ⟨i,a⟩ else i
  refine ⟨r,?_,?_⟩
  · intro i hi j hj eq
    change i ∈ Sᶜ at hi
    change j ∈ Sᶜ at hj
    simp only [r,dif_pos hi,dif_pos hj] at eq
    exact congrArg Subtype.val (inj eq)
  intro i si
  have a := mem_compl.mpr si
  rw [show r i = _ from dif_pos a]
  exact ok ⟨i,a⟩

lemma surplus_after {d e : Graph n}
    (orig : extra d S H) (ft : seats d S H f)
    (free : p ∉ H) (np : ∀ i, i ∉ S → f i ≠ p)
    (retain : ∀ i, i ∉ S → f i ∈ e i)
    (loss : ∀ i, i ∉ S → ∀ j ∈ d i, j ∉ H → j ∉ e i → p ∈ e i) :
    extra e S H := by
  intro W dw ne
  have ext (i) (iw : i ∈ W) : i ∉ S := disjoint_left.mp dw iw
  by_cases hp : p ∈ nb e W
  · have sub : insert p (W.image f) ⊆ nb e W \ H := by
      refine insert_subset (mem_sdiff.mpr ⟨hp,free⟩) ?_
      intro j hj
      obtain ⟨i,iw,rfl⟩ := mem_image.mp hj
      exact mem_sdiff.mpr ⟨incl iw (retain i (ext i iw)),(mem_sdiff.mp (ft.2 i (ext i iw))).2⟩
    have no : p ∉ W.image f := by
      intro h
      obtain ⟨i,iw,eq⟩ := mem_image.mp h
      exact np i (ext i iw) eq
    have inj : Set.InjOn f ↑W :=
      ft.1.mono fun i hi => mem_compl.mpr (ext i hi)
    have h := card_le_card sub
    rw [card_insert_of_notMem no,card_image_of_injOn inj] at h
    omega
  apply (orig _ dw ne).trans_le
  apply card_le_card
  intro j hj
  obtain ⟨jd,jn⟩ := mem_sdiff.mp hj
  obtain ⟨i,iw,ij⟩ := mem_biUnion.mp jd
  exact mem_sdiff.mpr ⟨incl iw (Classical.byContradiction fun no => hp
    (incl iw (loss i (ext i iw) j ij jn no))),jn⟩

def outsidePay (u : Fin n → Fin m → ℝ) (X : Cut n m) (S H : Finset (Fin n))
    (f : Fin n → Fin n) (A : Fin n → Bag m) :=
  seats (lists u X) S H f ∧ ∀ i, i ∉ S → prize X (f i) (A i) ∧ pays u X i (A i)
end EfxDeficit

theorem efx_hall_free_column {n m : ℕ} (u : Fin n → Fin m → ℝ)
    {X : Cut n m} {S H : Finset (Fin n)}
    (out : extra (lists u X) S H) (lt : H.card < S.card) :
    ∃ f A p, outsidePay u X S H f A ∧ p ∉ H ∧ (∀ i, i ∉ S → f i ≠ p) ∧
      ∀ i, i ∉ S → ∀ B, prize X p B → EfxTwin.V (u i) B ≤ EfxTwin.V (u i) (A i) := by
  classical
  let D := univ.filter (fun z : (Fin n → Fin n) × (Fin n → Bag m) =>
    outsidePay u X S H z.1 z.2)
  have ne : D.Nonempty := by
    obtain ⟨g,t⟩ := hasSeats out
    have ex (i) : ∃ B, i ∉ S → prize X (g i) B ∧ pays u X i B := by
      by_cases hi : i ∈ S
      · exact ⟨∅,fun h => False.elim (h hi)⟩
      obtain ⟨B,ok⟩ := edge.mp (mem_sdiff.mp (t.2 i hi)).1
      exact ⟨_,fun _ => ok⟩
    choose A a using ex
    exact ⟨(g,A),mem_filter.mpr ⟨mem_univ _,t,a⟩⟩
  obtain ⟨⟨f,A⟩,hm,mx⟩ := D.exists_max_image
    (fun z => ∑ i ∈ Sᶜ, EfxTwin.V (u i) (z.2 i)) ne
  have good : outsidePay u X S H f A := (mem_filter.mp hm).2
  have small : ((Sᶜ).image f).card < (Hᶜ).card := by
    rw [card_image_of_injOn good.1.1,card_compl,card_compl]
    have := card_le_univ S
    simp only [Fintype.card_fin] at *
    omega
  obtain ⟨p,pc,free⟩ := exists_mem_notMem_of_card_lt_card small
  have ph := mem_compl.mp pc
  have fp (i) (hi : i ∉ S) : f i ≠ p :=
    fun eq => free (mem_image.mpr ⟨i,mem_compl.mpr hi,eq⟩)
  refine ⟨f,A,p,good,ph,fp,?_⟩
  intro i io B bp
  by_contra! high
  let g := Function.update f i p
  let Z := Function.update A i B
  have yy : outsidePay u X S H g Z := by
    have paid : pays u X i B := fun j T ht => ((good.2 i io).2 j T ht).trans high.le
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro b hb c hc eq
      have bo := mem_compl.mp (show b ∈ Sᶜ from hb)
      have co := mem_compl.mp (show c ∈ Sᶜ from hc)
      by_cases be : b = i
      · subst b
        by_contra ne
        exact fp c co (by simpa [g,Function.update_of_ne (Ne.symm ne)] using eq.symm)
      by_cases ce : c = i
      · subst c
        exact False.elim (fp b bo (by simpa [g,Function.update_of_ne be] using eq))
      exact good.1.1 hb hc (by simpa [g,Function.update_of_ne be,Function.update_of_ne ce] using eq)
    · intro b bo
      by_cases e : b = i
      · subst b; simpa [g] using mem_sdiff.mpr (show p ∈ lists u X i ∧ p ∉ H from
          ⟨edge.mpr ⟨B,bp,paid⟩,ph⟩)
      simpa [g,Function.update_of_ne e] using good.1.2 b bo
    intro b bo
    by_cases e : b = i
    · subst b; simpa [g,Z] using And.intro bp paid
    simpa [g,Z,Function.update_of_ne e] using good.2 b bo
  apply not_lt_of_ge (mx (g,Z) (mem_filter.mpr ⟨mem_univ _,yy⟩))
  apply sum_lt_sum _ ⟨i,mem_compl.mpr io,by simpa [Z] using high⟩
  intro j _
  by_cases e : j = i
  · subst j;simpa [Z] using high.le
  simp [Z,Function.update_of_ne e]
