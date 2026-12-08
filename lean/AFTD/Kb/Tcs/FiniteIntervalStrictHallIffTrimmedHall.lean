import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# finite_interval_strict_hall_iff_trimmed_hall

Topic: combinatorics   Node: 6eeb16cc6435

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1 §§5, 7 and 9.

For neighborhoods convex in a common finite linearly ordered set, strict Hall expansion on nonempty subfamilies is equivalent to ordinary Hall expansion after deleting the greatest entry of each nonempty neighborhood.
-/

namespace RecamanIntervalHall

def trim {α : Type*} [LinearOrder α] (A : Finset α) : Finset α :=
  A.filter (fun d => ∃ e∈A, d< e)

theorem trim_subset {α : Type*} [LinearOrder α] (A : Finset α) : trim A⊆A :=
  Finset.filter_subset _ _

end RecamanIntervalHall

theorem finite_interval_strict_hall_iff_trimmed_hall {ι α : Type*} [DecidableEq ι] [LinearOrder α]
    (T : Finset ι) (F : Finset α) (A : ι → Finset α) (inside : ∀ t∈T, A t⊆F)
    (convex : ∀ t∈T, ∀ d∈A t, ∀ e∈A t, ∀ x∈F, d≤ x → x≤ e → x∈A t) :
    (∀ Q⊆T, Q.Nonempty → Q.card < (Q.biUnion A).card) ↔
    (∀ Q⊆T, Q.card ≤ (Q.biUnion (fun t => RecamanIntervalHall.trim (A t))).card) := by
  classical
  let B := fun t => RecamanIntervalHall.trim (A t)
  have sub {S U : Finset ι} (su : S⊆U) : S.biUnion B⊆U.biUnion B := by
    intro d hd
    obtain ⟨t,ht,h⟩ := Finset.mem_biUnion.mp hd
    exact Finset.mem_biUnion.mpr ⟨t,su ht,h⟩
  constructor
  · intro strict Q
    induction Q using Finset.strongInductionOn with
    | _ Q ih =>
      intro QT
      by_cases qn : Q.Nonempty
      · have size := strict Q QT qn
        let U := Q.biUnion A
        let V := Q.biUnion B
        have un : U.Nonempty := Finset.card_pos.mp (by change 0< (Q.biUnion A).card; omega)
        let M := U.max' un
        have mU : M∈U := Finset.max'_mem _ _
        by_cases cover : U.erase M ⊆ V
        · have c := Finset.card_le_card cover
          rw [Finset.card_erase_of_mem mU] at c
          change Q.card< U.card at size
          change Q.card≤ V.card
          omega
        · obtain ⟨x,hx,missing⟩ := Finset.not_subset.mp cover
          obtain ⟨xm,xu⟩ := Finset.mem_erase.mp hx
          have xM : x< M := lt_of_le_of_ne (Finset.le_max' U x xu) xm
          obtain ⟨a,aq,xa⟩ := Finset.mem_biUnion.mp xu
          obtain ⟨b,bq,mb⟩ := Finset.mem_biUnion.mp mU
          have xF := inside a (QT aq) xa
          let L := Q.filter (fun t => ∀ e∈A t, e≤ x)
          let R := Q \ L
          have lq : L⊆Q := Finset.filter_subset _ _
          have rq : R⊆Q := Finset.sdiff_subset
          have aL : a∈L := by
            refine Finset.mem_filter.mpr ⟨aq,?_⟩
            intro e he
            by_contra! xe
            exact missing (Finset.mem_biUnion.mpr ⟨a,aq,Finset.mem_filter.mpr ⟨xa,e,he,xe⟩⟩)
          have bL : b∉L := fun h => (not_le_of_gt xM) ((Finset.mem_filter.mp h).2 M mb)
          have lproper : L⊂Q := Finset.ssubset_iff_subset_ne.mpr ⟨lq,fun e => bL (e ▸ bq)⟩
          have rproper : R⊂Q := Finset.ssubset_iff_subset_ne.mpr ⟨rq,fun e =>
            (Finset.mem_sdiff.mp (show a∈R from e ▸ aq)).2 aL⟩
          have left := ih L lproper (lq.trans QT)
          have right := ih R rproper (rq.trans QT)
          have dis : Disjoint (L.biUnion B) (R.biUnion B) := by
            apply Finset.disjoint_left.mpr
            intro d hl hr
            obtain ⟨i,il,id⟩ := Finset.mem_biUnion.mp hl
            obtain ⟨j,jr,jd⟩ := Finset.mem_biUnion.mp hr
            have dx : d≤ x := (Finset.mem_filter.mp il).2 d (RecamanIntervalHall.trim_subset _ id)
            have ⟨jq,jl⟩ := Finset.mem_sdiff.mp jr
            have beyond : ∃ e∈A j, x< e := by
              by_contra! small
              exact jl (Finset.mem_filter.mpr ⟨jq,small⟩)
            obtain ⟨e,je,xe⟩ := beyond
            have jx := convex j (QT jq) d (RecamanIntervalHall.trim_subset _ jd) e je x xF dx xe.le
            exact missing (Finset.mem_biUnion.mpr ⟨j,jq,Finset.mem_filter.mpr ⟨jx,e,je,xe⟩⟩)
          have union := Finset.card_le_card (Finset.union_subset (sub lq) (sub rq))
          rw [Finset.card_union_of_disjoint dis] at union
          have total := Finset.card_sdiff_add_card_eq_card lq
          change R.card+L.card=Q.card at total
          change L.card ≤ (L.biUnion B).card at left
          change R.card ≤ (R.biUnion B).card at right
          change Q.card ≤ (Q.biUnion B).card
          omega
      · have eq := Finset.not_nonempty_iff_eq_empty.mp qn
        simp [eq]
  · intro hall Q QT qn
    have count := hall Q QT
    let U := Q.biUnion A
    let V := Q.biUnion B
    have vt : V⊆U := by
      intro d hd
      obtain ⟨i,iq,ii⟩ := Finset.mem_biUnion.mp hd
      exact Finset.mem_biUnion.mpr ⟨i,iq,RecamanIntervalHall.trim_subset _ ii⟩
    have un : U.Nonempty := by
      have vne : V.Nonempty := Finset.card_pos.mp ((Finset.card_pos.mpr qn).trans_le count)
      obtain ⟨v,hv⟩ := vne
      exact ⟨v,vt hv⟩
    have lost : U.max' un ∉ V := by
      intro h
      obtain ⟨t,ht,mem⟩ := Finset.mem_biUnion.mp h
      obtain ⟨_,e,he,lt⟩ := Finset.mem_filter.mp mem
      exact (not_lt_of_ge (Finset.le_max' U e (Finset.mem_biUnion.mpr ⟨t,ht,he⟩))) lt
    have proper : V⊂U := Finset.ssubset_iff_subset_ne.mpr ⟨vt,fun eq =>
      lost (by rw [eq]; exact Finset.max'_mem U un)⟩
    exact count.trans_lt (Finset.card_lt_card proper)
