import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_critical_support

Topic: combinatorics   Node: e04a08873e11

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276, Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/kernel-4048.md

Let A be a subset of W and i outside A. Suppose A, P, Q have size at most t+k and P and Q each meet A in at least t labels. Suppose words p,q agree on t or more labels in P and Q and W but cannot do so with i removed. There is a set Z of size at most 6k containing i and all labels of P or Q in W outside A such that every subset L of A union Z lying in W minus i, with L intersect Z inside P and Q and with p and q agreeing on L intersect Z, has size less than t.
-/

set_option maxHeartbeats 1150000
open UBound Finset
namespace UKernelLocal

lemma changes {n k t : ℕ} {A P : Pool n} (ac : A.card ≤ t+k)
    (pc : P.card ≤ t+k) (ap : t ≤ (A ∩ P).card) :
    ((P \ A) ∪ (A \ P)).card ≤ 2*k := by
  have ha := card_sdiff_add_card_inter A P
  have hp := card_sdiff_add_card_inter P A
  rw [inter_comm P A] at hp
  have h := card_union_le (P \ A) (A \ P)
  omega

lemma trace_limit {n t : ℕ} {p q : Word n} {Y D Z L : Pool n}
    (no : ¬ ∃ U ⊆ Y, t ≤ U.card ∧ Same p q U)
    (dy : D ⊆ Y) (dz : D ⊆ Z) (eq : UBound.dist p q D = UBound.dist p q Y)
    (ly : L ⊆ Y) (good : Same p q (L ∩ Z)) : L.card < t := by
  have partialOrder : Same p q (D \ (Y \ L)) := by
    refine good.mono ?_
    intro x hx
    obtain ⟨xd,hn⟩ := mem_sdiff.mp hx
    refine mem_inter.mpr ⟨?_,dz xd⟩
    by_contra h
    exact hn (mem_sdiff.mpr ⟨dy xd,h⟩)
  have upper := dist_le partialOrder
  rw [eq,card_sdiff_of_subset ly] at upper
  obtain ⟨E,ey,ec,ok⟩ := deletion p q Y
  have lc := card_le_card ly
  by_contra! large
  refine no ⟨Y \ E,sdiff_subset,?_,ok⟩
  rw [card_sdiff_of_subset ey,ec]
  omega

end UKernelLocal

theorem ulam_critical_support {n k t : ℕ} (A W P Q : Pool n) (p q : Word n) (i : Fin n)
    (out : i ∉ A) (aw : A ⊆ W) (pc : P.card ≤ t+k) (qc : Q.card ≤ t+k)
    (ac : A.card ≤ t+k) (ap : t ≤ (A ∩ P).card) (aq : t ≤ (A ∩ Q).card)
    (yes : ∃ U ⊆ (P ∩ Q) ∩ W, t ≤ U.card ∧ Same p q U)
    (no : ¬ ∃ U ⊆ (P ∩ Q) ∩ (W.erase i), t ≤ U.card ∧ Same p q U) :
    ∃ Z : Pool n, i ∈ Z ∧ Z.card ≤ 6*k ∧ ((P ∪ Q) ∩ W) \ A ⊆ Z ∧
      ∀ L ⊆ A ∪ Z, L ⊆ W.erase i → L ∩ Z ⊆ P ∩ Q → Same p q (L ∩ Z) → L.card < t := by
  let X := (P ∩ Q) ∩ W
  let Y := (P ∩ Q) ∩ (W.erase i)
  obtain ⟨U,ux,uc,agree⟩ := yes
  have iu : i ∈ U := by
    by_contra h
    refine no ⟨U,?_,uc,agree⟩
    intro x hx
    obtain ⟨xp,xw⟩ := mem_inter.mp (ux hx)
    exact mem_inter.mpr ⟨xp,mem_erase.mpr ⟨fun e => h (e ▸ hx),xw⟩⟩
  have yx : Y ⊆ X := by
    intro x hx
    obtain ⟨xp,xw⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨xp,(mem_erase.mp xw).2⟩
  have near : UBound.dist p q Y ≤ k := by
    have h : Same p q (X \ (X \ U)) := by
      refine agree.mono ?_
      intro x hx
      obtain ⟨xx,hn⟩ := mem_sdiff.mp hx
      by_contra e
      exact hn (mem_sdiff.mpr ⟨xx,e⟩)
    have xp : X ⊆ P := inter_subset_left.trans inter_subset_left
    have xc := (card_le_card xp).trans pc
    change (P ∩ Q ∩ W).card ≤ t+k at xc
    refine (dist_mono p q yx).trans ((dist_le h).trans ?_)
    rw [card_sdiff_of_subset ux]
    omega
  obtain ⟨D,dy,dc,eq,_⟩ := ulam_distance_witness near
  let R := (P \ A) ∪ (A \ P)
  let S := (Q \ A) ∪ (A \ Q)
  let Z := (R ∪ S) ∪ D
  have rz : R ⊆ Z := subset_union_left.trans subset_union_left
  have sz : S ⊆ Z := subset_union_right.trans subset_union_left
  have dz : D ⊆ Z := subset_union_right
  have exterior : ((P ∪ Q) ∩ W) \ A ⊆ Z := by
    intro x hx
    obtain ⟨h,xa⟩ := mem_sdiff.mp hx
    rcases mem_union.mp (mem_inter.mp h).1 with xp|xq
    · exact rz (mem_union_left _ (mem_sdiff.mpr ⟨xp,xa⟩))
    · exact sz (mem_union_left _ (mem_sdiff.mpr ⟨xq,xa⟩))
  obtain ⟨ipq,iw⟩ := mem_inter.mp (ux iu)
  refine ⟨Z,exterior (mem_sdiff.mpr ⟨mem_inter.mpr
    ⟨mem_union_left _ (mem_inter.mp ipq).1,iw⟩,out⟩),?_,exterior,?_⟩
  · have rc : R.card ≤ 2*k := UKernelLocal.changes ac pc ap
    have sc : S.card ≤ 2*k := UKernelLocal.changes ac qc aq
    have rs := card_union_le R S
    exact (card_union_le (R ∪ S) D).trans (by omega)
  intro L lsub lw lin good
  refine UKernelLocal.trace_limit no dy dz eq ?_ good
  intro x hx
  by_cases xz : x ∈ Z
  · exact mem_inter.mpr ⟨lin (mem_inter.mpr ⟨hx,xz⟩),lw hx⟩
  have xa := (mem_union.mp (lsub hx)).resolve_right xz
  refine mem_inter.mpr ⟨mem_inter.mpr ⟨?_,?_⟩,mem_erase.mpr ⟨(mem_erase.mp (lw hx)).1,aw xa⟩⟩
  · by_contra xp
    exact xz (rz (mem_union_right _ (mem_sdiff.mpr ⟨xa,xp⟩)))
  · by_contra xq
    exact xz (sz (mem_union_right _ (mem_sdiff.mpr ⟨xa,xq⟩)))
