import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTraceHoles
import AFTD.Kb.Tcs.UlamColoredTraceCount
import AFTD.Kb.Tcs.UlamDeletionRank
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_trace_path

Topic: combinatorics   Node: 31984d04f419

Provenance: helper lemma. OP-4544, IN-4064. Conjecture 1 of arXiv:2403.02276 for common length three and Section 6 of arXiv:2612.40620. Auxiliary step toward ulam_three_anticode. See state/campaigns/ulam_three_anticode/directed-deletions.md. The auxiliary statement is not asserted by those papers.

Take n≥3, F a permutation family on n labels satisfying Anti F (n−3), and distinct labels x,y,z. For i,j distinct write T(i,j) for the cardinality of UTraceCost.panel F i j, the traces in F on two colored lists over every coloring with i red and j blue. Let L(i,j) be the cardinality of UTraceCost.losses F i j, counting such traces on the whole alphabet absent from both F and its reversal. Assume (n+1)|F| ≤ T(x,y)+T(y,z). Then 2(n+1)|F|+L(x,z) ≤ 2(n+1) times n descending n−3, |F| ≤ n descending n−3, and at or above that size for each of x,y,z every order off the label or its reversal is realized in F after deletion.
-/

open Finset UBound UPlayTrace UDeletionSide
namespace UTraceCost
set_option maxHeartbeats 600000
noncomputable section
open scoped Classical
variable {n : ℕ} {F : Fam n} {x y z : Fin n}

def tint (x : Fin n) : Paint n 1 := fun i => if i=x then 0 else 1
def panel (F : Fam n) (x y : Fin n) := shadow (tint x) {x,y} F
def openCuts (F : Fam n) : Finset (View n 1) := shadow (fun _ => 0) ∅ F
def absent (F : Fam n) := openCuts (univ : Fam n) \ (openCuts F ∪ (openCuts F).image rotate)
def losses (F : Fam n) (x y : Fin n) :=
  (absent F).filter (fun e => e.1 x = 0 ∧ e.1 y = 1)

lemma mem_open {e : View n 1} :
    e ∈ openCuts F ↔ ∃ (d : Paint n 1) (w : Word n), w ∈ F ∧ code d w = e := by
  simp [openCuts,mem_shadow]

lemma mem_panel {e : View n 1} (xy : x ≠ y) :
    e ∈ panel F x y ↔ e ∈ openCuts F ∧ e.1 x = 0 ∧ e.1 y = 1 := by
  rw [panel,mem_shadow]
  constructor
  · rintro ⟨c,cc,w,ww,rfl⟩
    exact ⟨mem_open.mpr ⟨c,w,ww,rfl⟩, by simpa [tint,code] using cc x (by simp),
      by simpa [tint,code,Ne.symm xy] using cc y (by simp)⟩
  rintro ⟨h,hx,hy⟩
  obtain ⟨c,w,ww,rfl⟩ := mem_open.mp h
  refine ⟨c,?_,w,ww,rfl⟩
  intro a ha
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl | rfl
  · simpa [code,tint] using hx
  · simpa [code,tint,Ne.symm xy] using hy

lemma triangle (F : Fam n) (x y z : Fin n) :
    (losses F x z).card ≤ (losses F x y).card + (losses F y z).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro e he
  obtain ⟨a,b,c⟩ := mem_filter.mp he
  by_cases ty : e.1 y = 0
  · exact mem_union_right _ (mem_filter.mpr ⟨a,ty,c⟩)
  have h : e.1 y = 1 := by
    rcases (show ∀ a : Fin 2, a = 0 ∨ a = 1 from by decide) (e.1 y) with e|e
    · exact (ty e).elim
    exact e
  exact mem_union_left _ (mem_filter.mpr ⟨a,b,h⟩)

lemma budget (hn : 3 ≤ n) (ha : Anti F (n-3)) (xy : x ≠ y) :
    2 * (panel F x y).card + (losses F x y).card ≤
      (n+1)*n.descFactorial (n-3) := by
  let U := panel (univ : Fam n) x y
  let W := panel F x y ∪ (panel F x y).image rotate
  have sub : W ⊆ U := by
    intro e he
    refine (mem_panel xy).mpr ?_
    rcases mem_union.mp he with h | h
    · obtain ⟨o,dx,dy⟩ := (mem_panel xy).mp h
      obtain ⟨d,w,_,rfl⟩ := mem_open.mp o
      exact ⟨mem_open.mpr ⟨d,w,mem_univ _,rfl⟩,dx,dy⟩
    obtain ⟨v,vv,rfl⟩ := mem_image.mp h
    obtain ⟨o,dx,dy⟩ := (mem_panel xy).mp vv
    obtain ⟨d,w,_,rfl⟩ := mem_open.mp o
    exact ⟨mem_open.mpr ⟨d,revWord w,mem_univ _,(rotate_code ..).symm⟩,dx,dy⟩
  have low : losses F x y ⊆ U \ W := by
    intro e he
    obtain ⟨a,b,c⟩ := mem_filter.mp he
    obtain ⟨t,m⟩ := mem_sdiff.mp a
    refine mem_sdiff.mpr ⟨(mem_panel xy).mpr ⟨t,b,c⟩,fun w => m ?_⟩
    rcases mem_union.mp w with h | h
    · exact mem_union_left _ ((mem_panel xy).mp h).1
    obtain ⟨v,vv,rfl⟩ := mem_image.mp h
    exact mem_union_right _ (mem_image.mpr ⟨v,((mem_panel xy).mp vv).1,rfl⟩)
  have eq : W.card = 2 * (panel F x y).card := by
    have h : ∀ a ∈ F, ∀ b ∈ F, 1+2 ≤ ulam_lcs n a b := by
      simpa only [Anti,Nat.sub_sub_self hn] using ha
    unfold W panel
    rw [card_union_of_disjoint (separates _ _ F F h),card_image_of_injective _ inj_rotate,two_mul]
  have high : U.card ≤ (n+1).descFactorial (n-({x,y} : Pool n).card) := by
    refine ulam_colored_trace_count _ _ _ ?_
    intro f _ g _ i a ha' b hb'
    obtain ⟨ha',ea⟩ := mem_filter.mp ha'
    obtain ⟨hb',eb⟩ := mem_filter.mp hb'
    have e : a = b := by
      simp only [mem_insert,mem_singleton] at ha' hb'
      have h : a = x ∨ a = y := ha'
      have k : b = x ∨ b = y := hb'
      have l := ea.trans eb.symm
      rcases h with h|h <;> rcases k with k|k <;> subst a <;> subst b <;>
        first | rfl | simp [tint,Ne.symm xy] at l
    subst b
    simp
  rw [show ({x,y} : Pool n).card=2 by simp [xy],
    show n-2=(n-3)+1 by omega, Nat.succ_descFactorial_succ] at high
  have u := card_sdiff_add_card_eq_card sub
  have v := card_le_card low
  omega

lemma covered (xy : x ≠ y) (h : (losses F x y).card = 0) :
    Covers F x ∧ Covers F y := by
  have hit (d : Paint n 1) (hx : d x = 0) (hy : d y = 1) (w : Word n) :
      ∃ a ∈ F, Agree d univ w a ∨ Agree d univ w (revWord a) := by
    have ok : code d w ∈ openCuts F ∪ (openCuts F).image rotate := by
      by_contra e
      have t : code d w ∈ losses F x y := mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨mem_open.mpr ⟨d,w,mem_univ _,rfl⟩,e⟩,hx,hy⟩
      rw [card_eq_zero.mp h] at t
      exact notMem_empty _ t
    rcases mem_union.mp ok with a | a
    · obtain ⟨b,a,fa,eq⟩ := mem_open.mp a
      have eb : b=d := congrArg Prod.fst eq
      subst b
      exact ⟨a,fa,Or.inl ((eq_code ..).mp eq.symm)⟩
    obtain ⟨v,vv,ev⟩ := mem_image.mp a
    obtain ⟨b,a,fa,rfl⟩ := mem_open.mp vv
    rw [rotate_code] at ev
    have eb : b=d := congrArg Prod.fst ev
    subst b
    exact ⟨a,fa,Or.inr ((eq_code ..).mp ev.symm)⟩
  have aux (i : Fin n) (d : Paint n 1) (b : Fin 2) (hx : d x = 0) (hy : d y = 1)
      (hd : ∀ j, j ≠ i → d j = b) : Covers F i := by
    intro w
    obtain ⟨a,fa,alt⟩ := hit d hx hy w
    have sub : univ.erase i ⊆ part d univ b := fun j hj =>
      mem_filter.mpr ⟨mem_univ _,hd j (mem_erase.mp hj).1⟩
    refine ⟨a,fa,?_⟩
    rcases alt with e|e
    · exact Or.inl ((e b).mono sub)
    right
    intro u hu v hv
    rw [((e b).mono sub u hu v hv),turn]
  exact ⟨aux x (tint x) 1 (by simp [tint]) (by simp [tint,Ne.symm xy])
    (by intro j hj; simp [tint,hj]),
    aux y (fun j => if j = y then 1 else 0) 0 (by simp [xy]) (by simp)
    (by intro j hj; simp [hj])⟩
end
end UTraceCost

open UTraceCost

theorem ulam_trace_path {n : ℕ} (hn : 3 ≤ n) (F : Fam n) (ha : Anti F (n-3))
    {x y z : Fin n} (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z)
    (test : (n+1)*F.card ≤ (panel F x y).card + (panel F y z).card) :
    2*((n+1)*F.card) + (losses F x z).card ≤ 2*((n+1)*n.descFactorial (n-3)) ∧
    F.card ≤ n.descFactorial (n-3) ∧
    (n.descFactorial (n-3) ≤ F.card →
      Covers F x ∧ Covers F y ∧ Covers F z) := by
  have h := budget hn ha xy
  have k := budget hn ha yz
  have t := triangle F x y z
  have step : 2*((n+1)*F.card)+(losses F x z).card ≤
      2*((n+1)*n.descFactorial (n-3)) := by omega
  have ub : F.card ≤ n.descFactorial (n-3) :=
    Nat.le_of_mul_le_mul_left (by omega : (n+1)*F.card ≤ (n+1)*n.descFactorial (n-3)) (by omega)
  refine ⟨step,ub,fun big => ?_⟩
  have e := congrArg (fun i => (n+1)*i) (le_antisymm ub big)
  change (n+1)*F.card = (n+1)*n.descFactorial (n-3) at e
  exact ⟨(covered xy (by omega : (losses F x y).card = 0)).1,
      (covered yz (by omega : (losses F y z).card = 0)).1,
      (covered xz (by omega : (losses F x z).card = 0)).2⟩
