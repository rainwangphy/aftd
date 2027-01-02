import AFTD.Prelude
import AFTD.Kb.Tcs.UlamAnchorGapCoupling
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_peel_colors

Topic: combinatorics   Node: e117fc637a64

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Use the gap matching of ulam_anchor_gap_coupling and the count of ulam_projected_expansion. See state/campaigns/ulam_anticode_conjecture/peel-4048.md

Suppose a and w do not agree on d+1 labels of C. There is a coloring r of C by d colors putting each color in opposite orders. If b agrees with a on C and b,w agree on d+1 labels of C plus a new x, no color has its two counts preceding x in b and w summing to the full size of that color on C.
-/

set_option maxHeartbeats 1400000
open UBound Finset
namespace UPeel
variable {n : ℕ}

noncomputable def pre (a : Word n) (C : Pool n) (i : ℕ) := C.filter fun x => rk a C x < i
def cls (C : Pool n) (r : Fin n → ℕ) (h : ℕ) := C.filter fun x => r x = h
def edge (a w : Word n) (C : Pool n) (r : Fin n → ℕ) (i j h : ℕ) : Prop :=
  (pre a C i ∩ cls C r h).card + (pre w C j ∩ cls C r h).card = (cls C r h).card
def ranked (a w : Word n) (C : Pool n) (d : ℕ) (r : Fin n → ℕ) : Prop :=
  (∀ x ∈ C, r x < d) ∧ ∀ x ∈ C, ∀ y ∈ C, r x = r y → pos a x < pos a y → pos w y < pos w x
def meet (a w : Word n) (C : Pool n) (t : ℕ) : Prop :=
  ∃ U ⊆ C, t ≤ U.card ∧ Same a w U

def slots (R : Finset ℕ) (u : ℕ) := (R.image fun i => 2*i) ∪ (if u ∈ R then {2*u+1} else ∅)

end UPeel

namespace UPeel
open UBound Finset UPacket

-- Restrict the common predecessor ranks in UGap.ranks to the anchor set.
private lemma palette {n d : ℕ} (a w : Word n) (C : Pool n)
    (bad : ¬ meet a w C (d+1)) : ∃ r, ranked a w C d r := by
  let P (x : Fin n) := C.filter fun z => pos a z < pos a x ∧ pos w z < pos w x
  let r (x : Fin n) := (P x).card - UBound.dist a w (P x)
  have chain_bound {S T : Pool n} (sub : S ⊆ T) (ch : Same a w S) :
      S.card ≤ T.card - UBound.dist a w T := by
    have agree : Same a w (T \ (T \ S)) := by
      refine ch.mono ?_
      intro z hz
      obtain ⟨zt,hn⟩ := mem_sdiff.mp hz
      by_contra zn
      exact hn (mem_sdiff.mpr ⟨zt,zn⟩)
    have hd := UBound.dist_le agree
    rw [card_sdiff_of_subset sub] at hd
    have := card_le_card sub
    omega
  have extend (x : Fin n) (T : Pool n) (hx : x ∈ T) (hs : P x ⊆ T) :
      r x < T.card - UBound.dist a w T := by
    obtain ⟨D,sub,ed,hchain⟩ := deletion a w (P x)
    have lt (y : Fin n) (hy : y ∈ P x \ D) :
        pos a y < pos a x ∧ pos w y < pos w x :=
      (mem_filter.mp (mem_sdiff.mp hy).1).2
    have hn : x ∉ P x \ D := fun hh => lt_irrefl _ (lt x hh).1
    have ch : Same a w (insert x (P x \ D)) := by
      intro i hi j hj
      rcases mem_insert.mp hi with hi | hi
      · subst i
        rcases mem_insert.mp hj with hj | hj
        · subst j
          simp
        exact iff_of_false (lt j hj).1.asymm (lt j hj).2.asymm
      rcases mem_insert.mp hj with hj | hj
      · subst j
        exact iff_of_true (lt i hi).1 (lt i hi).2
      exact hchain i hi j hj
    have top := chain_bound (insert_subset hx (sdiff_subset.trans hs)) ch
    rw [card_insert_of_notMem hn,card_sdiff_of_subset sub,ed] at top
    exact top
  have short : C.card - UBound.dist a w C ≤ d := by
    obtain ⟨D,dc,sz,agree⟩ := deletion a w C
    by_contra! large
    refine bad ⟨C \ D,sdiff_subset,?_,agree⟩
    rw [card_sdiff_of_subset dc,sz]
    exact large
  refine ⟨r,?_,?_⟩
  · exact fun x hx => (extend x C hx (filter_subset _ _)).trans_le short
  intro x hx y _ eq ax
  rcases lt_trichotomy (pos w x) (pos w y) with wx|wx|wx
  · have lt : r x < r y := by
      refine extend x (P y) (mem_filter.mpr ⟨hx,ax,wx⟩) ?_
      intro z hz
      obtain ⟨zc,za,zw⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨zc,za.trans ax,zw.trans wx⟩
    exact (lt.ne eq).elim
  · exact (ax.ne (congrArg (pos a) (pos_inj w wx))).elim
  exact wx

-- The complementary counts of UGap.edge_flip are now taken in restricted ranks.
lemma flip {n d : ℕ} {a w : Word n} {C : Pool n} {r : Fin n → ℕ} {i j h : ℕ}
    (hr : ranked a w C d r) (e : edge a w C r i j h) (x : Fin n) (hx : x ∈ C)
    (rx : r x = h) : rk a C x < i ↔ ¬ rk w C x < j := by
  let T := cls C r h
  let A := pre a C i ∩ T
  let B := pre w C j ∩ T
  change A.card + B.card = T.card at e
  have sub : A ∪ B ⊆ T := union_subset inter_subset_right inter_subset_right
  have eq := card_union_add_card_inter A B
  have dis : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro y ya yb
    obtain ⟨yi,yt⟩ := mem_inter.mp ya
    have ay : rk a C y < i := (mem_filter.mp yi).2
    have wy : rk w C y < j := (mem_filter.mp (mem_inter.mp yb).1).2
    obtain ⟨yc,ry⟩ := mem_filter.mp yt
    have cover : T ⊆ A ∪ B := by
      intro z zt
      obtain ⟨zc,rz⟩ := mem_filter.mp zt
      by_cases az : rk a C z < i
      · exact mem_union_left _ (mem_inter.mpr ⟨mem_filter.mpr ⟨zc,az⟩,zt⟩)
      have yz := pos_of_rk (ay.trans_le (le_of_not_gt az))
      have wz := hr.2 y yc z zc (ry.trans rz.symm) yz
      exact mem_union_right _ (mem_inter.mpr
        ⟨mem_filter.mpr ⟨zc,(rk_strict zc wz).trans wy⟩,zt⟩)
    have le := card_le_card cover
    have posi := card_pos.mpr (show (A ∩ B).Nonempty from ⟨y,mem_inter.mpr ⟨ya,yb⟩⟩)
    omega
  have full : A ∪ B = T :=
    eq_of_subset_of_card_le sub (by rw [card_union_of_disjoint dis,e])
  have xt : x ∈ T := mem_filter.mpr ⟨hx,rx⟩
  constructor
  · intro ha hb
    exact disjoint_left.mp dis (mem_inter.mpr ⟨mem_filter.mpr ⟨hx,ha⟩,xt⟩)
      (mem_inter.mpr ⟨mem_filter.mpr ⟨hx,hb⟩,xt⟩)
  intro hb
  have hxu : x ∈ A ∪ B := full.symm ▸ xt
  rcases mem_union.mp hxu with ha|hw
  · exact (mem_filter.mp (mem_inter.mp ha).1).2
  exact (hb (mem_filter.mp (mem_inter.mp hw).1).2).elim

end UPeel

open UBound Finset UPacket

theorem ulam_peel_colors {n d : ℕ} (a w : Word n) (C : Pool n)
    (bad : ¬ UPeel.meet a w C (d+1)) :
    ∃ r, UPeel.ranked a w C d r ∧ ∀ b : Word n, Same b a C → ∀ x ∉ C,
      UPeel.meet b w (insert x C) (d+1) → ∀ h < d,
      ¬ UPeel.edge a w C r (rk b C x) (rk w C x) h := by
  obtain ⟨r,hr⟩ := UPeel.palette a w C bad
  refine ⟨r,hr,?_⟩
  rintro b ba x _ ⟨U,sub,sz,same⟩ h hd e
  let S := U.erase x
  have sc : S ⊆ C := by
    intro y hy
    obtain ⟨yx,yu⟩ := mem_erase.mp hy
    exact (mem_insert.mp (sub yu)).resolve_left yx
  have su : S ⊆ U := erase_subset _ _
  have agree : Same a w S := (ba.symm.mono sc).trans (same.mono su)
  have xu : x ∈ U := by
    by_contra hn
    refine bad ⟨S,sc,?_,agree⟩
    unfold S
    rwa [erase_eq_of_notMem hn]
  have lower : d ≤ S.card := by
    unfold S
    rw [card_erase_of_mem xu]
    omega
  -- As in UGap.edge_allowed, the surviving agreement uses every color.
  have inj : Set.InjOn r (S : Set (Fin n)) := by
    intro y hy z hz eq
    rcases lt_trichotomy (pos a y) (pos a z) with lt|eq'|gt
    · exact ((hr.2 y (sc hy) z (sc hz) eq lt).asymm ((agree y hy z hz).mp lt)).elim
    · exact pos_inj a eq'
    exact ((hr.2 z (sc hz) y (sc hy) eq.symm gt).asymm ((agree z hz y hy).mp gt)).elim
  have full : S.image r = range d := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun y hy => mem_range.mpr (hr.1 y (sc hy))
    rw [card_image_of_injOn inj,card_range]
    exact lower
  have hit : h ∈ S.image r := by rw [full]; exact mem_range.mpr hd
  obtain ⟨y,hy,ry⟩ := mem_image.mp hit
  have yc := sc hy
  have opp := UPeel.flip hr e y yc ry
  have rank : rk a C y = rk b C y := by
    unfold rk
    exact congrArg Finset.card (filter_congr fun z hz => ba.symm z hz y yc)
  rw [rank] at opp
  have side : rk b C y < rk b C x ↔ rk w C y < rk w C x := by
    have cmp := same y (su hy) x xu
    exact ⟨fun lt => rk_strict yc (cmp.mp (pos_of_rk lt)),
      fun lt => rk_strict yc (cmp.mpr (pos_of_rk lt))⟩
  by_cases before : rk b C y < rk b C x
  · exact opp.mp before (side.mp before)
  exact before (opp.mpr (mt side.mpr before))
