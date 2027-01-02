import AFTD.Prelude
import AFTD.Kb.Tcs.TwoWeaklyCompatibleProperFanBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFanMarkerSynchronization
import AFTD.Kb.Tcs.TwoWeaklyCompatibleProjectedFanMarkers
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFiveFanLoss
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFanProjectionCredit
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFanProjectionInequality

/-!
# two_weakly_compatible_repeated_fan_marker

Topic: combinatorics   Node: 543f374a3345

Provenance: helper lemma. OP-3554. IN-3552 experiments 101792 and 101801 on repeated markers. The three chains and proper-rank estimate from two_weakly_compatible_proper_fan_bound.

Consider a 2-weakly compatible family representing all splits with a side of size at most two. Take a three-tag fan on P with every tag together with the outside block A represented, P and A disjoint, |A| ≥ 4 and at least three residual labels outside their union. Fix a residual i. Let D be a subset of A such that for each a in D, two incomparable sides through i meet A just at a and avoid P. Then any side through i with exactly one tag and at least one outside label contains D. Also the projected thick loss at i, the cardinality of SplitAccount.lastFace S A P i, plus twice the larger of |D| and 2 is at most twice |A|.
-/

set_option maxHeartbeats 2400000
namespace SplitForced
open Finset OP2807.Bridge SyncFan

lemma mandatory {n : ℕ} {S : Finset (Finset (Fin n))}
    {A P U V B : Finset (Fin n)} {i p a : Fin n}
    (fan : Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (hi : i ∈ (A ∪ P)ᶜ) (ha : a ∈ A)
    (su : Side S U) (sv : Side S V) (um : U ∩ A = {a}) (vm : V ∩ A = {a})
    (ut : U ∩ P = ∅) (vt : V ∩ P = ∅) (iu : i ∈ U) (iv : i ∈ V)
    (uv : ¬ U ⊆ V) (vu : ¬ V ⊆ U)
    (hp : p ∈ P) (hit : Hit S A P i p B) (ne : B.Nonempty) : a ∈ B := by
  by_contra miss
  obtain ⟨W,f,iw⟩ := hit
  obtain ⟨b,hb⟩ := ne
  have ba := f.sub hb
  have bw := (f.part ba).mpr hb
  have aw := mt (f.part ha).mp miss
  have diff := ne_of_mem_of_not_mem hb miss
  have part {M : Finset (Fin n)} (hm : M ∩ A = {a}) {c : Fin n} (hc : c ∈ A) :
      c ∈ M ↔ c = a := by
    rw [← mem_singleton,← hm,mem_inter,and_iff_left hc]
  have au := (part um ha).mpr rfl
  have av := (part vm ha).mpr rfl
  have du := disjoint_iff_inter_eq_empty.mpr ut
  have dv := disjoint_iff_inter_eq_empty.mpr vt
  have outside {x t : Fin n} (hx : x ∈ (A ∪ P)ᶜ) (ht : t ∈ P) :
      x ∉ insert t A := by
    intro h
    apply mem_compl.mp hx
    rcases mem_insert.mp h with rfl|v
    · exact mem_union_right _ ht
    exact mem_union_left _ v
  -- Dual nesting at i,j using the two tags absent from both sides.
  have excludes {M : Finset (Fin n)} {j : Fin n} (s : Side S M)
      (hm : M ∩ A = {a}) (dm : Disjoint M P) (im : i ∈ M) (jm : j ∈ M)
      (hj : j ∈ (A ∪ P)ᶜ) (ij : i ≠ j) : j ∉ W := by
    intro jw
    obtain ⟨q,hq,r,hr,qr,qp,rp⟩ := SplitFive.others fan.1 hp
    exact four (p := i) (q := j) (a := q) (b := r) (c := a) (d := b)
      ok ij (fan.2.2 r hr).flip (fan.2.2 q hq).flip s f.1
      (mem_compl.mpr (outside hi hr)) (mem_compl.mpr (outside hi hq)) im iw
      (mem_compl.mpr (outside hj hr)) (mem_compl.mpr (outside hj hq)) jm jw
      (mem_compl.mpr (by simp [qr,disjoint_left.mp fan.2.1.symm hq]))
      (fun h => mem_compl.mp h (mem_insert_self _ _))
      (disjoint_left.mp dm.symm hq) (mt (f.tag hq).mp qp)
      (fun h => mem_compl.mp h (mem_insert_self _ _))
      (mem_compl.mpr (by simp [qr.symm,disjoint_left.mp fan.2.1.symm hr]))
      (disjoint_left.mp dm.symm hr) (mt (f.tag hr).mp rp)
      (fun h => mem_compl.mp h (mem_insert_of_mem ha))
      (fun h => mem_compl.mp h (mem_insert_of_mem ha)) ((part hm ha).mpr rfl) aw
      (fun h => mem_compl.mp h (mem_insert_of_mem ba))
      (fun h => mem_compl.mp h (mem_insert_of_mem ba)) (mt (part hm ba).mp diff) bw
  obtain ⟨y,yu,yv⟩ := not_subset.mp uv
  obtain ⟨z,zv,zu⟩ := not_subset.mp vu
  have hy : y ∈ (A ∪ P)ᶜ := by
    refine mem_compl.mpr fun h => ?_
    rcases mem_union.mp h with h|h
    · exact yv ((part vm h).mpr ((part um h).mp yu))
    exact disjoint_left.mp du yu h
  have hz : z ∈ (A ∪ P)ᶜ := by
    refine mem_compl.mpr fun h => ?_
    rcases mem_union.mp h with h|h
    · exact zu ((part um h).mpr ((part vm h).mp zv))
    exact disjoint_left.mp dv zv h
  have yw := excludes su um du iu yu hy (ne_of_mem_of_not_mem iv yv)
  have zw := excludes sv vm dv iv zv hz (ne_of_mem_of_not_mem iu zu)
  exact four (p := p) (q := b) (a := a) (b := i) (c := y) (d := z)
    ok (ne_of_mem_of_not_mem hp (disjoint_left.mp fan.2.1 ba))
    (fan.2.2 p hp) f.1 sv.flip su.flip
    (mem_insert_self _ _) ((f.tag hp).mpr rfl)
    (mem_compl.mpr (disjoint_left.mp dv.symm hp)) (mem_compl.mpr (disjoint_left.mp du.symm hp))
    (mem_insert_of_mem ba) bw
    (mem_compl.mpr (mt (part vm ba).mp diff)) (mem_compl.mpr (mt (part um ba).mp diff))
    (mem_insert_of_mem ha) aw (fun h => mem_compl.mp h av) (fun h => mem_compl.mp h au)
    (outside hi hp) iw (fun h => mem_compl.mp h iv) (fun h => mem_compl.mp h iu)
    (outside hy hp) yw (mem_compl.mpr yv) (fun h => mem_compl.mp h yu)
    (outside hz hp) zw (fun h => mem_compl.mp h zv) (mem_compl.mpr zu)

end SplitForced
namespace SplitForced
open Finset OP2807.Bridge SplitCredit SplitAccount SplitProper

lemma limit {n : ℕ} {S : Finset (Finset (Fin n))} {A P D : Finset (Fin n)} {i : Fin n}
    (fan : OP2807.Bridge.Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (ha : 4 ≤ A.card) (hk : 3 ≤ (A ∪ P)ᶜ.card) (hi : i ∈ (A ∪ P)ᶜ)
    (per : ∀ V : Finset (Fin n), V.card ≤ 2 → OP2807.Bridge.Side S V)
    (sub : D ⊆ A) (big : 2 ≤ D.card)
    (forced : ∀ p ∈ P, ∀ B ∈ SplitProper.path S A P i p, D ⊆ B) :
    (SplitAccount.lastFace S A P i).card + 2*D.card ≤ 2*A.card := by
  classical
  have low {F : Finset (Finset (Fin n))} (v : SplitProper.Path A F) :
      ∃ B ∈ F, F.card + B.card ≤ A.card + 1 := by
    obtain ⟨B,b,least⟩ := exists_min_image F Finset.card ⟨A,v.top⟩
    have ranks : F.image Finset.card ⊆ Icc B.card A.card := by
      intro k h
      obtain ⟨C,c,rfl⟩ := mem_image.mp h
      exact mem_Icc.mpr ⟨least C c,card_le_card (v.chain.1 _ c)⟩
    have bound := card_le_card ranks
    rw [v.ranks.2,Nat.card_Icc] at bound
    have le := least A v.top
    exact ⟨B,b,by omega⟩
  obtain ⟨K,kd,ks⟩ := exists_subset_card_eq big
  have f : SplitAccount.Data S A P K := ⟨fan,ok,ha,hk,kd.trans sub,ks⟩
  obtain ⟨p,q,r,pq,pr,qr,e⟩ := card_eq_three.mp fan.1
  have hp : p ∈ P := by rw [e]; simp
  have hq : q ∈ P := by rw [e]; simp
  have hr : r ∈ P := by rw [e]; simp
  obtain ⟨u,up,lp⟩ := path_info f hi per hp
  obtain ⟨v,vq,lq⟩ := path_info f hi per hq
  obtain ⟨w,wr,lr⟩ := path_info f hi per hr
  obtain ⟨B,b,bp⟩ := low u
  obtain ⟨C,c,cq⟩ := low v
  obtain ⟨E,j,jr⟩ := low w
  have db := forced p hp B b
  have dc := forced q hq C c
  have de := forced r hr E j
  -- A label omitted by the three minima would follow two distinct
  -- members of D in all three paths.
  have cover : A ⊆ B ∪ C ∪ E := by
    intro z hz
    by_contra outside
    have zb : z ∉ B := fun zz => outside (mem_union_left _ (mem_union_left _ zz))
    have zc : z ∉ C := fun zz => outside (mem_union_left _ (mem_union_right _ zz))
    have ze : z ∉ E := fun zz => outside (mem_union_right _ zz)
    obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp big
    exact credit_block f hi hp hq hr pq pr qr u.chain v.chain w.chain lp lq lr
      (sub hx) (sub hy) hz xy
      ⟨⟨B,b,db hx,zb⟩,⟨C,c,dc hx,zc⟩,⟨E,j,de hx,ze⟩⟩
      ⟨⟨B,b,db hy,zb⟩,⟨C,c,dc hy,zc⟩,⟨E,j,de hy,ze⟩⟩
  have lower : A.card + 2*D.card ≤ B.card + C.card + E.card := by
    have bc : D ⊆ B ∩ C := fun _ hx => mem_inter.mpr ⟨db hx,dc hx⟩
    have bce : D ⊆ (B ∪ C) ∩ E :=
      fun _ hx => mem_inter.mpr ⟨mem_union_left _ (db hx),de hx⟩
    have h₁ := card_le_card cover
    have h₂ := card_le_card bc
    have h₃ := card_le_card bce
    have h₄ := card_union_add_card_inter B C
    have h₅ := card_union_add_card_inter (B ∪ C) E
    omega
  have len := three (R := lastFace S A P i) (fun W h => by
    obtain ⟨t,ht,tag,_⟩ := lifts f hi (notMem_erase _ _) (erase_subset i _) h
    exact ⟨t,ht,tag⟩) e pq pr qr
  unfold Cards at up vq wr
  omega

end SplitForced

theorem two_weakly_compatible_repeated_fan_marker {n : ℕ} {S : Finset (Finset (Fin n))}
    {A P D : Finset (Fin n)} {i : Fin n}
    (fan : OP2807.Bridge.Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (ha : 4 ≤ A.card) (hk : 3 ≤ (A ∪ P)ᶜ.card) (hi : i ∈ (A ∪ P)ᶜ)
    (per : ∀ V : Finset (Fin n), V.card ≤ 2 → OP2807.Bridge.Side S V)
    (sub : D ⊆ A)
    (repeatMark : ∀ a ∈ D, ∃ U V : Finset (Fin n),
      OP2807.Bridge.Side S U ∧ OP2807.Bridge.Side S V ∧ U ∩ A = {a} ∧ V ∩ A = {a} ∧
      U ∩ P = ∅ ∧ V ∩ P = ∅ ∧ i ∈ U ∧ i ∈ V ∧ ¬U ⊆ V ∧ ¬V ⊆ U) :
    (∀ p ∈ P, ∀ B, SyncFan.Hit S A P i p B → B.Nonempty → D ⊆ B) ∧
    (SplitAccount.lastFace S A P i).card + 2 * max D.card 2 ≤ 2 * A.card := by
  have incl (p) (hp : p ∈ P) (B) (h : SyncFan.Hit S A P i p B) (ne : B.Nonempty) : D ⊆ B := by
    intro a hd
    obtain ⟨U,V,u,v,um,vm,ut,vt,iu,iv,l,r⟩ := repeatMark a hd
    exact SplitForced.mandatory fan ok hi (sub hd) u v um vm ut vt iu iv l r hp h ne
  refine ⟨incl,?_⟩
  by_cases big : 2 ≤ D.card
  · rw [max_eq_left big]
    obtain ⟨K,ka,ks⟩ := Finset.exists_subset_card_eq (show 2 ≤ A.card by omega)
    have f : SplitAccount.Data S A P K := ⟨fan,ok,ha,hk,ka,ks⟩
    refine SplitForced.limit fan ok ha hk hi per sub big ?_
    intro p hp B hb
    obtain ⟨path,_,lift⟩ := SplitProper.path_info f hi per hp
    exact incl p hp B (lift B hb).1 (Finset.card_pos.mp (lt_of_lt_of_le (by decide) (path.two B hb)))
  have bound := (two_weakly_compatible_proper_fan_bound fan ok ha hk hi per).1
  omega
