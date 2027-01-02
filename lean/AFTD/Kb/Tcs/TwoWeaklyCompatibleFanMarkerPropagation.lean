import AFTD.Prelude
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSharpFanUpperBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFanProjectionInequality
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFanProjectionCredit
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFanCreditEquality
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFanMarkerSynchronization
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleProjectedFanMarkers
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFiveFanLoss

/-!
# two_weakly_compatible_fan_marker_propagation

Topic: combinatorics   Node: 7f9573e679fb

Provenance: helper lemma. OP-3554. Extends the projected triangle count using the fan method of AFTD OP-2807 and the split obstruction in arXiv:2612.01710 section 2. See the two-point projection in campaign IN-3552.

Suppose a 2-weakly compatible system has three tags P, disjoint from a set A of m ≥ 4 labels. Each tag together with A is a side. At one residual label i outside A and P some a in A occurs alone as the A-part of a side through i with tag t alone, for every t in P. For each residual j there are two different tags such that at each of ranks 2 and m−1, two sides differing only at j have that tag alone and A-part of the indicated size. Then at some common tag every residual j has a side containing it whose only tag is this one and whose A-part is {a}. At any tag, a side through a residual with only that tag and one label of A always uses a. Among sides of size at least three on each shore oriented with at most one tag, consider those using at most one label of A or all of A and a tag. Keeping a and any other point of A, all the residuals and tags keeps these sides distinct with size at least three on each shore.
-/

set_option maxHeartbeats 2400000
namespace SplitFixed
open Finset OP2807.Bridge SyncFan SplitMarkers
variable {n : ℕ} {S : Finset (Finset (Fin n))} {i j t u w a : Fin n}
  {A P U : Finset (Fin n)}

set_option maxHeartbeats 1200000 in
/-- A singleton through i at the remaining tag must also pass through j. -/
lemma reach (fan : Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (ha : 4 ≤ A.card) (hi : i ∈ (A ∪ P)ᶜ) (hj : j ∈ (A ∪ P)ᶜ) (ij : i ≠ j)
    (ht : t ∈ P) (hu : u ∈ P) (hw : w ∈ P) (tu : t ≠ u) (tw : t ≠ w) (uw : u ≠ w)
    (first : First S A P i a) (jt : SyncFan.Full S A P j t) (iu : SyncFan.Full S A P i u)
    (ja : ∀ B : Finset (Fin n), B.card = 2 → Step S A P j t B → a ∈ B)
    (f : Fib S A P w {a} U) (iU : i ∈ U) : j ∈ U := by
  by_contra jU
  have aa := first.1
  have aU := (f.part aa).mpr (mem_singleton_self a)
  have wU := (f.tag hw).mpr rfl
  have ia : i ∈ Aᶜ := mem_compl.mpr (fun v => mem_compl.mp hi (mem_union_left _ v))
  have ja' : j ∈ Aᶜ := mem_compl.mpr (fun v => mem_compl.mp hj (mem_union_left _ v))
  have iw : i ≠ w := (ne_of_mem_of_not_mem hw
    (show i ∉ P from fun v => mem_compl.mp hi (mem_union_right _ v))).symm
  have lt : 2 < A.card - 1 := by omega
  have outside {x p : Fin n} (hx : x ∈ (A ∪ P)ᶜ) (hp : p ∈ P) :
      x ∉ insert p A := by
    intro m
    apply mem_compl.mp hx
    rcases mem_insert.mp m with rfl|v
    · exact mem_union_right _ hp
    · exact mem_union_left _ v
  have off {p q : Fin n} {B X : Finset (Fin n)} (g : Fib S A P p B X)
      (hq : q ∈ P) (qp : q ≠ p) : q ∉ X := fun v => qp ((g.tag hq).mp v)
  -- A separating row of rank two through j alone conflicts with either
  -- orientation of a penultimate separating row at the other tag.
  have conflict {p q : Fin n} {B D X Y : Finset (Fin n)}
      (hp : p ∈ P) (pq : p ≠ q) (pw : p ≠ w) (qw : q ≠ w)
      (bs : B.card = 2) (ab : a ∈ B) (g : Fib S A P p B X) (jx : j ∈ X) (ix : i ∉ X)
      (ds : D.card = A.card - 1) (ad : a ∈ D) (k : Fib S A P q D Y)
      (sep : (i ∈ Y ∧ j ∉ Y) ∨ (j ∈ Y ∧ i ∉ Y)) : False := by
    obtain ⟨c,cd,cb⟩ := exists_mem_notMem_of_card_lt_card
      (show B.card < D.card by rw [bs,ds]; exact lt)
    have ca := k.sub cd
    have cx : c ∉ X := fun v => cb ((g.part ca).mp v)
    have cy := (k.part ca).mpr cd
    have cu : c ∉ U := fun v => cb ((singleton_subset_iff.mpr ab) ((f.part ca).mp v))
    have ax := (g.part aa).mpr ab
    have ay := (k.part aa).mpr ad
    have px := (g.tag hp).mpr rfl
    rcases sep with ⟨iy,jy⟩|⟨jy,iy⟩
    · have jp : j ≠ p := (ne_of_mem_of_not_mem hp
        (show j ∉ P from fun v => mem_compl.mp hj (mem_union_right _ v))).symm
      exact four (p := j) (q := p) (a := i) (b := w) (c := a) (d := c)
        ok jp (fan.2.2 w hw).flip k.1.flip g.1 f.1.flip
        (mem_compl.mpr (outside hj hw)) (mem_compl.mpr jy) jx (mem_compl.mpr jU)
        (mem_compl.mpr (by simp [pw,disjoint_left.mp fan.2.1.symm hp]))
        (mem_compl.mpr (off k hp pq)) px (mem_compl.mpr (off f hp pw))
        (mem_compl.mpr (outside hi hw)) (fun v => mem_compl.mp v iy) ix
        (fun v => mem_compl.mp v iU)
        (fun v => mem_compl.mp v (mem_insert_self _ _)) (mem_compl.mpr (off k hw qw.symm))
        (off g hw pw.symm) (fun v => mem_compl.mp v wU)
        (fun v => mem_compl.mp v (mem_insert_of_mem aa)) (fun v => mem_compl.mp v ay)
        ax (fun v => mem_compl.mp v aU)
        (fun v => mem_compl.mp v (mem_insert_of_mem ca)) (fun v => mem_compl.mp v cy)
        cx (mem_compl.mpr cu)
    exact four (p := i) (q := w) (a := j) (b := p) (c := a) (d := c)
      ok iw (fan.2.2 p hp).flip k.1.flip f.1 g.1.flip
      (mem_compl.mpr (outside hi hp)) (mem_compl.mpr iy) iU (mem_compl.mpr ix)
      (mem_compl.mpr (by simp [pw.symm,disjoint_left.mp fan.2.1.symm hw]))
      (mem_compl.mpr (off k hw qw.symm)) wU (mem_compl.mpr (off g hw pw.symm))
      (mem_compl.mpr (outside hj hp)) (fun v => mem_compl.mp v jy) jU
      (fun v => mem_compl.mp v jx)
      (fun v => mem_compl.mp v (mem_insert_self _ _)) (mem_compl.mpr (off k hp pq))
      (off f hp pw) (fun v => mem_compl.mp v px)
      (fun v => mem_compl.mp v (mem_insert_of_mem aa)) (fun v => mem_compl.mp v ay)
      aU (fun v => mem_compl.mp v ax)
      (fun v => mem_compl.mp v (mem_insert_of_mem ca)) (fun v => mem_compl.mp v cy)
      cu (mem_compl.mpr cx)
  obtain ⟨B,bs,bt⟩ := jt 2 (by simp)
  obtain ⟨E,es,et⟩ := jt (A.card-1) (by simp)
  obtain ⟨C,cs,cu⟩ := iu 2 (by simp)
  obtain ⟨D,ds,du⟩ := iu (A.card-1) (by simp)
  have ab := ja B bs bt
  have be := hit_mono fan ok (Subset.refl A) hj (bt.hit hj) (et.hit hj)
    (by rw [bs,es]; exact lt.le)
  have ae := be ab
  have ac := (cu.hit hi).contains fan ok hi first (card_pos.mp (by rw [cs]; decide))
  have cd := hit_mono fan ok (Subset.refl A) hi (cu.hit hi) (du.hit hi)
    (by rw [cs,ds]; exact lt.le)
  have ad := cd ac
  -- Orient the lower step at u, then use nesting to orient its upper step.
  obtain ⟨Z,gz,iz,upz⟩ := cu
  have jz : j ∉ Z := by
    intro m
    obtain ⟨V,gv,jv,upv⟩ := et
    by_cases iv : i ∈ V
    · exact conflict hu tu.symm uw tw cs ac gz m iz es ae gv (Or.inl ⟨iv,jv⟩)
    exact conflict hu tu.symm uw tw cs ac gz m iz es ae (gv.add hj upv)
      (Or.inr ⟨mem_insert_self _ _,fun v => (mem_insert.mp v).elim ij iv⟩)
  obtain ⟨W,gw,iw',upw⟩ := du
  have jw : j ∉ W := by
    intro m
    have big : 2 ≤ (C ∩ D).card := by rw [inter_eq_left.mpr cd]; exact cs.ge
    rcases (gz.add hi upz).nestR gw fan ok big with s|s
    · exact iw' (mem_inter.mp (s (mem_inter.mpr ⟨mem_insert_self _ _,ia⟩))).1
    exact (mem_insert.mp (mem_inter.mp (s (mem_inter.mpr ⟨m,ja'⟩))).1).elim ij.symm jz
  have gy := gw.add hi upw
  have iy := mem_insert_self i W
  have jy : j ∉ insert i W := fun v => (mem_insert.mp v).elim ij.symm jw
  -- At t the two ends now give both the separate and the joint trace.
  obtain ⟨X,gx,jx,upx⟩ := bt
  have ix : i ∈ X := by
    by_contra v
    exact conflict ht tu tw uw bs ab (gx.add hj upx) (mem_insert_self _ _)
      (fun m => (mem_insert.mp m).elim ij v) ds ad gy (Or.inl ⟨iy,jy⟩)
  have upper : ∃ V, Fib S A P t E V ∧ i ∈ V ∧ j ∉ V := by
    obtain ⟨V,gv,jv,upv⟩ := et
    refine ⟨V,gv,?_,jv⟩
    have big : 2 ≤ (B ∩ E).card := by rw [inter_eq_left.mpr be]; exact bs.ge
    rcases gx.nestR (gv.add hj upv) fan ok big with s|s
    · exact (mem_insert.mp (mem_inter.mp (s (mem_inter.mpr ⟨ix,ia⟩))).1).elim
        (fun eq => (ij eq).elim) id
    exact (jx (mem_inter.mp (s (mem_inter.mpr ⟨mem_insert_self _ _,ja'⟩))).1).elim
  have single := singleton_subset_iff.mpr ab
  have ne : i ≠ a := (ne_of_mem_of_not_mem aa (mem_compl.mp ia)).symm
  -- The joint row and the longer separating row have the same tag.
  -- The other tag furnishes the second private label.
  have finish {p q : Fin n} {L M J V N R : Finset (Fin n)}
      (hq : q ∈ P) (qp : q ≠ p) (pw : p ≠ w) (qw : q ≠ w)
      (l : Fib S A P p L J) (il : i ∈ J) (jl : j ∈ J) (al : a ∈ L) (lb : L ⊆ B)
      (m : Fib S A P q M V) (im : i ∈ V) (jm : j ∉ V) (am : a ∈ M) (mb : M ⊆ B)
      (k : Fib S A P p N R) (ik : i ∈ R) (jk : j ∉ R) (ak : a ∈ N)
      (ns : N.card = A.card - 1) : False := by
    obtain ⟨c,nc,bc⟩ := exists_mem_notMem_of_card_lt_card
      (show B.card < N.card by rw [bs,ns]; exact lt)
    have ca := k.sub nc
    have miss : c ∉ U := fun v => bc (single ((f.part ca).mp v))
    exact four (p := i) (q := a) (a := j) (b := q) (c := w) (d := c)
      ok ne l.1 m.1 f.1 k.1
      il im iU ik ((l.part aa).mpr al) ((m.part aa).mpr am) aU ((k.part aa).mpr ak)
      jl jm jU jk
      (off l hq qp) ((m.tag hq).mpr rfl) (off f hq qw) (off k hq qp)
      (off l hw pw.symm) (off m hw qw.symm) wU (off k hw pw.symm)
      (fun v => bc (lb ((l.part ca).mp v))) (fun v => bc (mb ((m.part ca).mp v)))
      miss ((k.part ca).mpr nc)
  obtain ⟨T,k,it⟩ := first.2 u hu
  by_cases z : j ∈ T
  · exact finish ht tu uw tw k it z (mem_singleton_self _) single
      gx ix jx ab (Subset.refl _) gy iy jy ad ds
  obtain ⟨V,gv,iv,jv⟩ := upper
  exact finish hu tu.symm tw uw (gx.add hj upx) (mem_insert_of_mem ix) (mem_insert_self _ _)
    ab (Subset.refl _) k it z (mem_singleton_self _) single gv iv jv ae es

end SplitFixed
namespace SplitFixed
open Finset OP2807.Bridge SyncFan SplitMarkers
variable {n : ℕ} {S : Finset (Finset (Fin n))} {i j p q r a b c : Fin n}
  {A P B U V W : Finset (Fin n)}

/-- At a shared rank-two part, a separating p-row and the opposite
singleton p-row cannot coexist with a joint q-row. -/
private lemma shared_cross (fan : Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (hi : i ∈ (A ∪ P)ᶜ) (hj : j ∈ (A ∪ P)ᶜ)
    (hp : p ∈ P) (hr : r ∈ P) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (bb : b ∈ B) (ca : c ∈ A) (cb : c ∉ B)
    (u : Fib S A P q B U) (iu : i ∈ U) (ju : j ∈ U)
    (v : Fib S A P p {b} V) (iv : i ∉ V) (jv : j ∈ V)
    (w : Fib S A P p B W) (iw : i ∈ W) (jw : j ∉ W) : False := by
  have ba := u.sub bb
  have rb := disjoint_left.mp fan.2.1.symm hr
  have rc := (ne_of_mem_of_not_mem ca rb).symm
  have outside {x : Fin n} (hx : x ∈ (A ∪ P)ᶜ) : x ∉ insert r A := by
    intro h
    apply mem_compl.mp hx
    rcases mem_insert.mp h with rfl|m
    · exact mem_union_right _ hr
    · exact mem_union_left _ m
  have off {x : Fin n} {X : Finset (Fin n)} (hx : x ∈ X) : x ∉ Xᶜ :=
    fun m => mem_compl.mp m hx
  have cv : c ∉ V := fun m => cb ((mem_singleton.mp ((v.part ca).mp m)).symm ▸ bb)
  exact four (p := r) (q := c) (a := p) (b := i) (c := j) (d := b)
    ok rc u.1.flip v.1.flip w.1.flip (fan.2.2 r hr)
    (mem_compl.mpr fun m => qr ((u.tag hr).mp m).symm)
    (mem_compl.mpr fun m => pr ((v.tag hr).mp m).symm)
    (mem_compl.mpr fun m => pr ((w.tag hr).mp m).symm) (mem_insert_self _ _)
    (mem_compl.mpr fun m => cb ((u.part ca).mp m)) (mem_compl.mpr cv)
    (mem_compl.mpr fun m => cb ((w.part ca).mp m)) (mem_insert_of_mem ca)
    (mem_compl.mpr fun m => pq ((u.tag hp).mp m))
    (off ((v.tag hp).mpr rfl)) (off ((w.tag hp).mpr rfl))
    (by simp [pr,disjoint_left.mp fan.2.1.symm hp])
    (off iu) (mem_compl.mpr iv) (off iw) (outside hi)
    (off ju) (off jv) (mem_compl.mpr jw) (outside hj)
    (off ((u.part ba).mpr bb)) (off ((v.part ba).mpr (mem_singleton_self _)))
    (off ((w.part ba).mpr bb)) (mem_insert_of_mem ba)

set_option maxHeartbeats 1600000 in
lemma shared (fan : Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (ha : 4 ≤ A.card) (hi : i ∈ (A ∪ P)ᶜ) (hj : j ∈ (A ∪ P)ᶜ) (ij : i ≠ j)
    (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (first : First S A P i a) (ip : SyncFan.Full S A P i p) (iq : SyncFan.Full S A P i q)
    (jp : SyncFan.Full S A P j p) (jq : SyncFan.Full S A P j q)
    (f : Fib S A P r {a} U) (iu : i ∈ U) (ju : j ∈ U)
    (m : Hit S A P j p {b}) : b = a := by
  by_contra ba
  obtain ⟨B,bs,bi,bj⟩ := common_two fan ok ha hi hj ij ip jp
  have ab := (bi.hit hi).contains fan ok hi first (card_pos.mp (by omega))
  have bb := hit_mono fan ok (Subset.refl A) hj m (bj.hit hj)
    (by rw [card_singleton,bs]; decide) (mem_singleton_self b)
  obtain ⟨C,cs,ci,cj⟩ := common_two fan ok ha hi hj ij iq jq
  have ac := (ci.hit hi).contains fan ok hi first (card_pos.mp (by omega))
  have joint : ∃ X, Fib S A P q C X ∧ i ∈ X ∧ j ∈ X := by
    obtain ⟨Y,g,iy⟩ := ci.hit hi
    obtain ⟨Z,k,jz⟩ := cj.hit hj
    have ia : i ∈ Aᶜ := mem_compl.mpr fun h => mem_compl.mp hi (mem_union_left _ h)
    have ja : j ∈ Aᶜ := mem_compl.mpr fun h => mem_compl.mp hj (mem_union_left _ h)
    rcases g.nestR k fan ok (by rw [inter_self,cs]) with s|s
    · exact ⟨Z,k,(mem_inter.mp (s (mem_inter.mpr ⟨iy,ia⟩))).1,jz⟩
    · exact ⟨Y,g,iy,(mem_inter.mp (s (mem_inter.mpr ⟨jz,ja⟩))).1⟩
  obtain ⟨X,g,ix,jx⟩ := joint
  obtain ⟨V,v,jv,up⟩ := bj
  obtain ⟨I,l,ii⟩ := first.2 p hp
  have ji : j ∉ I := by
    intro h
    exact ba (mem_singleton.mp (hit_mono fan ok (Subset.refl A) hj m
      (show Hit S A P j p {a} from ⟨I,l,h⟩) (by simp) (mem_singleton_self b)))
  obtain ⟨J,k,jj⟩ := m
  have ij' : i ∉ J := by
    intro h
    have hit : Hit S A P i p {b} := ⟨J,k,h⟩
    exact ba (mem_singleton.mp (hit.contains fan ok hi first (singleton_nonempty _))).symm
  have aa := first.1
  have hb := v.sub bb
  have both : i ∈ U ∧ j ∈ U := ⟨iu,ju⟩
  have bc : b ∈ C := by
    by_contra miss
    have pb := ne_of_mem_of_not_mem hp (disjoint_left.mp fan.2.1 hb)
    have off {x : Fin n} {Y : Finset (Fin n)} (hx : x ∈ Y) : x ∉ Yᶜ :=
      fun h => mem_compl.mp h hx
    exact four (p := p) (q := b) (a := j) (b := a) (c := q) (d := r)
      ok pb k.1 v.1 f.1.flip g.1.flip
      ((k.tag hp).mpr rfl) ((v.tag hp).mpr rfl)
      (mem_compl.mpr fun h => pr ((f.tag hp).mp h))
      (mem_compl.mpr fun h => pq ((g.tag hp).mp h))
      ((k.part hb).mpr (mem_singleton_self _)) ((v.part hb).mpr bb)
      (mem_compl.mpr fun h => ba (mem_singleton.mp ((f.part hb).mp h)))
      (mem_compl.mpr fun h => miss ((g.part hb).mp h))
      jj jv (off both.2) (off jx)
      (fun h => ba (mem_singleton.mp ((k.part aa).mp h)).symm)
      ((v.part aa).mpr ab) (off ((f.part aa).mpr (mem_singleton_self _)))
      (off ((g.part aa).mpr ac))
      (fun h => pq ((k.tag hq).mp h).symm) (fun h => pq ((v.tag hq).mp h).symm)
      (mem_compl.mpr fun h => qr ((f.tag hq).mp h)) (off ((g.tag hq).mpr rfl))
      (fun h => pr ((k.tag hr).mp h).symm) (fun h => pr ((v.tag hr).mp h).symm)
      (off ((f.tag hr).mpr rfl)) (mem_compl.mpr fun h => qr ((g.tag hr).mp h).symm)
  have same : C = B :=
    (pair_of_two cs bc ac ba).trans (pair_of_two bs bb ab ba).symm
  subst C
  obtain ⟨c,ca,cb⟩ := exists_mem_notMem_of_card_lt_card (show B.card < A.card by omega)
  by_cases iv : i ∈ V
  · exact shared_cross fan ok hi hj hp hr pq pr qr bb ca cb g ix jx k ij' jj v iv jv
  have out : i ∉ insert j V := fun h => (mem_insert.mp h).elim ij iv
  exact shared_cross fan ok hj hi hp hr pq pr qr ab ca cb g jx ix l ji ii
    (v.add hj up) (mem_insert_self _ _) out

end SplitFixed
namespace SplitFixed
open Finset OP2807.Bridge SyncFan SplitMarkers
variable {n : ℕ} {S : Finset (Finset (Fin n))} {i a : Fin n}
  {A P : Finset (Fin n)}

set_option maxHeartbeats 1200000 in
/-- A first marker reaches every direction at the remaining tag, and no
direction has a different singleton hit at any of the three tags. -/
lemma spread (fan : Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (ha : 4 ≤ A.card) (hi : i ∈ (A ∪ P)ᶜ) (first : First S A P i a)
    (two : ∀ j ∈ (A ∪ P)ᶜ, ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P, [p,q,r].Nodup ∧
      SyncFan.Full S A P j p ∧ SyncFan.Full S A P j q) :
    (∃ r ∈ P, ∀ j ∈ (A ∪ P)ᶜ, Hit S A P j r {a}) ∧
    ∀ j ∈ (A ∪ P)ᶜ, ∀ t ∈ P, ∀ c, Hit S A P j t {c} → c = a := by
  have tags {p q r t : Fin n} (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P)
      (nd : [p,q,r].Nodup) (ht : t ∈ P) : t = p ∨ t = q ∨ t = r := by
    obtain ⟨pq,pr,qr⟩ : p ≠ q ∧ p ≠ r ∧ q ≠ r := by simpa [ne_eq,and_assoc] using nd
    have eq : ({p,q,r} : Finset (Fin n)) = P :=
      eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨hp,insert_subset_iff.mpr ⟨hq,singleton_subset_iff.mpr hr⟩⟩)
        (by rw [fan.1]; simp [pq,pr,qr])
    rwa [← eq,mem_insert,mem_insert,mem_singleton] at ht
  have pair {j x y : Fin n} (hj : j ∈ (A ∪ P)ᶜ) (hx : x ∈ P) (hy : y ∈ P) (xy : x ≠ y) :
      SyncFan.Full S A P j x ∨ SyncFan.Full S A P j y := by
    obtain ⟨p,hp,q,hq,r,hr,nd,jp,jq⟩ := two j hj
    have miss {t : Fin n} (ht : t ∈ P) (no : ¬SyncFan.Full S A P j t) : t = r := by
      rcases tags hp hq hr nd ht with e|e|e
      · subst t; exact (no jp).elim
      · subst t; exact (no jq).elim
      exact e
    by_cases jx : SyncFan.Full S A P j x
    · exact Or.inl jx
    right
    by_contra jy
    exact xy ((miss hx jx).trans (miss hy jy).symm)
  obtain ⟨p,hp,q,hq,r,hr,nd,ip,iq⟩ := two i hi
  obtain ⟨pq,pr,qr⟩ : p ≠ q ∧ p ≠ r ∧ q ≠ r := by simpa [ne_eq,and_assoc] using nd
  obtain ⟨U,f,iu⟩ := first.2 r hr
  -- At a shared full tag the rank-two step at j contains a as well.
  have joint (j) (hj : j ∈ (A ∪ P)ᶜ) : j ∈ U := by
    by_cases ij : i = j
    · subst j; exact iu
    have base {t : Fin n} (it : SyncFan.Full S A P i t) (jt : SyncFan.Full S A P j t) :
        ∀ D : Finset (Fin n), D.card = 2 → Step S A P j t D → a ∈ D := by
      intro D ds dj
      obtain ⟨B,bs,bi,bj⟩ := common_two fan ok ha hi hj ij it jt
      have eq := hit_unique fan ok (Subset.refl A) hj (bj.hit hj) (dj.hit hj) (bs.trans ds.symm)
      rw [← eq]
      exact (bi.hit hi).contains fan ok hi first (card_pos.mp (by rw [bs]; decide))
    rcases pair hj hp hq pq with jp|jq
    · exact reach fan ok ha hi hj ij hp hq hr pq pr qr first jp iq (base ip jp) f iu
    exact reach fan ok ha hi hj ij hq hp hr pq.symm qr pr first jq ip (base iq jq) f iu
  refine ⟨⟨r,hr,fun j hj => ⟨U,f,joint j hj⟩⟩,?_⟩
  intro j hj t ht c m
  by_cases ij : i = j
  · subst j
    exact (mem_singleton.mp (m.contains fan ok hi first (singleton_nonempty _))).symm
  have ju := joint j hj
  have jrHit : Hit S A P j r {a} := ⟨U,f,ju⟩
  have same {x : Fin n} (h : Hit S A P j x {c}) (k : Hit S A P j x {a}) : c = a :=
    mem_singleton.mp (hit_mono fan ok (Subset.refl A) hj h k (by simp) (mem_singleton_self c))
  have other {x y : Fin n} (hx : x ∈ P) (hy : y ∈ P) (xy : x ≠ y)
      (xr : x ≠ r) (yr : y ≠ r) (ix : SyncFan.Full S A P i x) (iy : SyncFan.Full S A P i y)
      (h : Hit S A P j x {c}) : c = a := by
    by_cases jr : SyncFan.Full S A P j r
    · obtain ⟨V,g,iv⟩ := first.2 x hx
      refine same h ⟨V,g,reach fan ok ha hi hj ij hr hy hx yr.symm xr.symm xy.symm
        first jr iy ?_ g iv⟩
      intro B bs bj
      exact hit_mono fan ok (Subset.refl A) hj jrHit (bj.hit hj)
        (by rw [card_singleton,bs]; decide) (mem_singleton_self a)
    exact SplitFixed.shared fan ok ha hi hj ij hx hy hr xy xr yr first ix iy
      ((pair hj hx hr xr).resolve_right jr) ((pair hj hy hr yr).resolve_right jr) f iu ju h
  rcases tags hp hq hr nd ht with e|e|e
  · subst t; exact other hp hq pq pr qr ip iq m
  · subst t; exact other hq hp pq.symm qr pr iq ip m
  subst t
  exact same m jrHit

end SplitFixed
namespace SplitFixed
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture SplitAccount
variable {n : ℕ} {S : Finset (Finset (Fin n))} {i j p r a c : Fin n}
  {A P D W : Finset (Fin n)}

/-- The equal-marker case of the untagged argument needs just one common tag. -/
private lemma commonUntagged (fan : Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (aa : a ∈ A) (hp : p ∈ P) (hi : i ∈ (A ∪ P)ᶜ) (hj : j ∈ (A ∪ P)ᶜ)
    (ij : i ≠ j) (h₁ : Hit S A P i p {a}) (h₂ : Hit S A P j p {a})
    (w : Side S W) (wi : i ∈ W) (wj : j ∈ W) (wp : Disjoint W P)
    (wc : W ∩ A = {c}) : c = a := by
  by_contra ca
  have h : c ∈ W ∩ A := by rw [wc]; simp
  obtain ⟨cw,ca'⟩ := mem_inter.mp h
  have aw : a ∉ W := by
    intro u
    have e : a ∈ W ∩ A := mem_inter.mpr ⟨u,aa⟩
    rw [wc] at e
    exact ca (mem_singleton.mp e).symm
  have outside {x t : Fin n} (hx : x ∈ (A ∪ P)ᶜ) (ht : t ∈ P) :
      x ∉ insert t A := by
    intro hx'
    apply mem_compl.mp hx
    rcases mem_insert.mp hx' with rfl|v
    · exact mem_union_right _ ht
    · exact mem_union_left _ v
  obtain ⟨q,hq,r,hr,qr,qp,rp⟩ := SplitFive.others fan.1 hp
  have force {U : Finset (Fin n)} (f : Fib S A P p {a} U)
      (iu : i ∈ U) (ju : j ∈ U) : False := by
    have off {t : Fin n} (ht : t ∈ P) (ne : t ≠ p) : t ∉ U :=
      fun h => ne ((f.tag ht).mp h)
    have au : a ∈ U := (f.part aa).mpr (mem_singleton_self _)
    have cu : c ∉ U := fun h => ca (mem_singleton.mp ((f.part ca').mp h))
    exact four (p := i) (q := j) (a := q) (b := r) (c := c) (d := a)
      ok ij (fan.2.2 r hr).flip (fan.2.2 q hq).flip w f.1
      (mem_compl.mpr (outside hi hr)) (mem_compl.mpr (outside hi hq)) wi iu
      (mem_compl.mpr (outside hj hr)) (mem_compl.mpr (outside hj hq)) wj ju
      (mem_compl.mpr (by simp [qr, disjoint_left.mp fan.2.1.symm hq]))
      (fun v => mem_compl.mp v (mem_insert_self _ _))
      (disjoint_left.mp wp.symm hq) (off hq qp)
      (fun v => mem_compl.mp v (mem_insert_self _ _))
      (mem_compl.mpr (by simp [qr.symm, disjoint_left.mp fan.2.1.symm hr]))
      (disjoint_left.mp wp.symm hr) (off hr rp)
      (fun v => mem_compl.mp v (mem_insert_of_mem ca'))
      (fun v => mem_compl.mp v (mem_insert_of_mem ca')) cw cu
      (fun v => mem_compl.mp v (mem_insert_of_mem aa))
      (fun v => mem_compl.mp v (mem_insert_of_mem aa)) aw au
  obtain ⟨U,f,iu⟩ := h₁
  obtain ⟨V,g,jv⟩ := h₂
  have au : a ∈ U := (f.part aa).mpr (mem_singleton_self _)
  have av : a ∈ V := (g.part aa).mpr (mem_singleton_self _)
  have cu : c ∉ U := fun v => ca (mem_singleton.mp ((f.part ca').mp v))
  have cv : c ∉ V := fun u => ca (mem_singleton.mp ((g.part ca').mp u))
  have ju : j ∉ U := fun u => force f iu u
  have iv : i ∉ V := fun v => force g v jv
  have pa : p ≠ a := ne_of_mem_of_not_mem hp (disjoint_left.mp fan.2.1 aa)
  exact four (p := p) (q := a) (a := i) (b := j) (c := q) (d := c)
    ok pa f.1 g.1 w.flip (fan.2.2 p hp)
    ((f.tag hp).mpr rfl) ((g.tag hp).mpr rfl)
    (mem_compl.mpr (disjoint_left.mp wp.symm hp)) (mem_insert_self _ _)
    au av (mem_compl.mpr aw) (mem_insert_of_mem aa)
    iu iv (fun v => mem_compl.mp v wi) (outside hi hp)
    ju jv (fun v => mem_compl.mp v wj) (outside hj hp)
    (fun v => qp ((f.tag hq).mp v)) (fun v => qp ((g.tag hq).mp v))
    (mem_compl.mpr (disjoint_left.mp wp.symm hq))
    (by simp [qp, disjoint_left.mp fan.2.1.symm hq])
    cu cv (fun v => mem_compl.mp v cw) (mem_insert_of_mem ca')

private lemma classify (marked : ∀ W, Row S P W → ∀ c, W ∩ A = {c} → c ∈ D)
    (hw : W ∈ thin S A P) :
    (W ⊆ (A \ D)ᶜ ∧ (W ∩ A).card ≤ 1) ∨
    (A ⊆ W ∧ (W ∩ P).card = 1) := by
  obtain ⟨row,h⟩ := mem_thin.mp hw
  by_cases small : (W ∩ A).card ≤ 1
  · refine .inl ⟨?_,small⟩
    intro c cw
    apply mem_compl.mpr
    intro out
    obtain ⟨ca,cd⟩ := mem_sdiff.mp out
    have s : {c} ⊆ W ∩ A := singleton_subset_iff.mpr (mem_inter.mpr ⟨cw,ca⟩)
    exact cd (marked W row c (eq_of_subset_of_card_le s (by simpa)).symm)
  have big : 2 ≤ (W ∩ A).card := by omega
  have z : (W ∩ P).Nonempty := by
    by_contra k
    exact h ⟨big,fun m => (k m).elim⟩
  have eq : W ∩ A = A := eq_of_subset_of_card_le inter_subset_right
    (le_of_not_gt fun lt => h ⟨big,fun _ => lt⟩)
  exact .inr ⟨inter_eq_right.mp eq,le_antisymm row.2.1 (card_pos.mpr z)⟩

/-- The projection in the thin-row bound is lossless for any pair covering
all singleton traces. -/
private lemma keepAll (fan : Fan S A P) (da : D ⊆ A) (sz : D.card = 2)
    (marked : ∀ W, Row S P W → ∀ c, W ∩ A = {c} → c ∈ D) :
    (thin S A P).card ≤ (kept S A P D).card := by
  classical
  let L := (A \ D)ᶜ
  have pl : P ⊆ L := fun _ h => mem_compl.mpr fun k =>
    disjoint_left.mp fan.2.1.symm h (mem_sdiff.mp k).1
  have dl : D ⊆ L := fun _ h => mem_compl.mpr fun k => (mem_sdiff.mp k).2 h
  let T := (thin S A P).image (fun W => W ∩ L)
  have cover {W : Finset (Fin n)} (aw : A ⊆ W) : D ⊆ W ∩ L := subset_inter (da.trans aw) dl
  have conflict {U V : Finset (Fin n)} (u : (U ∩ A).card ≤ 1) (v : A ⊆ V)
      (e : U ∩ L = V ∩ L) : False := by
    have m := cover v
    rw [← e] at m
    have le := card_le_card (subset_inter (m.trans inter_subset_left) da)
    omega
  have size : T.card = (thin S A P).card := by
    apply card_image_of_injOn
    intro U hu V hv e
    change U ∩ L = V ∩ L at e
    rcases classify marked hu with ⟨ul,u⟩|⟨au,_⟩ <;> rcases classify marked hv with ⟨vl,v⟩|⟨av,_⟩
    · rwa [inter_eq_left.mpr ul,inter_eq_left.mpr vl] at e
    · exact (conflict u av e).elim
    · exact (conflict v au e.symm).elim
    ext i
    have m : i ∈ U ∩ L ↔ i ∈ V ∩ L := by rw [e]
    simp only [mem_inter, L, mem_compl,mem_sdiff] at m
    by_cases a : i ∈ A
    · exact iff_of_true (au a) (av a)
    simpa [a] using m
  have le : T ⊆ kept S A P D := by
    intro B hb
    obtain ⟨W,hw,rfl⟩ := mem_image.mp hb
    obtain ⟨_,tag,low,up⟩ := (mem_thin.mp hw).1
    refine mem_filter.mpr ⟨mem_image.mpr ⟨W,hw,Finset.sdiff_eq_inter_compl W (A \ D)⟩,?_,?_⟩
    · rcases classify marked hw with ⟨wl,_⟩|⟨aw,one⟩
      · rwa [inter_eq_left.mpr wl]
      have m : D ∪ (W ∩ P) ⊆ W ∩ L :=
        union_subset (cover aw) (inter_subset_inter (Subset.refl _) pl)
      have dis : Disjoint D (W ∩ P) := (fan.2.1.mono_left da).mono_right inter_subset_right
      have t := card_le_card m
      rwa [card_union_of_disjoint dis,sz,one] at t
    change (W ∩ L).card + 3 ≤ L.card
    have count := card_sdiff_add_card_inter L W
    rw [inter_comm L W] at count
    suffices 3 ≤ (L \ W).card by omega
    rcases classify marked hw with ⟨_,u⟩|⟨aw,_⟩
    · have sub' : (P \ W) ∪ (D \ W) ⊆ L \ W :=
        union_subset (sdiff_subset_sdiff pl (Subset.refl _)) (sdiff_subset_sdiff dl (Subset.refl _))
      have dis : Disjoint (P \ W) (D \ W) :=
        (fan.2.1.symm.mono_right da).mono sdiff_subset sdiff_subset
      have b := card_le_card sub'
      rw [card_union_of_disjoint dis] at b
      have p := card_sdiff_add_card_inter P W
      rw [fan.1,inter_comm] at p
      have d := card_sdiff_add_card_inter D W
      rw [sz,inter_comm] at d
      have m := card_le_card (inter_subset_inter (Subset.refl W) da)
      omega
    have eq : Wᶜ ⊆ L \ W := fun _ h =>
      mem_sdiff.mpr ⟨mem_compl.mpr fun r => mem_compl.mp h (aw (mem_sdiff.mp r).1),mem_compl.mp h⟩
    have w := card_compl_add_card W
    rw [Fintype.card_fin] at w
    exact le_trans (by omega) (card_le_card eq)
  rw [← size]
  exact card_le_card le

lemma retained (fan : Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (ha : a ∈ A) (hr : r ∈ P)
    (common : ∀ i ∈ (A ∪ P)ᶜ, Hit S A P i r {a})
    (unique : ∀ i ∈ (A ∪ P)ᶜ, ∀ t ∈ P, ∀ c, Hit S A P i t {c} → c = a) :
    ∀ e ∈ A, a ≠ e → (thin S A P).card ≤ (kept S A P {a,e}).card := by
  classical
  intro e he ae
  refine keepAll fan (insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr he⟩) (by simp [ae]) ?_
  intro W row c single
  suffices c = a by rw [this]; exact mem_insert_self _ _
  obtain ⟨sw,hp,hw,_⟩ := row
  have count : 2 ≤ (W ∩ (A ∪ P)ᶜ).card + (W ∩ P).card := by
    have h := card_sdiff_add_card_inter W (A ∪ P)
    rw [sdiff_eq_inter_compl,inter_union_distrib_left,single] at h
    have u := card_union_le ({c} : Finset (Fin n)) (W ∩ P)
    rw [card_singleton] at u
    omega
  by_cases z : (W ∩ P).card = 1
  · obtain ⟨t,ht⟩ := card_eq_one.mp z
    obtain ⟨i,ii⟩ := card_pos.mp (show 0 < (W ∩ (A ∪ P)ᶜ).card by omega)
    obtain ⟨iw,hi⟩ := mem_inter.mp ii
    have hit : Hit S A P i t {c} := ⟨W,⟨sw,ht,single⟩,iw⟩
    have tp : t ∈ P := (mem_inter.mp (show t ∈ W ∩ P by rw [ht]; simp)).2
    exact unique i hi t tp c hit
  obtain ⟨j,hj,k,hk,jk⟩ := one_lt_card.mp (show 1 < (W ∩ (A ∪ P)ᶜ).card by omega)
  obtain ⟨jw,jx⟩ := mem_inter.mp hj
  obtain ⟨kw,kx⟩ := mem_inter.mp hk
  have wp : Disjoint W P := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  exact commonUntagged fan ok ha hr jx kx jk (common j jx) (common k kx) sw jw kw wp single

end SplitFixed

theorem two_weakly_compatible_fan_marker_propagation {n : ℕ}
    {S : Finset (Finset (Fin n))} {A P : Finset (Fin n)} {i a : Fin n}
    (fan : OP2807.Bridge.Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (ha : 4 ≤ A.card) (hi : i ∈ (A ∪ P)ᶜ) (first : SyncFan.First S A P i a)
    (two : ∀ j ∈ (A ∪ P)ᶜ, ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P, [p,q,r].Nodup ∧
      SyncFan.Full S A P j p ∧ SyncFan.Full S A P j q) :
    (∃ r ∈ P, ∀ j ∈ (A ∪ P)ᶜ, SyncFan.Hit S A P j r {a}) ∧
    (∀ j ∈ (A ∪ P)ᶜ, ∀ t ∈ P, ∀ c, SyncFan.Hit S A P j t {c} → c = a) ∧
    ∀ e ∈ A, a ≠ e →
      (SplitSharp.thin S A P).card ≤ (SplitAccount.kept S A P {a,e}).card := by
  obtain ⟨⟨r,hr,common⟩,unique⟩ := SplitFixed.spread fan ok ha hi first two
  exact ⟨⟨r,hr,common⟩,unique,SplitFixed.retained fan ok first.1 hr common unique⟩
