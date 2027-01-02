import AFTD.Prelude
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSharpFanUpperBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFanProjectionInequality
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFanProjectionCredit
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFanCreditEquality
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFanMarkerPropagation
import AFTD.Kb.Tcs.TwoWeaklyCompatibleProjectedFanMarkers
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTriangleLoss
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTwoBlockUpperBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFanMarkerSynchronization
import AFTD.Kb.Tcs.SplitSidesProjectionLossAndSquares
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible

/-!
# two_weakly_compatible_retained_pair_fan_upper_bound

Topic: combinatorics   Node: 003b48b77572

Provenance: original. Related work: OP-3554, the two-point projection technique in IN-3552 and the fan method of AFTD OP-2807. Experiments 101286, 101321 and 101363 motivated the equality argument. See arXiv:2612.01710 section 2 and Appendix A for the forbidden configuration and projection.

For every natural number n ≥ 8, let S be a family of subsets of Fin n, and A and P subsets of Fin n. Fix any subset K of Fin n and label i in Fin n. Assume SplitAccount.Data S A P K, which bundles the fan condition, 2-weak compatibility of S, m ≥ 4, k ≥ 3, K ⊆ A and |K| = 2. The fan condition OP2807.Bridge.Fan S A P says that P consists of three tags, is disjoint from A, and A with each individual tag added is represented. A set V is represented, written OP2807.Bridge.Side S V, if V or its complement belongs to S. Write X for the complement of A ∪ P, and m and k for the sizes of A and X. Assume every V of size at most two is represented. Assume 0 belongs to no element V of S. Assume SplitTwoBlock.Smaller n, meaning every 2-weakly compatible family omitting 0 on s labels, 8 ≤ s < n, has size at most (3s²−11s+16)/2. Assume i belongs to X and satisfies SplitSharp.Sharp S A P i. In the condition SplitSharp.Sharp S A P i, delete all labels of X except i from represented sides. A set B inside A is active at t if B with just tag t added occurs both with and without i after deletion. The same singleton is active at every tag, two different tags each have active sets of every size from 1 through m, and any tag with activity between sizes 2 and m−1 inclusive is one of those two. Use SplitSharp.thin S A P for the represented sides with at least three points on either shore, at most one tag, and either at most one point of A or all of A and a tag. Finally assume the cardinality of SplitSharp.thin S A P is at most the cardinality of SplitAccount.kept S A P K. The latter is the set of distinct traces of the thin sides after deleting A outside K and keeping only traces with at least three points on either shore in this restriction. Then the cardinality of S is at most (3n²−11n+16)/2.
-/

set_option maxHeartbeats 2400000
namespace SplitFixed
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture SplitAccount SplitFixed
variable {n : ℕ} {S : Finset (Finset (Fin n))} {i j p q r a b c d e t : Fin n}
  {A P K D U V W B C X : Finset (Fin n)}

structure Peak (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) (K : Finset (Fin n)) : Prop where
  fan : Fan S A P
  ok : split_sides_two_weakly_compatible S
  ha : 4 ≤ A.card
  hk : 3 ≤ (A ∪ P)ᶜ.card
  per : ∀ V : Finset (Fin n), V.card ≤ 2 → Side S V
  ih : Smaller n
  ka : K ⊆ A
  sz : K.card = 2
  kept_all : (thin S A P).card ≤ (kept S A P K).card
  core : (proj (thick S A P) (A ∪ P)ᶜ).card + 3 ≤ A.card^2
  large : n^2+7 < (rows S P).card+6*n

def Both (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) (i : Fin n) :=
  ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P, [p,q,r].Nodup ∧ SyncFan.Full S A P i p ∧ SyncFan.Full S A P i q

end SplitFixed
namespace SplitFixed
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture SplitAccount SplitFixed
variable {n : ℕ} {S T : Finset (Finset (Fin n))} {i j p q r a b c d e t x y : Fin n}
  {A P K D U V W B C X : Finset (Fin n)}

lemma Peak.dims (h : Peak S A P K) : A.card + (A ∪ P)ᶜ.card + 3 = n := by
  have m := card_compl_add_card (A ∪ P)
  rw [card_union_of_disjoint h.fan.2.1,h.fan.1,Fintype.card_fin] at m
  omega

lemma Peak.data (h : Peak S A P K) : Data S A P K := ⟨h.fan,h.ok,h.ha,h.hk,h.ka,h.sz⟩

lemma Peak.equation (h : Peak S A P K) :
    A.card^2 + 2*(A ∪ P)ᶜ.card*(A.card-2) +
    (A ∪ P)ᶜ.card^2 + 4*(A ∪ P)ᶜ.card + 6*n = n^2 + 9 := by
  obtain ⟨a,eq⟩ := Nat.exists_eq_add_of_le h.ha
  simp only [← h.dims]
  rw [eq,show 4+a-2 = 2+a by omega]
  ring

lemma Peak.profile (h : Peak S A P K) (hi : i ∈ (A ∪ P)ᶜ) :
    Profile S A P K i := by
  have f := h.data
  apply two_weakly_compatible_fan_credit_equality f hi h.per
  have t := h.kept_all
  have u := h.core
  have z := h.large
  have m := h.equation
  have b := f.compare h.ih
  have le (j) (hj : j ∈ (A ∪ P)ᶜ) := two_weakly_compatible_fan_projection_credit f hj h.per
  by_contra bad
  have lt := Finset.sum_lt_sum le ⟨i,hi,lt_of_le_of_ne (le i hi) bad⟩
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_assoc,mul_comm (A ∪ P)ᶜ.card 2] at lt
  omega

end SplitFixed
namespace SplitFixed
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture SplitAccount SplitFixed
variable {n : ℕ} {S : Finset (Finset (Fin n))} {i j p q r a b c d e t : Fin n}
  {A P K D U V W B C X : Finset (Fin n)}

lemma Peak.compare (f : Peak S A P K) (hi : i ∈ (A ∪ P)ᶜ) (id' : i ∉ D)
    (sub : D ⊆ (A ∪ P)ᶜ) (hb : B ∈ face (proj (thick S A P) D) i)
    (hc : C ∈ face (proj (thick S A P) D) i)
    (et : B ∩ P = C ∩ P) (ez : (B ∩ A).card = (C ∩ A).card) : C ⊆ B := by
  have dat := f.data
  obtain ⟨p,hp,b,lb,lo,_⟩ := SplitCredit.lifts dat hi id' sub hb
  obtain ⟨q,_,c,lc,_⟩ := SplitCredit.lifts dat hi id' sub hc
  have pe : p = q := singleton_inj.mp (b.symm.trans (et.trans c))
  subst q
  have same := hit_unique f.fan f.ok (Subset.refl A) hi lb.1 lc.1 ez
  obtain ⟨_,_,u⟩ := mem_face.mp hb
  obtain ⟨v,ic,_⟩ := mem_face.mp hc
  obtain ⟨U,hu,eu⟩ := mem_image.mp u
  obtain ⟨V,hv,ev⟩ := mem_image.mp v
  change U \ D = insert i B at eu
  change V \ D = C at ev
  have fu : Fib S A P p (B ∩ A) U :=
    ⟨(mem_thick.mp hu).1.1,(trace sub eu).2.trans ((ins hi B).2.trans b),
      (trace sub eu).1.trans (ins hi B).1⟩
  have fv : Fib S A P p (B ∩ A) V :=
    ⟨(mem_thick.mp hv).1.1,(trace sub ev).2.trans c,(trace sub ev).1.trans same.symm⟩
  have big : 2 ≤ (B ∩ A ∩ (B ∩ A)).card := by rw [inter_self]; exact lo
  have iu := (Spread.lift_mem eu id').mpr (mem_insert_self i B)
  have iv := mt (Spread.lift_mem ev id').mp ic
  have ia : i ∈ Aᶜ := mem_compl.mpr fun m => mem_compl.mp hi (mem_union_left _ m)
  rcases fu.nestR fv f.fan f.ok big with s|s
  · exact (iv (mem_inter.mp (s (mem_inter.mpr ⟨iu,ia⟩))).1).elim
  intro j jc
  by_cases ja : j ∈ A
  · exact (mem_inter.mp (show j ∈ B ∩ A by rw [same]; exact mem_inter.mpr ⟨jc,ja⟩)).1
  have jd : j ∉ D := (mem_sdiff.mp (show j ∈ V \ D by rwa [ev])).2
  have jv := (Spread.lift_mem ev jd).mpr jc
  have ju := (mem_inter.mp (s (mem_inter.mpr ⟨jv,mem_compl.mpr ja⟩))).1
  exact (mem_insert.mp ((Spread.lift_mem eu jd).mp ju)).resolve_left (ne_of_mem_of_not_mem jc ic)

lemma Peak.cost (f : Peak S A P K) (hi : i ∈ (A ∪ P)ᶜ) (id' : i ∉ D)
    (sub : D ⊆ (A ∪ P)ᶜ) :
    (face (proj (thick S A P) D) i).card ≤ 2*(A.card-2) ∧
    ((face (proj (thick S A P) D) i).card = 2*(A.card-2) → D = ∅ → Both S A P i) := by
  classical
  have dat := f.data
  obtain ⟨p,hp,q,hq,r,hr,nd,_,_,tiny⟩ := f.profile hi
  have pq : p ≠ q := by simp at nd; tauto
  have listed : P = {p,q,r} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hp,insert_subset_iff.mpr
      ⟨hq,singleton_subset_iff.mpr hr⟩⟩) ?_
    rw [f.fan.1]
    simp at nd
    simp [nd]
  have only (t) (ht : t ∈ P) (B : Finset (Fin n)) (l : Lift S A P i t B)
      (lo : 2 ≤ B.card) (up : B.card < A.card) : t = p ∨ t = q := by
    rw [listed] at ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with e|e|e
    · exact .inl e
    · exact .inr e
    subst t
    rcases tiny B (mem_allSteps.mpr ⟨card_pos.mp (by omega),l⟩) with e|⟨e,_⟩
    · rw [e] at up; omega
    omega
  let F := face (proj (thick S A P) D) i
  let J := ({({p} : Finset (Fin n)),{q}} : Finset (Finset (Fin n))) ×ˢ Ico 2 A.card
  have inj : (F.image (code A P)).card = F.card := by
    apply card_image_of_injOn
    intro B hb C hc e
    obtain ⟨t,z⟩ := Prod.mk.inj e
    exact Subset.antisymm (f.compare hi id' sub hc hb t.symm z.symm)
      (f.compare hi id' sub hb hc t z)
  have size : J.card = 2*(A.card-2) := by simp [J,pq]
  have inc : F.image (code A P) ⊆ J := by
    intro b h
    obtain ⟨B,hB,rfl⟩ := mem_image.mp h
    obtain ⟨t,ht,e,l,lo,up⟩ := SplitCredit.lifts dat hi id' sub hB
    refine mem_product.mpr ⟨?_,mem_Ico.mpr ⟨lo,up⟩⟩
    change B ∩ P ∈ ({({p} : Finset (Fin n)),{q}} : Finset (Finset (Fin n)))
    rcases only t ht _ l lo up with rfl|rfl <;> simp [e]
  refine ⟨inj ▸ size ▸ (card_le_card inc),?_⟩
  intro e zero
  have eq : F.image (code A P) = J := eq_of_subset_of_card_le inc
    (by rw [inj,size]; exact e.ge)
  have full (t) (ht : t = p ∨ t = q) : SyncFan.Full S A P i t := by
    intro k hk
    have ha := f.ha
    simp only [mem_insert,mem_singleton] at hk
    have mem : (({t} : Finset (Fin n)),k) ∈ F.image (code A P) := by
      rw [eq]
      exact mem_product.mpr ⟨by rcases ht with rfl|rfl <;> simp,mem_Ico.mpr ⟨by omega,by omega⟩⟩
    obtain ⟨B,hB,ec⟩ := mem_image.mp mem
    obtain ⟨bt,bk⟩ := Prod.mk.inj ec
    have h : B ∈ face (thick S A P) i := by simpa [F,zero,proj] using hB
    obtain ⟨b,ib,u⟩ := mem_face.mp h
    exact ⟨_,bk,B,⟨(mem_thick.mp b).1.1,bt,rfl⟩,ib,(mem_thick.mp u).1.1⟩
  exact ⟨p,hp,q,hq,r,hr,nd,full p (.inl rfl),full q (.inr rfl)⟩
end SplitFixed
namespace SplitFixed
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture SplitAccount SplitFixed
variable {n : ℕ} {S T : Finset (Finset (Fin n))} {i j p q r a b c d e t x y : Fin n}
  {A P K D U V W B C X : Finset (Fin n)}

lemma Peak.thin_bound (h : Peak S A P K) :
    (thin S A P).card ≤ (A ∪ P)ᶜ.card^2 + 4*(A ∪ P)ᶜ.card + 2 := by
  have b := h.data.bound h.ih
  have v := card_le_card (show base S A P K ⊆ wide S A P K from subset_union_left)
  have le := h.kept_all
  omega

lemma Peak.spend (f : Peak S A P K) (hi : i ∈ (A ∪ P)ᶜ) (poor : ¬ Both S A P i)
    (sub : D ⊆ (A ∪ P)ᶜ) (id' : i ∉ D) :
    (thick S A P).card < (proj (thick S A P) (insert i D)).card +
      (D.card+1)*(2*(A.card-2)) := by
  induction D using Finset.induction_on with
  | empty =>
    have c := f.cost hi id' sub
    have h := lt_of_le_of_ne c.1 (fun e => poor (c.2 e rfl))
    have t := SplitPuncture.partition (proj (thick S A P) ∅) i
    rw [Spread.step] at t
    simp only [proj,sdiff_empty,image_id',card_empty,zero_add,one_mul] at t h ⊢
    omega
  | @insert j D jd ih =>
    have jx := sub (mem_insert_self j D)
    have le : D ⊆ (A ∪ P)ᶜ := fun _ h => sub (mem_insert_of_mem h)
    have lt := ih le (fun h => id' (mem_insert_of_mem h))
    have ji : j ≠ i := fun e => id' (mem_insert.mpr (.inl e.symm))
    have h := (f.cost jx (show j ∉ insert i D by simp [ji,jd]) (insert_subset_iff.mpr ⟨hi,le⟩)).1
    have t := SplitPuncture.partition (proj (thick S A P) (insert i D)) j
    rw [Spread.step,insert_comm j i] at t
    rw [card_insert_of_notMem jd,Nat.add_mul (D.card+1),one_mul]
    omega


lemma Peak.both (h : Peak S A P K) (hi : i ∈ (A ∪ P)ᶜ) : Both S A P i := by
  classical
  by_contra poor
  have s := h.spend hi poor (erase_subset i _) (notMem_erase _ _)
  rw [insert_erase hi,card_erase_of_mem hi,Nat.sub_add_cancel
    (show 1 ≤ (A ∪ P)ᶜ.card from le_trans (by decide) h.hk),
    ← mul_assoc,mul_comm (A ∪ P)ᶜ.card 2] at s
  have z : (thick S A P).card + (thin S A P).card = (rows S P).card :=
    card_filter_add_card_filter_not (s := rows S P) (Heavy A P)
  have e := h.equation
  have c := h.core
  have m := h.large
  have u := h.thin_bound
  omega
end SplitFixed
namespace SplitFixed
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture SplitAccount SplitFixed
variable {n : ℕ} {S : Finset (Finset (Fin n))} {i j p q r a b c d e t : Fin n}
  {A P K D U V W B C X : Finset (Fin n)}

private lemma core_trace {x : Fin n} (fan : Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (hw : W ∈ proj (thick S A P) ((A ∪ P)ᶜ.erase x)) :
    Heavy A P W ∧ (W ∩ P).card ≤ 1 ∧ 3 ≤ W.card ∧ W.card + 3 ≤ A.card + 4 ∧
      ∃ V, Side S V ∧ V ∩ insert x (A ∪ P) = W := by
  obtain ⟨V,hv,rfl⟩ := mem_image.mp hw
  obtain ⟨⟨s,tag,low,_⟩,lo,up⟩ := mem_thick.mp hv
  have eq : V \ (A ∪ P)ᶜ.erase x = V ∩ insert x (A ∪ P) := by
    ext z
    simp only [mem_sdiff,mem_erase,mem_compl,mem_inter,mem_insert]
    tauto
  have ta := SplitSharp.trace (erase_subset x (A ∪ P)ᶜ) (V := V) rfl
  refine ⟨by rw [Heavy,← ta.1,← ta.2]; exact ⟨lo,up⟩,by rwa [← ta.2],?_,?_,V,s,eq.symm⟩
  · rw [eq,inter_comm]
    by_cases e : (V ∩ P).Nonempty
    · have dis : Disjoint (V ∩ A) (V ∩ P) := fan.2.1.mono inter_subset_right inter_subset_right
      have m : (V ∩ A) ∪ (V ∩ P) ⊆ insert x (A ∪ P) ∩ V := by
        intro z hz
        simp only [mem_inter,mem_union,mem_insert] at hz ⊢
        tauto
      have h := card_le_card m
      rw [card_union_of_disjoint dis] at h
      have := card_pos.mpr e
      omega
    have va : V ⊆ A ∪ P := by
      intro z hz
      by_contra l
      apply e
      exact fan.blocks ok s ⟨z,hz,fun h => l (mem_union_left _ h),
        fun h => l (mem_union_right _ h)⟩ lo
    rwa [inter_eq_right.mpr (va.trans (subset_insert _ _))]
  rw [eq]
  have le : (V ∩ insert x (A ∪ P)).card ≤ (V ∩ (A ∪ P)).card + 1 := by
    refine (card_le_card (show V ∩ insert x (A ∪ P) ⊆ insert x (V ∩ (A ∪ P)) from ?_)).trans
      (card_insert_le _ _)
    intro z hz
    simp only [mem_inter,mem_insert] at hz ⊢
    tauto
  rw [inter_union_distrib_left] at le
  have z := card_union_le (V ∩ A) (V ∩ P)
  have b := card_le_card (inter_subset_right (s₁ := V) (s₂ := A))
  by_cases h : (V ∩ P).Nonempty
  · have := up h; omega
  have := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
  omega

private lemma core_top {x : Fin n} (fan : Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (ha' : 4 ≤ A.card) (hk : 3 ≤ (A ∪ P)ᶜ.card) (ih : Smaller n)
    (hx : x ∈ (A ∪ P)ᶜ) (s : Sharp S A P x) :
    (proj (thick S A P) ((A ∪ P)ᶜ.erase x)).card + 7 ≤ A.card^2 + 2*A.card := by
  let L := insert x (A ∪ P)
  let T := proj (thick S A P) ((A ∪ P)ᶜ.erase x)
  have size : L.card = A.card+4 := by
    unfold L
    rw [card_insert_of_notMem (mem_compl.mp hx),card_union_of_disjoint fan.2.1,fan.1]
  obtain ⟨a,ha,hits⟩ := s.1
  have xp : x ∉ P := fun h => mem_compl.mp hx (mem_union_right _ h)
  have xa : x ∉ A := fun h => mem_compl.mp hx (mem_union_left _ h)
  have ap := disjoint_left.mp fan.2.1 ha
  have ax := ne_of_mem_of_not_mem ha xa
  let high (p : Fin n) := insert p A
  let low (p : Fin n) := insert p ({x,a} : Finset (Fin n))
  have top (p) (hp : p ∈ P) : high p ∩ P = {p} := by
    ext z
    have op : z ∈ A → z ∉ P := fun h => disjoint_left.mp fan.2.1 h
    simp only [high,mem_inter,mem_insert,mem_singleton]
    grind
  have bot (p) (hp : p ∈ P) : low p ∩ P = {p} := by
    ext z
    simp only [low,mem_inter,mem_insert,mem_singleton]
    grind
  have count (g : Fin n → Finset (Fin n)) (gg : ∀ p ∈ P, g p ∩ P = {p}) :
      (P.image g).card = 3 := by
    rw [card_image_of_injOn, fan.1]
    intro p hp q hq e
    apply singleton_inj.mp
    rw [← gg p hp,← gg q hq,e]
  have ta (p) (hp : p ∈ P) : high p ∩ A = A :=
    inter_eq_right.mpr (subset_insert _ _)
  have ba (p) (hp : p ∈ P) : low p ∩ A = {a} := by
    ext z
    have pa := disjoint_left.mp fan.2.1.symm hp
    simp only [low,mem_inter,mem_insert,mem_singleton]
    grind
  have dis : Disjoint (P.image high) (P.image low) := by
    refine disjoint_left.mpr ?_
    intro W h g
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨q,hq,e⟩ := mem_image.mp g
    have eq := ba q hq
    rw [e,ta p hp] at eq
    rw [eq,card_singleton] at ha'
    omega
  have all : Disjoint T (P.image high ∪ P.image low) := by
    refine disjoint_left.mpr ?_
    intro W h g
    have u := (core_trace (x := x) fan ok h).1
    rcases mem_union.mp g with t|t
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp t
      have z := u.2 (by rw [top p hp]; exact singleton_nonempty _)
      rw [ta p hp] at z
      omega
    obtain ⟨p,hp,rfl⟩ := mem_image.mp t
    have z := u.1
    rw [ba p hp,card_singleton] at z
    omega
  have m := card_compl_add_card (A ∪ P)
  rw [card_union_of_disjoint fan.2.1,fan.1,Fintype.card_fin] at m
  have le : (T ∪ (P.image high ∪ P.image low)).card + 6*L.card ≤ L.card^2 + 7 := by
    apply SplitSharp.bound (L := L) ok ih fan.1 (fun _ h => mem_insert_of_mem (mem_union_right _ h))
      (by omega) (by omega)
    rw [size]
    intro W hw
    rcases mem_union.mp hw with u|u
    · exact (core_trace (x := x) fan ok u).2
    rcases mem_union.mp u with v|v
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp v
      have pa := disjoint_left.mp fan.2.1.symm hp
      have card : (high p).card = A.card + 1 := card_insert_of_notMem pa
      have sub : high p ⊆ L := insert_subset_iff.mpr
        ⟨mem_insert_of_mem (mem_union_right _ hp),fun _ h => mem_insert_of_mem (mem_union_left _ h)⟩
      rw [top p hp,card_singleton,card]
      exact ⟨le_rfl,by omega,le_rfl,high p,fan.2.2 p hp,inter_eq_left.mpr sub⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp v
    obtain ⟨V,g,vx⟩ := hits p hp
    have card : (low p).card = 3 := by
      simp [low,ne_of_mem_of_not_mem hp xp,ne_of_mem_of_not_mem hp ap,ax.symm]
    rw [bot p hp,card_singleton,card]
    refine ⟨le_rfl,le_rfl,by omega,V,g.1,?_⟩
    have h : V ∩ (A ∪ P) = {a} ∪ ({p} : Finset (Fin n)) := by
      rw [inter_union_distrib_left,g.2.2,g.2.1]
    ext z
    have r := Finset.ext_iff.mp h z
    simp only [L,low,mem_inter,mem_union,mem_insert,mem_singleton] at r ⊢
    grind
  rw [card_union_of_disjoint all,card_union_of_disjoint dis,count high top,count low bot,size] at le
  change T.card + 7 ≤ _
  nlinarith only [le]

/-- Any side realizing a tagged interior rank is nonperipheral before
the residual labels are deleted. -/
private lemma core_member (fan : Fan S A P) (f : Fib S A P p B U)
    (lo : 2 ≤ B.card) (up : B.card < A.card) : U ∈ thick S A P := by
  have dis : Disjoint B ({p} : Finset (Fin n)) :=
    fan.2.1.mono f.sub (singleton_subset_iff.mpr (mem_inter.mp f.label).2)
  have size : (U ∩ (A ∪ P)).card = B.card + 1 := by
    rw [inter_union_distrib_left,f.2.2,f.2.1,card_union_of_disjoint dis,card_singleton]
  have left : (U ∩ (A ∪ P)).card ≤ U.card := card_le_card inter_subset_left
  have cover : U ⊆ (U ∩ (A ∪ P)) ∪ (A ∪ P)ᶜ := by
    intro z hz
    by_cases h : z ∈ A ∪ P
    · exact mem_union_left _ (mem_inter.mpr ⟨hz,h⟩)
    exact mem_union_right _ (mem_compl.mpr h)
  have right := (card_le_card cover).trans (card_union_le _ _)
  have dims := card_compl_add_card (A ∪ P)
  rw [card_union_of_disjoint fan.2.1,fan.1,Fintype.card_fin] at dims
  refine mem_thick.mpr ⟨⟨f.1,?_,by omega,by omega⟩,?_,?_⟩
  · simp [f.2.1]
  · rwa [f.2.2]
  intro _
  rwa [f.2.2]

/-- Separate witnesses for the two values of i form a face after
erasing all other residual coordinates. -/
private lemma core_code (fan : Fan S A P) (h : Lift S A P i p B)
    (lo : 2 ≤ B.card) (up : B.card < A.card) :
    (({p} : Finset (Fin n)),B.card) ∈ (lastFace S A P i).image (SplitSharp.code A P) := by
  obtain ⟨⟨U,u,iu⟩,V,v,iv⟩ := h
  let D := (A ∪ P)ᶜ.erase i
  have same : U ∩ (A ∪ P) = V ∩ (A ∪ P) := by
    rw [inter_union_distrib_left,inter_union_distrib_left,u.2.2,v.2.2,u.2.1,v.2.1]
  have eq : U \ D = insert i (V \ D) := by
    ext z
    by_cases zi : z = i
    · subst z
      simp [D,iu]
    have hz := Finset.ext_iff.mp same z
    simp only [D,mem_sdiff,mem_erase,mem_compl,mem_inter,mem_insert] at hz ⊢
    tauto
  have w : V \ D ∈ lastFace S A P i := by
    refine mem_face.mpr ⟨mem_image.mpr ⟨V,core_member fan v lo up,rfl⟩,
      fun z => iv (mem_sdiff.mp z).1,mem_image.mpr ⟨U,core_member fan u lo up,eq⟩⟩
  have ta := SplitSharp.trace (V := V) (show D ⊆ (A ∪ P)ᶜ from erase_subset _ _) rfl
  exact mem_image.mpr ⟨V \ D,w,by rw [SplitSharp.code,← ta.2,← ta.1,v.2.1,v.2.2]⟩

private lemma core_faces (fan : Fan S A P) (s : Sharp S A P i) :
    2*(A.card-2) ≤ (lastFace S A P i).card := by
  obtain ⟨_,p,_,q,_,pq,u,v,_⟩ := s
  let J := ({({p} : Finset (Fin n)),{q}} : Finset (Finset (Fin n))) ×ˢ Ico 2 A.card
  have size : J.card = 2*(A.card-2) := by simp [J,pq]
  have inc : J ⊆ (lastFace S A P i).image (SplitSharp.code A P) := by
    rintro ⟨Z,k⟩ h
    obtain ⟨hz,hk⟩ := mem_product.mp h
    change k ∈ Ico 2 A.card at hk
    obtain ⟨lo,up⟩ := mem_Ico.mp hk
    have get (t : Fin n) (c : Complete S A P i t) :
        (({t} : Finset (Fin n)),k) ∈ (lastFace S A P i).image (SplitSharp.code A P) := by
      obtain ⟨B,hb,l⟩ := c k (mem_Icc.mpr ⟨by omega,by omega⟩)
      rw [← hb]
      exact core_code fan l (by omega) (by omega)
    change Z ∈ ({({p} : Finset (Fin n)),{q}} : Finset (Finset (Fin n))) at hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact get p u
    exact get q v
  rw [← size]
  exact (card_le_card inc).trans card_image_le

lemma core_bound (fan : Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (ha : 4 ≤ A.card) (hk : 3 ≤ (A ∪ P)ᶜ.card) (ih : Smaller n)
    (hi : i ∈ (A ∪ P)ᶜ) (s : Sharp S A P i) :
    (proj (thick S A P) (A ∪ P)ᶜ).card + 3 ≤ A.card^2 := by
  have top := core_top fan ok ha hk ih hi s
  have low := core_faces fan s
  unfold lastFace at low
  have eq := SplitPuncture.partition (proj (thick S A P) ((A ∪ P)ᶜ.erase i)) i
  rw [Spread.step,insert_erase hi] at eq
  omega

end SplitFixed
namespace SplitFixed
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture SplitAccount
variable {n : ℕ} {S T : Finset (Finset (Fin n))} {i j p q r a b c d x y : Fin n}
  {A P K D U V W B C X : Finset (Fin n)}

lemma Peak.start (h : Peak S A P K) (ha : a ∈ A)
    (retain : ∀ e ∈ A, a ≠ e → (thin S A P).card ≤ (kept S A P {a,e}).card)
    (hj : j ∈ (A ∪ P)ᶜ) (hp : p ∈ P) (full : SyncFan.Full S A P j p) :
    Hit S A P j p {a} := by
  obtain ⟨B,bs,step⟩ := full 2 (by simp)
  have big := h.ha
  obtain ⟨e,he,miss⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert a B).card < A.card by have := card_insert_le a B; omega)
  have ae : a ≠ e := ne_of_mem_of_not_mem (mem_insert_self a B) miss
  have k : Peak S A P {a,e} :=
    ⟨h.fan,h.ok,h.ha,h.hk,h.per,h.ih,insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr he⟩,
      by simp [ae],retain e he ae,h.core,h.large⟩
  let F := allSteps S A P j p
  have ch := all_chain k.data hj p
  have bb : B ∈ F := by
    have hit := step.hit hj
    obtain ⟨U,g,ju,_⟩ := step
    exact mem_allSteps.mpr ⟨card_pos.mp (by omega),hit,U,g,ju⟩
  obtain ⟨s,hs,t,ht,u,hu,nd,x,y,z⟩ := k.profile hj
  obtain ⟨st,su,tu⟩ : s ≠ t ∧ s ≠ u ∧ t ≠ u := by simpa [ne_eq,and_assoc] using nd
  have listed : P = {s,t,u} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hs,insert_subset_iff.mpr
      ⟨ht,singleton_subset_iff.mpr hu⟩⟩) (by simp [h.fan.1,st,su,tu])
  have f : Separates A {a,e} F := by
    rw [listed] at hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with l|l|l
    · subst s; exact x
    · subst t; exact y
    subst u
    rcases z B bb with v|⟨v,_⟩
    · rw [v] at bs; omega
    omega
  obtain ⟨L,l,low⟩ := exists_min_image F Finset.card ⟨B,bb⟩
  have least (Y) (m : Y ∈ F) : L ⊆ Y := by
    rcases ch.2 _ l _ m with u|u
    · exact u
    exact (eq_of_subset_of_card_le u (low Y m)).symm.subset
  have sub : L ⊆ {a} := by
    intro v vl
    by_contra bad
    have ve := ne_of_mem_of_not_mem (show v ∈ insert a B from mem_insert_of_mem (least B bb vl)) miss
    have vA := ch.1 _ l vl
    have off : v ∈ A \ ({a,e} : Finset (Fin n)) :=
      mem_sdiff.mpr ⟨vA,by simpa [ve] using bad⟩
    obtain ⟨Y,m,_,no⟩ := (f v off).2
    exact no (least Y m vl)
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_singleton]
    exact card_pos.mpr (mem_allSteps.mp l).1)
  exact eq ▸ (mem_allSteps.mp l).2.1

lemma Peak.all_rich (h : Peak S A P K) (hi : i ∈ (A ∪ P)ᶜ)
    (first : First S A P i a) : ∀ j ∈ (A ∪ P)ᶜ, Rich S A P j := by
  classical
  have ret := (two_weakly_compatible_fan_marker_propagation h.fan h.ok h.ha hi first
    (fun _ hj => h.both hj)).2.2
  intro j hj
  obtain ⟨p,hp,q,hq,w,hw,nd,jp,jq⟩ := h.both hj
  obtain ⟨pq,pw,qw⟩ : p ≠ q ∧ p ≠ w ∧ q ≠ w := by simpa [ne_eq,and_assoc] using nd
  have mp := h.start first.1 ret hj hp jp
  have mq := h.start first.1 ret hj hq jq
  have mw : Hit S A P j w {a} := by
    by_cases ij : i = j
    · exact ij ▸ first.2 w hw
    obtain ⟨U,f,iu⟩ := first.2 w hw
    have joint {t u : Fin n} (ht : t ∈ P) (hu : u ∈ P) (tu : t ≠ u) (tw : t ≠ w)
        (uw : u ≠ w) (jt : SyncFan.Full S A P j t) (mt : Hit S A P j t {a})
        (iu' : SyncFan.Full S A P i u) : Hit S A P j w {a} := by
      refine ⟨U,f,reach h.fan h.ok h.ha hi hj ij ht hu hw tu tw uw first jt iu' ?_ f iu⟩
      intro B b s
      exact hit_mono h.fan h.ok (Subset.refl A) hj mt (s.hit hj)
        (by simp [b]) (mem_singleton_self _)
    by_cases iq : SyncFan.Full S A P i q
    · exact joint hp hq pq pw qw jp mp iq
    refine joint hq hp pq.symm qw pw jq mq ?_
    obtain ⟨x,hx,y,hy,z,hz,n,ix,iy⟩ := h.both hi
    obtain ⟨xy,xz,yz⟩ : x ≠ y ∧ x ≠ z ∧ y ≠ z := by simpa [ne_eq,and_assoc] using n
    have tags : P = {x,y,z} := by
      symm
      exact eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hx,insert_subset_iff.mpr
        ⟨hy,singleton_subset_iff.mpr hz⟩⟩) (by simp [h.fan.1,xy,xz,yz])
    rw [tags] at hp hq
    simp only [mem_insert,mem_singleton] at hp hq
    rcases hp with l|l|l
    · rwa [l]
    · rwa [l]
    rcases hq with u|u|u
    · exact (iq (u.symm ▸ ix)).elim
    · exact (iq (u.symm ▸ iy)).elim
    exact (pq (l.trans u.symm)).elim
  refine ⟨⟨a,first.1,?_⟩,one_lt_card.mpr
    ⟨p,mem_filter.mpr ⟨hp,jp⟩,q,mem_filter.mpr ⟨hq,jq⟩,pq⟩⟩
  intro t ht
  have tags : P = {p,q,w} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hp,insert_subset_iff.mpr
      ⟨hq,singleton_subset_iff.mpr hw⟩⟩) (by simp [h.fan.1,pq,pw,qw])
  rw [tags] at ht
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with eq|eq|eq
  · rwa [eq]
  · rwa [eq]
  rwa [eq]

lemma Peak.upper (h : Peak S A P K) (hn : 8 ≤ n)
    (root : ∀ V ∈ S, (⟨0, by omega⟩ : Fin n) ∉ V)
    (hi : i ∈ (A ∪ P)ᶜ) (first : First S A P i a) :
    S.card ≤ (3*n^2-11*n+16)/2 :=
  SplitSharp.block h.fan h.ok h.ha h.hk h.per root (h.all_rich hi first) h.ih

end SplitFixed

theorem two_weakly_compatible_retained_pair_fan_upper_bound {n : ℕ} (hn : 8 ≤ n)
    {S : Finset (Finset (Fin n))} {A P K : Finset (Fin n)} {i : Fin n}
    (f : SplitAccount.Data S A P K)
    (per : ∀ V : Finset (Fin n), V.card ≤ 2 → OP2807.Bridge.Side S V)
    (root : ∀ V ∈ S, (⟨0, by omega⟩ : Fin n) ∉ V)
    (ih : SplitTwoBlock.Smaller n)
    (hi : i ∈ (A ∪ P)ᶜ) (s : SplitSharp.Sharp S A P i)
    (keep : (SplitSharp.thin S A P).card ≤ (SplitAccount.kept S A P K).card) :
    S.card ≤ (3*n^2-11*n+16)/2 := by
  by_cases m : (SplitSharp.rows S P).card + 6*n ≤ n^2 + 7
  · exact SplitSharp.rooted hn root f.fan.1 m
  have h : SplitFixed.Peak S A P K :=
    ⟨f.fan,f.ok,f.ha,f.hk,per,ih,f.ka,f.sz,keep,
      SplitFixed.core_bound f.fan f.ok f.ha f.hk ih hi s,lt_of_not_ge m⟩
  obtain ⟨a,first⟩ := s.1
  exact h.upper hn root hi first
