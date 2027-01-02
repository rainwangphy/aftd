import AFTD.Prelude
import AFTD.Kb.Tcs.TwoWeaklyCompatibleRetainedPairFanUpperBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleProperFanBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFourOutsideFanObstruction
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFanMarkerPropagation
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSharpFanUpperBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFanProjectionInequality
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFanProjectionCredit
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.Tcs.SplitSidesProjectionLossAndSquares
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTwoBlockUpperBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleProjectedFanMarkers
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFanMarkerSynchronization
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# two_weakly_compatible_thin_fan_upper_bound

Topic: combinatorics   Node: 5ffb3f490886

Provenance: original. Related work: OP-3554. Projection and triangle arguments in AFTD OP-2807, with the obstruction from arXiv:2612.01710, section 2. The three-chain bound, experiments 101321 and 101363 and the two-point projection from IN-3552 lead to the thin count.

For every natural number n ≥ 8, let S be a family of subsets of Fin n, and A and P subsets of Fin n. Assume OP2807.Bridge.Fan S A P, 2-weak compatibility of S, m ≥ 4 and k ≥ 3. The fan condition OP2807.Bridge.Fan S A P says that P consists of three tags, is disjoint from A, and A with each individual tag added is represented. A set V is represented, written OP2807.Bridge.Side S V, if V or its complement belongs to S. Write X for the complement of A ∪ P, and m and k for the sizes of A and X. Assume every V of size at most two is represented. Assume 0 belongs to no element V of S. Assume SplitTwoBlock.Smaller n, meaning every 2-weakly compatible family omitting 0 on s labels, 8 ≤ s < n, has size at most (3s²−11s+16)/2. Use SplitSharp.thin S A P for the represented sides with at least three points on either shore, at most one tag, and either at most one point of A or all of A and a tag. Let T be its cardinality. The other represented sides with at least three points on either shore and at most one tag form SplitSharp.thick S A P. Let u be the cardinality of SplitTwoBlock.proj (SplitSharp.thick S A P) X, the set of distinct traces obtained by deleting X from these thick sides. Assume at least one of the following three alternatives holds. First, m ≥ 5 and T ≤ k²+4k. Second, T ≤ k²+4k+2 and there exists i in X satisfying SplitSharp.Sharp S A P i. Third, u+T+2 ≤ m²+k²+4k. In the condition SplitSharp.Sharp S A P i, delete all labels of X except i from represented sides. A set B inside A is active at t if B with just tag t added occurs both with and without i after deletion. The same singleton is active at every tag, two different tags each have active sets of every size from 1 through m, and any tag with activity between sizes 2 and m−1 inclusive is one of those two. Then the cardinality of S is at most (3n²−11n+16)/2.
-/

set_option maxHeartbeats 2400000
namespace SplitThinBudget
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture SplitAccount SplitFixed
variable {n : ℕ} {S T : Finset (Finset (Fin n))} {i j p q r a b c d e t x y : Fin n}
  {A P K D U V W B C X : Finset (Fin n)}

structure Frame (S : Finset (Finset (Fin n))) (A P K : Finset (Fin n)) : Prop
    extends SplitAccount.Data S A P K where
  per : ∀ V : Finset (Fin n), V.card ≤ 2 → Side S V

lemma Frame.dims (h : Frame S A P K) : A.card + (A ∪ P)ᶜ.card + 3 = n := by
  have m := card_compl_add_card (A ∪ P)
  rw [card_union_of_disjoint h.fan.2.1,h.fan.1,Fintype.card_fin] at m
  omega

lemma Frame.equation (h : Frame S A P K) :
    A.card^2 + 2*(A ∪ P)ᶜ.card*(A.card-2) +
    (A ∪ P)ᶜ.card^2 + 4*(A ∪ P)ᶜ.card + 6*n = n^2 + 9 := by
  obtain ⟨a,eq⟩ := Nat.exists_eq_add_of_le h.ha
  simp only [← h.dims]
  rw [eq,show 4+a-2 = 2+a by omega]
  ring

lemma Frame.limit (h : Frame S A P K) (hi : i ∈ (A ∪ P)ᶜ) (id' : i ∉ D)
    (sub : D ⊆ (A ∪ P)ᶜ) : (face (proj (thick S A P) D) i).card ≤
      (lastFace S A P i).card ∧ (lastFace S A P i).card ≤ 2*(A.card-2) := by
  refine ⟨?_,(two_weakly_compatible_proper_fan_bound h.fan h.ok h.ha h.hk hi h.per).1⟩
  rw [← card_image_of_injOn (h.toData.inj hi id' sub)]
  apply card_le_card
  intro B hb
  obtain ⟨W,hw,rfl⟩ := mem_image.mp hb
  exact Spread.project_face sub id' hw

lemma Frame.grow (f : Frame S A P K) (D : Finset (Fin n)) (sub : D ⊆ (A ∪ P)ᶜ)
    (i : Fin n) (hi : i ∈ (A ∪ P)ᶜ) (id' : i ∉ D) :
    (proj (thick S A P) {i}).card ≤ (proj (thick S A P) (insert i D)).card +
      D.card*(2*(A.card-2)) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert j D jd ih =>
    have jx := sub (mem_insert_self j D)
    have le : D ⊆ (A ∪ P)ᶜ := fun _ h => sub (mem_insert_of_mem h)
    have lt := ih le (fun h => id' (mem_insert_of_mem h))
    have ji : j ≠ i := fun e => id' (mem_insert.mpr (.inl e.symm))
    have m := f.limit jx (show j ∉ insert i D by simp [ji,jd]) (insert_subset_iff.mpr ⟨hi,le⟩)
    have t := SplitPuncture.partition (proj (thick S A P) (insert i D)) j
    rw [Spread.step,insert_comm j i] at t
    rw [card_insert_of_notMem jd,Nat.add_mul,one_mul]
    omega

lemma Frame.main (f : Frame S A P K) (i) (hi : i ∈ (A ∪ P)ᶜ)
    (large : n^2 + 7 < (rows S P).card + 6*n) :
    A.card^2 + (A ∪ P)ᶜ.card^2 + 4*(A ∪ P)ᶜ.card + 2*(A.card-2) ≤
      (proj (thick S A P) (A ∪ P)ᶜ).card + (thin S A P).card + 1 +
        (face (proj (thick S A P) ∅) i).card := by
  classical
  have b := f.grow _ (erase_subset _ _) i hi (notMem_erase _ _)
  rw [insert_erase hi,card_erase_of_mem hi] at b
  have h := SplitPuncture.partition (proj (thick S A P) ∅) i
  rw [Spread.step] at h
  have pe : proj (thick S A P) ∅ = thick S A P := by simp [proj]
  rw [pe,show insert i (∅ : Finset (Fin n)) = {i} by rfl] at h
  have w : (thick S A P).card + (thin S A P).card = (rows S P).card :=
    card_filter_add_card_filter_not (s := rows S P) (Heavy A P)
  have t : ((A ∪ P)ᶜ.card-1)*(2*(A.card-2)) + 2*(A.card-2) = 2*(A ∪ P)ᶜ.card*(A.card-2) := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ (A ∪ P)ᶜ.card from le_trans (by decide) f.hk),
      ← mul_assoc,mul_comm (A ∪ P)ᶜ.card 2]
  have eq := f.equation
  rw [pe]
  omega

end SplitThinBudget
namespace SplitThinBudget
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture SplitAccount
variable {n : ℕ} {S : Finset (Finset (Fin n))} {A P K : Finset (Fin n)}

/-- On deleting all residual labels, every thick row still has at least
three labels on both sides of its trace. -/
lemma base_count (f : SplitAccount.Data S A P K) (ha : 5 ≤ A.card)
    (ih : SplitTwoBlock.Smaller n) :
    (proj (thick S A P) (A ∪ P)ᶜ).card + 2 ≤ A.card^2 := by
  have size : (A ∪ P).card = A.card + 3 := by
    rw [card_union_of_disjoint f.fan.2.1,f.fan.1]
  have dims := card_compl_add_card (A ∪ P)
  rw [Fintype.card_fin] at dims
  have hk := f.hk
  have le : (proj (thick S A P) (A ∪ P)ᶜ).card + 6*(A ∪ P).card ≤ (A ∪ P).card^2 + 7 := by
    apply SplitSharp.bound (L := A ∪ P) f.ok ih f.fan.1 subset_union_right (by omega) (by omega)
    intro W hw
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hw
    obtain ⟨⟨s,tag,low,_⟩,lo,up⟩ := mem_thick.mp hv
    have eq : V \ (A ∪ P)ᶜ = V ∩ (A ∪ P) := by rw [sdiff_eq_inter_compl,compl_compl]
    have dis : Disjoint (V ∩ A) (V ∩ P) := f.fan.2.1.mono inter_subset_right inter_subset_right
    have count : (V ∩ (A ∪ P)).card = (V ∩ A).card + (V ∩ P).card := by
      rw [inter_union_distrib_left,card_union_of_disjoint dis]
    rw [eq]
    refine ⟨?_,?_,?_,V,s,rfl⟩
    · rwa [inter_assoc,inter_eq_right.mpr (show P ⊆ A ∪ P from subset_union_right)]
    · by_cases hit : (V ∩ P).Nonempty
      · have pos := card_pos.mpr hit
        omega
      have sub : V ⊆ A ∪ P := by
        intro z hz
        by_contra out
        exact hit (f.fan.blocks f.ok s ⟨z,hz,fun h => out (mem_union_left _ h),
          fun h => out (mem_union_right _ h)⟩ lo)
      rwa [inter_eq_left.mpr sub]
    by_cases hit : (V ∩ P).Nonempty
    · have strict := up hit
      omega
    have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hit)
    have bound : (V ∩ A).card ≤ A.card := card_le_card inter_subset_right
    omega
  rw [size] at le
  nlinarith only [le]

end SplitThinBudget
namespace SplitThinBudget
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture SplitAccount SplitFixed SplitProper SplitCredit
variable {n : ℕ} {S T : Finset (Finset (Fin n))} {i j p q r a b c d e t x y : Fin n}
  {A P K D U V W B C X : Finset (Fin n)}

def Perfect (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) (i : Fin n) :=
  (face (proj (thick S A P) ∅) i).card = 2*(A.card-2)

lemma Frame.exact_size (f : Frame S A P K) (hi : i ∈ (A ∪ P)ᶜ)
    (perfect : Perfect S A P i) : (lastFace S A P i).card = 2*(A.card-2) := by
  have lim := f.limit hi (notMem_empty _) (empty_subset _)
  unfold Perfect at perfect
  omega

lemma Frame.actual (f : Frame S A P K) (hi : i ∈ (A ∪ P)ᶜ) (perfect : Perfect S A P i)
    (v : W ∈ Cards S A P i t) : Step S A P i t (W ∩ A) := by
  let R := face (proj (thick S A P) ∅) i
  let L := (A ∪ P)ᶜ.erase i
  have lift : R.image (fun W => W \ L) = lastFace S A P i := by
    apply eq_of_subset_of_card_le
    · intro B hb
      obtain ⟨V,m,rfl⟩ := mem_image.mp hb
      exact Spread.project_face (empty_subset _) (notMem_empty _) m
    rw [card_image_of_injOn (f.toData.inj hi (notMem_empty _) (empty_subset _))]
    exact (f.exact_size hi perfect).le.trans (le_of_eq (Eq.symm perfect))
  obtain ⟨w,tw⟩ := mem_filter.mp v
  rw [← lift] at w
  obtain ⟨V,m,rfl⟩ := mem_image.mp w
  have z := SplitSharp.trace (V := V) (show L ⊆ (A ∪ P)ᶜ from erase_subset _ _) rfl
  have h : V ∈ face (thick S A P) i := by simpa [R,proj] using m
  obtain ⟨b,ib,u⟩ := mem_face.mp h
  exact ⟨V,⟨(mem_thick.mp b).1.1,z.2.trans tw,z.1⟩,ib,(mem_thick.mp u).1.1⟩

lemma Frame.upper (f : Frame S A P K) (hi : i ∈ (A ∪ P)ᶜ) (ht : t ∈ P) :
    (Cards S A P i t).card ≤ A.card-2 := by
  obtain ⟨g,size,_⟩ := path_info f.toData hi f.per ht
  have := g.bound
  omega

lemma Frame.arm (f : Frame S A P K) (hi : i ∈ (A ∪ P)ᶜ) (perfect : Perfect S A P i)
    (ht : t ∈ P) (eq : (Cards S A P i t).card = A.card-2) : SyncFan.Full S A P i t := by
  obtain ⟨g,size,_⟩ := path_info f.toData hi f.per ht
  have ha := f.ha
  have cov := g.cover (show Tall A (SplitProper.path S A P i t) by unfold Tall; omega)
  intro k hk
  simp only [mem_insert,mem_singleton] at hk
  have e : k ∈ (SplitProper.path S A P i t).image Finset.card := by
    rw [cov,mem_Icc]
    omega
  obtain ⟨B,b,bk⟩ := mem_image.mp e
  rcases mem_insert.mp b with l|l
  · rw [l] at bk; omega
  obtain ⟨W,v,rfl⟩ := mem_image.mp l
  exact ⟨_,bk,f.actual hi perfect v⟩

lemma Frame.sum (f : Frame S A P K) (hi : i ∈ (A ∪ P)ᶜ) (perfect : Perfect S A P i)
    (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    (Cards S A P i p).card + (Cards S A P i q).card + (Cards S A P i r).card =
      2*(A.card-2) := by
  have e : P = {p,q,r} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hp,insert_subset_iff.mpr
      ⟨hq,singleton_subset_iff.mpr hr⟩⟩) (by simp [f.fan.1,pq,pr,qr])
  have len := SplitCredit.three (R := lastFace S A P i) (fun W h => by
    obtain ⟨t,ht,tag,_⟩ := lifts f.toData hi (notMem_erase _ _) (erase_subset i _) h
    exact ⟨t,ht,tag⟩) e pq pr qr
  exact len.symm.trans (f.exact_size hi perfect)

lemma Frame.both (f : Frame S A P K) (hi : i ∈ (A ∪ P)ᶜ)
    (perfect : Perfect S A P i) (hr : r ∈ P) (none : (Cards S A P i r).card = 0) :
    SplitFixed.Both S A P i := by
  have sz : (P.erase r).card = 2 := by rw [card_erase_of_mem hr,f.fan.1]
  obtain ⟨p,q,pq,listed⟩ := card_eq_two.mp sz
  have pP := mem_erase.mp (show p ∈ P.erase r by rw [listed]; simp)
  have qP := mem_erase.mp (show q ∈ P.erase r by rw [listed]; simp)
  have z := f.sum hi perfect pP.2 qP.2 hr pq pP.1 qP.1
  have u := f.upper hi pP.2
  have v := f.upper hi qP.2
  exact ⟨p,pP.2,q,qP.2,r,hr,by simp [pq,pP.1,qP.1],f.arm hi perfect pP.2 (by omega),
    f.arm hi perfect qP.2 (by omega)⟩
end SplitThinBudget
namespace SplitThinBudget
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture SplitAccount SplitFixed SplitProper SplitCredit
variable {n : ℕ} {S T : Finset (Finset (Fin n))} {i j p q r a b c d e t x y : Fin n}
  {A P K D U V W B C X : Finset (Fin n)}

lemma Frame.from_sharp (f : Frame S A P K) (hi : i ∈ (A ∪ P)ᶜ)
    (perfect : Perfect S A P i) (s : Sharp S A P i) : SplitFixed.Both S A P i := by
  obtain ⟨_,p,hp,q,hq,pq,_,_,only⟩ := s
  obtain ⟨r,hr,off⟩ := exists_mem_notMem_of_card_lt_card
    (show ({p,q} : Finset (Fin n)).card < P.card from
      lt_of_le_of_lt card_le_two (by rw [f.fan.1]; decide))
  apply f.both hi perfect hr
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro W w
  obtain ⟨l,lo,up⟩ := parts f.toData hi w
  exact off (by simpa only [mem_insert,mem_singleton] using (only r hr _ l lo up))

lemma Frame.align (f : Frame S A P K)
    (all : ∀ j ∈ (A ∪ P)ᶜ, Perfect S A P j)
    (hi : i ∈ (A ∪ P)ᶜ) (fi : First S A P i a) (bi : SplitFixed.Both S A P i)
    (j) (hj : j ∈ (A ∪ P)ᶜ) : SplitFixed.Both S A P j := by
  by_cases ij : i = j
  · exact ij ▸ bi
  have h := all j hj
  by_cases z : ∃ t ∈ P, (Cards S A P j t).card = 0
  · obtain ⟨t,ht,g⟩ := z
    exact f.both hj h ht g
  have ha : A.card = 4 := by
    have low := f.ha
    by_contra ne
    exact z ((two_weakly_compatible_proper_fan_bound f.fan f.ok f.ha f.hk hj f.per).2
      (by omega) (f.exact_size hj h))
  have duo : SplitFourFan.Duo S A P i j a :=
    ⟨f.fan,f.ok,ha,hi,hj,ij,fi,bi,f.per⟩
  have get {t : Fin n} (ht : t ∈ P) :
      ∃ B : Finset (Fin n), Step S A P j t B ∧ 2 ≤ B.card ∧ B.card < 4 := by
    have nz : (Cards S A P j t).card ≠ 0 := fun eq => z ⟨t,ht,eq⟩
    obtain ⟨W,v⟩ := card_pos.mp (Nat.pos_of_ne_zero nz)
    obtain ⟨_,lo,up⟩ := parts f.toData hj v
    exact ⟨_,f.actual hj h v,lo,up.trans_eq ha⟩
  have miss {p q r : Fin n} (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P)
      (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) : (Cards S A P j p).card < 2 := by
    by_contra! big
    have bound := f.upper hj hp
    have full := f.arm hj h hp (by omega)
    obtain ⟨B,b,bl,bu⟩ := get hq
    obtain ⟨C,c,cl,cu⟩ := get hr
    exact cu.not_ge (two_weakly_compatible_four_outside_fan_obstruction duo ⟨hp,hq,hr,pq,pr,qr⟩
      f.hk full b bl bu C c cl)
  obtain ⟨p,q,r,pq,pr,qr,e⟩ := card_eq_three.mp f.fan.1
  have hp : p ∈ P := by rw [e]; simp
  have hq : q ∈ P := by rw [e]; simp
  have hr : r ∈ P := by rw [e]; simp
  have total := f.sum hj h hp hq hr pq pr qr
  have x := miss hp hq hr pq pr qr
  have y := miss hq hr hp qr pq.symm pr.symm
  have w := miss hr hp hq pr.symm qr.symm pq
  omega

end SplitThinBudget

theorem two_weakly_compatible_thin_fan_upper_bound {n : ℕ} (hn : 8 ≤ n)
    {S : Finset (Finset (Fin n))} {A P : Finset (Fin n)}
    (fan : OP2807.Bridge.Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (ha : 4 ≤ A.card) (hk : 3 ≤ (A ∪ P)ᶜ.card)
    (per : ∀ V : Finset (Fin n), V.card ≤ 2 → OP2807.Bridge.Side S V)
    (root : ∀ V ∈ S, (⟨0, by omega⟩ : Fin n) ∉ V)
    (ih : SplitTwoBlock.Smaller n)
    (budget : (5 ≤ A.card ∧ (SplitSharp.thin S A P).card ≤ (A ∪ P)ᶜ.card^2 + 4*(A ∪ P)ᶜ.card) ∨
      ((SplitSharp.thin S A P).card ≤ (A ∪ P)ᶜ.card^2 + 4*(A ∪ P)ᶜ.card + 2 ∧
         ∃ i ∈ (A ∪ P)ᶜ, SplitSharp.Sharp S A P i) ∨
      (SplitTwoBlock.proj (SplitSharp.thick S A P) (A ∪ P)ᶜ).card + (SplitSharp.thin S A P).card + 2 ≤
        A.card^2 + (A ∪ P)ᶜ.card^2 + 4*(A ∪ P)ᶜ.card) :
    S.card ≤ (3*n^2-11*n+16)/2 := by
  obtain ⟨K,ka,ks⟩ := Finset.exists_subset_card_eq (show 2 ≤ A.card by omega)
  have f : SplitThinBudget.Frame S A P K := ⟨⟨fan,ok,ha,hk,ka,ks⟩,per⟩
  by_cases m : (SplitSharp.rows S P).card + 6*n ≤ n^2 + 7
  · exact SplitSharp.rooted hn root fan.1 m
  have large := lt_of_not_ge m
  have above :
      A.card^2 + (A ∪ P)ᶜ.card^2 + 4*(A ∪ P)ᶜ.card ≤
        (SplitTwoBlock.proj (SplitSharp.thick S A P) (A ∪ P)ᶜ).card + (SplitSharp.thin S A P).card + 1 := by
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (A ∪ P)ᶜ.card by omega)
    have x := f.main j hj large
    have b := f.limit hj (Finset.notMem_empty _) (Finset.empty_subset _)
    omega
  rcases budget with ⟨big,low⟩|⟨cap,i,hi,s⟩|low
  · have base := SplitThinBudget.base_count f.toData big ih
    omega
  · have base := SplitFixed.core_bound fan ok ha hk ih hi s
    have all (j) (hj : j ∈ (A ∪ P)ᶜ) : SplitThinBudget.Perfect S A P j := by
      have z := f.main j hj large
      have b := f.limit hj (Finset.notMem_empty _) (Finset.empty_subset _)
      unfold SplitThinBudget.Perfect
      omega
    obtain ⟨a,fi⟩ := s.1
    have both := f.align all hi fi (f.from_sharp hi (all i hi) s)
    have ret := (two_weakly_compatible_fan_marker_propagation fan ok ha hi fi both).2.2
    obtain ⟨e,he,ne⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({a} : Finset (Fin n)).card < A.card by simp; omega)
    have ae : a ≠ e := ne_of_mem_of_not_mem (Finset.mem_singleton_self a) ne
    have dat : SplitAccount.Data S A P {a,e} :=
      ⟨fan,ok,ha,hk,Finset.insert_subset_iff.mpr ⟨fi.1,Finset.singleton_subset_iff.mpr he⟩,
        by simp [ae]⟩
    exact two_weakly_compatible_retained_pair_fan_upper_bound hn dat per root ih hi s (ret e he ae)
  omega
