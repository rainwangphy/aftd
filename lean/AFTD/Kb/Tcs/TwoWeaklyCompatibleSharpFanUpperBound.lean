import AFTD.Prelude
import AFTD.Kb.Tcs.TwoWeaklyCompatibleProjectedFanMarkers
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTwoBlockUpperBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleUnionPeripheral
import AFTD.Kb.Tcs.SplitSidesPeripheralCard
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFiveFanLoss
import AFTD.Kb.Tcs.SplitSidesProjectionLossAndSquares
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.TwoWeaklyCompatibleFanMarkerSynchronization
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# two_weakly_compatible_sharp_fan_upper_bound

Topic: combinatorics   Node: 59a55b19418a

Provenance: original. Related work: OP-3554, projected triangle and fan methods of AFTD OP-2807. See arXiv:2612.01710, section 2 and Appendix A for the forbidden configuration and projection. Experiments 100920 and 100951 on possible initial markers.

For n at least 8 assume the proposed bound f(m) = (3m²−11m+16)/2 on all 2-weakly compatible families omitting 0 for 8 ≤ m < n. Let S on n labels be 2-weakly compatible, omit 0, and represent all sets of size at most two. Either orientation can represent a set. Suppose A and P are disjoint with at least four and exactly three labels respectively and there are at least three residual labels outside their union. Every A plus one tag from P is represented. At a residual label i, a subset B of A is active for tag t if two represented sets meet P in {t} and A in B and have opposite membership at i, with no restriction at other residual labels. Suppose at every i there is a first point a in A with a represented set through i meeting A in {a} at each single tag, and there are two distinct tags having active sets of every size from one to |A|. At the remaining tag there is no active set of size from two to |A|−1. Then |S| ≤ f(n).
-/

set_option maxHeartbeats 2200000
namespace SplitSharp
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitPuncture
variable {n : ℕ} {S T : Finset (Finset (Fin n))} {i j p q a x y : Fin n}
  {A P D U V W B C X : Finset (Fin n)}

def Sharp (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) (i : Fin n) :=
  (∃ a, First S A P i a) ∧
  ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ Complete S A P i p ∧ Complete S A P i q ∧
    ∀ t ∈ P, ∀ B : Finset (Fin n), Lift S A P i t B → 2 ≤ B.card → B.card < A.card →
      t = p ∨ t = q

lemma Sharp.good (s : Sharp S A P i) : ∃ a, Good S A P i a := by
  obtain ⟨⟨a,f⟩,p,hp,q,hq,pq,u,v,_⟩ := s
  exact ⟨a,f,p,hp,q,hq,pq,u,v⟩

structure Setup (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) : Prop where
  fan : Fan S A P
  ok : split_sides_two_weakly_compatible S
  ha : 4 ≤ A.card
  hk : 3 ≤ (A ∪ P)ᶜ.card
  sharp : ∀ i ∈ (A ∪ P)ᶜ, Sharp S A P i
  ih : Smaller n

def Row (S : Finset (Finset (Fin n))) (P W : Finset (Fin n)) : Prop :=
  Side S W ∧ (W ∩ P).card ≤ 1 ∧ 3 ≤ W.card ∧ W.card + 3 ≤ n

def Heavy (A P W : Finset (Fin n)) : Prop :=
  2 ≤ (W ∩ A).card ∧ ((W ∩ P).Nonempty → (W ∩ A).card < A.card)

open scoped Classical in
noncomputable def rows (S : Finset (Finset (Fin n))) (P : Finset (Fin n)) :=
  univ.filter (Row S P)

open scoped Classical in
noncomputable def thick (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) :=
  (rows S P).filter (Heavy A P)

open scoped Classical in
noncomputable def thin (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) :=
  (rows S P).filter (fun W => ¬ Heavy A P W)

lemma mem_rows : W ∈ rows S P ↔ Row S P W := by
  classical
  simp only [rows,mem_filter,mem_univ,true_and]

lemma mem_thick : W ∈ thick S A P ↔ Row S P W ∧ Heavy A P W := by
  classical
  simp only [thick,mem_filter,mem_rows]

lemma mem_thin : W ∈ thin S A P ↔ Row S P W ∧ ¬Heavy A P W := by
  classical
  simp only [thin,mem_filter,mem_rows]

lemma Setup.dims (f : Setup S A P) : A.card + (A ∪ P)ᶜ.card + 3 = n := by
  have h := card_compl_add_card (A ∪ P)
  rw [card_union_of_disjoint f.fan.2.1,f.fan.1,Fintype.card_fin] at h
  omega

lemma trace (s : D ⊆ (A ∪ P)ᶜ) (e : V \ D = W) :
    V ∩ A = W ∩ A ∧ V ∩ P = W ∩ P := by
  have h : Disjoint D (A ∪ P) := disjoint_left.mpr fun _ h => mem_compl.mp (s h)
  rw [← e]
  constructor
  · ext z
    simp only [mem_inter,mem_sdiff]
    have : z ∈ A → z ∉ D := fun m => disjoint_left.mp (disjoint_union_right.mp h).1.symm m
    tauto
  · ext z
    simp only [mem_inter,mem_sdiff]
    have : z ∈ P → z ∉ D := fun m => disjoint_left.mp (disjoint_union_right.mp h).2.symm m
    tauto

lemma ins (hi : i ∈ (A ∪ P)ᶜ) (W : Finset (Fin n)) :
    insert i W ∩ A = W ∩ A ∧ insert i W ∩ P = W ∩ P := by
  simp only [mem_compl,mem_union] at hi
  constructor <;> ext z <;> simp only [mem_inter,mem_insert] <;> grind

end SplitSharp
namespace SplitSharp
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitPuncture
variable {n : ℕ} {S T : Finset (Finset (Fin n))} {i j p q a x y : Fin n}
  {A P D U V W B C X : Finset (Fin n)}

lemma Setup.lifts (f : Setup S A P) (hi : i ∈ (A ∪ P)ᶜ) (id' : i ∉ D)
    (sub : D ⊆ (A ∪ P)ᶜ) (hw : W ∈ face (proj (thick S A P) D) i) :
    ∃ t ∈ P, W ∩ P = {t} ∧ Lift S A P i t (W ∩ A) ∧
      2 ≤ (W ∩ A).card ∧ (W ∩ A).card < A.card := by
  obtain ⟨b,ib,u⟩ := mem_face.mp hw
  obtain ⟨U,hu,eu⟩ := mem_image.mp u
  obtain ⟨V,hv,ev⟩ := mem_image.mp b
  change U \ D = insert i W at eu
  change V \ D = W at ev
  obtain ⟨⟨su,pt,_⟩,lo,up⟩ := mem_thick.mp hu
  have iu := (Spread.lift_mem eu id').mpr (mem_insert_self i W)
  have iv := mt (Spread.lift_mem ev id').mp ib
  have ne := f.fan.blocks f.ok su ⟨i,iu,fun h => mem_compl.mp hi (mem_union_left _ h),
      fun h => mem_compl.mp hi (mem_union_right _ h)⟩ lo
  have one : (U ∩ P).card = 1 := le_antisymm pt (card_pos.mpr ne)
  obtain ⟨t,ht⟩ := card_eq_one.mp one
  have hp : t ∈ P := (mem_inter.mp (show t ∈ U ∩ P by rw [ht]; simp)).2
  have ua := (trace sub eu).1.trans (ins hi W).1
  have wp := ((trace sub eu).2.trans (ins hi W).2).symm.trans ht
  rw [← ua]
  exact ⟨t,hp,wp,⟨⟨U,⟨su,ht,rfl⟩,iu⟩,
    V,⟨(mem_thick.mp hv).1.1,(trace sub ev).2.trans wp,(trace sub ev).1.trans ua.symm⟩,iv⟩,
    lo,up ne⟩

lemma Setup.compare (f : Setup S A P) (hi : i ∈ (A ∪ P)ᶜ) (id' : i ∉ D)
    (sub : D ⊆ (A ∪ P)ᶜ) (hb : B ∈ face (proj (thick S A P) D) i)
    (hc : C ∈ face (proj (thick S A P) D) i)
    (et : B ∩ P = C ∩ P) (ez : (B ∩ A).card = (C ∩ A).card) : C ⊆ B := by
  obtain ⟨p,hp,b,lb,lo,_⟩ := f.lifts hi id' sub hb
  obtain ⟨q,_,c,lc,_⟩ := f.lifts hi id' sub hc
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

def code (A P B : Finset (Fin n)) := (B ∩ P, (B ∩ A).card)

lemma Setup.cost (f : Setup S A P) (hi : i ∈ (A ∪ P)ᶜ) (id' : i ∉ D)
    (sub : D ⊆ (A ∪ P)ᶜ) :
    (face (proj (thick S A P) D) i).card ≤ 2*(A.card-2) ∧
    ((face (proj (thick S A P) D) i).card = 2*(A.card-2) → D = ∅ → Rich S A P i) := by
  classical
  obtain ⟨first,p,hp,q,hq,pq,_,_,only⟩ := f.sharp i hi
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
    obtain ⟨t,ht,e,l,lo,up⟩ := f.lifts hi id' sub hB
    refine mem_product.mpr ⟨?_,mem_Ico.mpr ⟨lo,up⟩⟩
    change B ∩ P ∈ ({({p} : Finset (Fin n)),{q}} : Finset (Finset (Fin n)))
    rcases only t ht _ l lo up with rfl|rfl <;> simp [e]
  refine ⟨inj ▸ size ▸ (card_le_card inc),?_⟩
  intro e zero
  have eq : F.image (code A P) = J := eq_of_subset_of_card_le inc
    (by rw [inj,size]; exact e.ge)
  have full (t) (ht : t = p ∨ t = q) : Full S A P i t := by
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
  exact ⟨first,one_lt_card.mpr ⟨p,mem_filter.mpr ⟨hp,full p (.inl rfl)⟩,
    q,mem_filter.mpr ⟨hq,full q (.inr rfl)⟩,pq⟩⟩

lemma Setup.spend (f : Setup S A P) (hi : i ∈ (A ∪ P)ᶜ) (poor : ¬ Rich S A P i)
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

end SplitSharp
-- Additional import before Build.lean: AFTD.Kb.Tcs.TwoWeaklyCompatibleUnionPeripheral
-- AFTD.Kb.Tcs.SplitSidesPeripheralCard is imported by TwoWeaklyCompatibleTenProjectionThreshold.
namespace SplitSharp
open Finset OP2807.Bridge SplitTwoBlock SplitFive

/-- A trace meeting at most one of three tags selects just one orientation.
After relabeling, the smaller-ground-set bound charges only nonperipheral splits. -/
lemma bound {n : ℕ} {S T : Finset (Finset (Fin n))} {P L : Finset (Fin n)}
    (ok : split_sides_two_weakly_compatible S) (ih : Smaller n) (hp : P.card = 3)
    (pl : P ⊆ L) (big : 8 ≤ L.card) (small : L.card < n)
    (realize : ∀ W ∈ T, (W ∩ P).card ≤ 1 ∧ 3 ≤ W.card ∧ W.card + 3 ≤ L.card ∧
      ∃ V, Side S V ∧ V ∩ L = W) :
    T.card + 6*L.card ≤ L.card^2 + 7 := by
  classical
  let z : Fin L.card := ⟨0,by omega⟩
  let e := L.equivFin.symm
  let g : Fin L.card ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  have inside (i) : g i ∈ L := (e i).property
  have cover (j) (hj : j ∈ L) : ∃ i, g i = j := by
    obtain ⟨i,ei⟩ := e.surjective ⟨j,hj⟩
    exact ⟨i,congrArg Subtype.val ei⟩
  have back (W) (hw : W ∈ T) : (shrink g W).map g = W := by
    obtain ⟨V,_,eq⟩ := (realize W hw).2.2.2
    have wl : W ⊆ L := by rw [← eq]; exact inter_subset_right
    ext j
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_map.mp h
      exact (mem_shrink g W i).mp hi
    intro h
    obtain ⟨i,ei⟩ := cover j (wl h)
    exact mem_map.mpr ⟨i,(mem_shrink g W i).mpr (by rwa [ei]),ei⟩
  let f (W : Finset (Fin n)) := SplitTwoBlock.norm z (shrink g W)
  have opposite (W) (hw : W ∈ T) (B) (hb : B ∈ T)
      (eq : shrink g W = (shrink g B)ᶜ) : False := by
    have sub : P ⊆ (W ∩ P) ∪ (B ∩ P) := by
      intro j hj
      by_cases h : j ∈ B
      · exact mem_union_right _ (mem_inter.mpr ⟨h,hj⟩)
      obtain ⟨i,ei⟩ := cover j (pl hj)
      have a : i ∈ shrink g W := by
        rw [eq,mem_compl,mem_shrink,ei]
        exact h
      exact mem_union_left _ (mem_inter.mpr ⟨ei ▸ (mem_shrink g W i).mp a,hj⟩)
    have h := (card_le_card sub).trans (card_union_le _ _)
    have a := (realize W hw).1
    have b := (realize B hb).1
    omega
  have inj : Set.InjOn f (↑T : Set (Finset (Fin n))) := by
    intro W hw B hb eq
    have direct (h : shrink g W = shrink g B) : W = B := by
      rw [← back W hw, ← back B hb, h]
    change SplitTwoBlock.norm z (shrink g W) = SplitTwoBlock.norm z (shrink g B) at eq
    by_cases a : z ∈ shrink g W <;> by_cases b : z ∈ shrink g B <;>
      simp only [SplitTwoBlock.norm,a,b,if_true,if_false] at eq
    · exact direct (by simpa using congrArg (fun X : Finset (Fin L.card) => Xᶜ) eq)
    · exact (opposite B hb W hw eq.symm).elim
    · exact (opposite W hw B hb eq).elim
    · exact direct eq
  have side (W) (hw : W ∈ T) : Side (S.image (shrink g)) (f W) := by
    obtain ⟨V,hV,eq⟩ := (realize W hw).2.2.2
    have tr : shrink g W = shrink g V := by
      ext i
      rw [← eq,mem_shrink,mem_shrink,mem_inter]
      exact and_iff_left (inside i)
    have u : Side (S.image (shrink g)) (shrink g V) := by
      rcases hV with h|h
      · exact Or.inl (mem_image_of_mem (shrink g) h)
      have c : (shrink g V)ᶜ = shrink g Vᶜ := by
        ext i
        simp only [mem_shrink,mem_compl]
      exact Or.inr (c.symm ▸ mem_image_of_mem (shrink g) h)
    unfold f
    rw [tr,SplitTwoBlock.norm]
    split
    · exact u.flip
    · exact u
  have good : split_sides_two_weakly_compatible (T.image f) := by
    rintro ⟨p,q,A,pq,pa,qa,sz,w⟩
    apply shrink_compat g ok
    refine ⟨p,q,A,pq,pa,qa,sz,?_⟩
    intro a ha
    obtain ⟨U,hU,eq,t⟩ := w a ha
    obtain ⟨W,hW,rfl⟩ := mem_image.mp hU
    rcases side W hW with h|h
    · exact ⟨f W,h,eq,t⟩
    refine ⟨(f W)ᶜ,h,by simpa only [mem_compl,not_iff_not] using eq,?_⟩
    intro b hb
    simpa only [mem_compl,not_iff_not] using t b hb
  let R := ((univ : Finset (Fin L.card)).erase z).powerset.filter
    fun B => B.card ≤ 2 ∨ L.card - 2 ≤ B.card
  have dis : Disjoint (T.image f) R := by
    refine disjoint_left.mpr ?_
    intro U hu h
    obtain ⟨W,hW,rfl⟩ := mem_image.mp hu
    have size : (shrink g W).card = W.card := by
      simpa only [card_map] using congrArg Finset.card (back W hW)
    have low := (realize W hW).2.1
    have high := (realize W hW).2.2.1
    have per : (f W).card ≤ 2 ∨ L.card - 2 ≤ (f W).card := (mem_filter.mp h).2
    unfold f at per
    by_cases m : z ∈ shrink g W
    · rw [SplitTwoBlock.norm,if_pos m,card_compl,Fintype.card_fin,size] at per
      omega
    · rw [SplitTwoBlock.norm,if_neg m,size] at per
      omega
  have root : ∀ U ∈ T.image f ∪ R, z ∉ U := by
    intro U h
    rcases mem_union.mp h with h|h
    · obtain ⟨W,hW,rfl⟩ := mem_image.mp h
      by_cases m : z ∈ shrink g W <;> simp [f,SplitTwoBlock.norm,m]
    exact fun hz => notMem_erase z univ (mem_powerset.mp (mem_filter.mp h).1 hz)
  have unionOK := two_weakly_compatible_union_peripheral (T.image f) R good
    (fun B h => (mem_filter.mp h).2)
  have upper := upper_twice big (ih _ big small _ root unionOK)
  have rc : R.card = (L.card - 1) * (L.card - 2) / 2 + 2 * L.card :=
    split_sides_peripheral_card L.card (by omega)
  rw [card_union_of_disjoint dis,card_image_of_injOn inj,rc] at upper
  have poly : (L.card - 1) * (L.card - 2) + 3*L.card = L.card^2 + 2 := by
    obtain ⟨k,ek⟩ := Nat.exists_eq_add_of_le big
    rw [ek,show 8+k-1 = 7+k by omega,show 8+k-2 = 6+k by omega]
    ring
  omega

end SplitSharp
namespace SplitSharp
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitPuncture
variable {n : ℕ} {S T : Finset (Finset (Fin n))} {i j p q a x y : Fin n}
  {A P D U V W B C X : Finset (Fin n)}

lemma Setup.marker (f : Setup S A P) (row : Row S P W)
    (single : W ∩ A = {a}) : a ∈ support S A P := by
  classical
  obtain ⟨sw,hp,hw,_⟩ := row
  have aa : a ∈ A := (mem_inter.mp (show a ∈ W ∩ A by rw [single]; simp)).2
  have count : 2 ≤ (W ∩ (A ∪ P)ᶜ).card + (W ∩ P).card := by
    have h := card_sdiff_add_card_inter W (A ∪ P)
    rw [sdiff_eq_inter_compl,inter_union_distrib_left,single] at h
    have u := card_union_le ({a} : Finset (Fin n)) (W ∩ P)
    rw [card_singleton] at u
    omega
  obtain ⟨i,ii⟩ := card_pos.mp (show 0 < (W ∩ (A ∪ P)ᶜ).card by omega)
  obtain ⟨iw,hi⟩ := mem_inter.mp ii
  obtain ⟨b,gi⟩ := (f.sharp _ hi).good
  have sb : b ∈ support S A P := mem_filter.mpr ⟨gi.1.1,i,hi,gi⟩
  by_cases e : (W ∩ P).card = 1
  · obtain ⟨t,ht⟩ := card_eq_one.mp e
    have hit : Hit S A P i t {a} := ⟨W,⟨sw,ht,single⟩,iw⟩
    exact (mem_singleton.mp (hit.contains f.fan f.ok hi gi.1 (singleton_nonempty _))) ▸ sb
  obtain ⟨j,hj,k,hk,jk⟩ := one_lt_card.mp (show 1 < (W ∩ (A ∪ P)ᶜ).card by omega)
  obtain ⟨jw,jx⟩ := mem_inter.mp hj
  obtain ⟨kw,kx⟩ := mem_inter.mp hk
  obtain ⟨c,gj⟩ := (f.sharp _ jx).good
  obtain ⟨d,gk⟩ := (f.sharp _ kx).good
  have wp : Disjoint W P := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  rcases untagged f.fan f.ok f.ha jx kx jk gj gk sw jw kw wp single with u|u
  · rw [u]; exact mem_filter.mpr ⟨gj.1.1,j,jx,gj⟩
  rw [u]; exact mem_filter.mpr ⟨gk.1.1,k,kx,gk⟩

lemma Setup.types (f : Setup S A P) (sub : support S A P ⊆ D)
    (hw : W ∈ thin S A P) :
    (W ⊆ (A \ D)ᶜ ∧ (W ∩ A).card ≤ 1) ∨
    (A ⊆ W ∧ (W ∩ P).card = 1) := by
  obtain ⟨row,h⟩ := mem_thin.mp hw
  by_cases small : (W ∩ A).card ≤ 1
  · refine .inl ⟨?_,small⟩
    intro a aw
    apply mem_compl.mpr
    intro ha
    obtain ⟨aa,ad⟩ := mem_sdiff.mp ha
    have s : {a} ⊆ W ∩ A := singleton_subset_iff.mpr (mem_inter.mpr ⟨aw,aa⟩)
    exact ad (sub (f.marker row (eq_of_subset_of_card_le s (by simpa)).symm))
  have big : 2 ≤ (W ∩ A).card := by omega
  have z : (W ∩ P).Nonempty := by
    by_contra k
    exact h ⟨big,fun m => (k m).elim⟩
  have eq : W ∩ A = A := eq_of_subset_of_card_le inter_subset_right
    (le_of_not_gt fun lt => h ⟨big,fun _ => lt⟩)
  exact .inr ⟨inter_eq_right.mp eq,le_antisymm row.2.1 (card_pos.mpr z)⟩

lemma Setup.thin_bound (f : Setup S A P) :
    (thin S A P).card ≤ (A ∪ P)ᶜ.card^2 + 4*(A ∪ P)ᶜ.card + 2 := by
  classical
  have markers := two_weakly_compatible_projected_fan_markers f.fan f.ok f.ha
  obtain ⟨D,sub,da,sz⟩ := exists_subsuperset_card_eq
    (show support S A P ⊆ A from filter_subset _ _) markers (by have := f.ha; omega)
  let L := (A \ D)ᶜ
  have pl : P ⊆ L := fun _ h => mem_compl.mpr fun k =>
    disjoint_left.mp f.fan.2.1.symm h (mem_sdiff.mp k).1
  have dl : D ⊆ L := fun _ h => mem_compl.mpr fun k => (mem_sdiff.mp k).2 h
  have lk : L.card + (A.card - 2) = n := by
    have u := card_compl_add_card (A \ D)
    rw [card_sdiff_of_subset da,sz,Fintype.card_fin] at u
    exact u
  have dim := f.dims
  have hk := f.hk
  have ha := f.ha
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
    rcases f.types sub hu with ⟨ul,u⟩|⟨au,_⟩ <;> rcases f.types sub hv with ⟨vl,v⟩|⟨av,_⟩
    · rwa [inter_eq_left.mpr ul,inter_eq_left.mpr vl] at e
    · exact (conflict u av e).elim
    · exact (conflict v au e.symm).elim
    ext i
    have m : i ∈ U ∩ L ↔ i ∈ V ∩ L := by rw [e]
    simp only [mem_inter, L, mem_compl,mem_sdiff] at m
    by_cases a : i ∈ A
    · exact iff_of_true (au a) (av a)
    simpa [a] using m
  have le : T.card + 6*L.card ≤ L.card^2 + 7 := by
    apply bound f.ok f.ih f.fan.1 pl (by omega) (by omega)
    intro B hb
    obtain ⟨W,hw,rfl⟩ := mem_image.mp hb
    obtain ⟨sw,tag,low,up⟩ := (mem_thin.mp hw).1
    refine ⟨?_,?_,?_,W,sw,rfl⟩
    · rwa [inter_assoc,inter_eq_right.mpr pl]
    · rcases f.types sub hw with ⟨wl,_⟩|⟨aw,one⟩
      · rwa [inter_eq_left.mpr wl]
      have m : D ∪ (W ∩ P) ⊆ W ∩ L :=
        union_subset (cover aw) (inter_subset_inter (Subset.refl _) pl)
      have dis : Disjoint D (W ∩ P) := (f.fan.2.1.mono_left da).mono_right inter_subset_right
      have t := card_le_card m
      rwa [card_union_of_disjoint dis,sz,one] at t
    have count := card_sdiff_add_card_inter L W
    rw [inter_comm L W] at count
    suffices 3 ≤ (L \ W).card by omega
    rcases f.types sub hw with ⟨_,u⟩|⟨aw,_⟩
    · have sub' : (P \ W) ∪ (D \ W) ⊆ L \ W :=
        union_subset (sdiff_subset_sdiff pl (Subset.refl _)) (sdiff_subset_sdiff dl (Subset.refl _))
      have dis : Disjoint (P \ W) (D \ W) :=
        (f.fan.2.1.symm.mono_right da).mono sdiff_subset sdiff_subset
      have b := card_le_card sub'
      rw [card_union_of_disjoint dis] at b
      have p := card_sdiff_add_card_inter P W
      rw [f.fan.1,inter_comm] at p
      have d := card_sdiff_add_card_inter D W
      rw [sz,inter_comm] at d
      have m := card_le_card (inter_subset_inter (Subset.refl W) da)
      omega
    have eq : Wᶜ ⊆ L \ W := fun _ h =>
      mem_sdiff.mpr ⟨mem_compl.mpr fun r => mem_compl.mp h (aw (mem_sdiff.mp r).1),mem_compl.mp h⟩
    have w := card_compl_add_card W
    rw [Fintype.card_fin] at w
    exact le_trans (by omega) (card_le_card eq)
  rw [size,show L.card = (A ∪ P)ᶜ.card+5 by omega] at le
  nlinarith only [le]

end SplitSharp
namespace SplitSharp
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitPuncture
variable {n : ℕ} {S T : Finset (Finset (Fin n))} {i j p q a x y : Fin n}
  {A P D U V W B C X : Finset (Fin n)}

lemma Setup.heavy_trace (f : Setup S A P) (hx : x ∈ (A ∪ P)ᶜ)
    (hw : W ∈ proj (thick S A P) ((A ∪ P)ᶜ.erase x)) :
    Heavy A P W ∧ (W ∩ P).card ≤ 1 ∧ 3 ≤ W.card ∧ W.card + 3 ≤ A.card + 4 ∧
      ∃ V, Side S V ∧ V ∩ insert x (A ∪ P) = W := by
  obtain ⟨V,hv,rfl⟩ := mem_image.mp hw
  obtain ⟨⟨s,tag,low,_⟩,lo,up⟩ := mem_thick.mp hv
  have eq : V \ (A ∪ P)ᶜ.erase x = V ∩ insert x (A ∪ P) := by
    ext z
    simp only [mem_sdiff,mem_erase,mem_compl,mem_inter,mem_insert]
    tauto
  have ta := trace (erase_subset x (A ∪ P)ᶜ) (V := V) rfl
  refine ⟨by rw [Heavy,← ta.1,← ta.2]; exact ⟨lo,up⟩,by rwa [← ta.2],?_,?_,V,s,eq.symm⟩
  · rw [eq,inter_comm]
    by_cases e : (V ∩ P).Nonempty
    · have dis : Disjoint (V ∩ A) (V ∩ P) := f.fan.2.1.mono inter_subset_right inter_subset_right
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
      exact f.fan.blocks f.ok s ⟨z,hz,fun h => l (mem_union_left _ h),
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

lemma Setup.thick_bound (f : Setup S A P) (hx : x ∈ (A ∪ P)ᶜ) :
    (proj (thick S A P) ((A ∪ P)ᶜ.erase x)).card + 7 ≤ A.card^2 + 2*A.card := by
  let L := insert x (A ∪ P)
  let T := proj (thick S A P) ((A ∪ P)ᶜ.erase x)
  have size : L.card = A.card+4 := by
    unfold L
    rw [card_insert_of_notMem (mem_compl.mp hx),card_union_of_disjoint f.fan.2.1,f.fan.1]
  obtain ⟨a,ha,hits⟩ := (f.sharp _ hx).1
  have xp : x ∉ P := fun h => mem_compl.mp hx (mem_union_right _ h)
  have xa : x ∉ A := fun h => mem_compl.mp hx (mem_union_left _ h)
  have ap := disjoint_left.mp f.fan.2.1 ha
  have ax := ne_of_mem_of_not_mem ha xa
  let high (p : Fin n) := insert p A
  let low (p : Fin n) := insert p ({x,a} : Finset (Fin n))
  have top (p) (hp : p ∈ P) : high p ∩ P = {p} := by
    ext z
    have op : z ∈ A → z ∉ P := fun h => disjoint_left.mp f.fan.2.1 h
    simp only [high,mem_inter,mem_insert,mem_singleton]
    grind
  have bot (p) (hp : p ∈ P) : low p ∩ P = {p} := by
    ext z
    simp only [low,mem_inter,mem_insert,mem_singleton]
    grind
  have count (g : Fin n → Finset (Fin n)) (gg : ∀ p ∈ P, g p ∩ P = {p}) :
      (P.image g).card = 3 := by
    rw [card_image_of_injOn, f.fan.1]
    intro p hp q hq e
    apply singleton_inj.mp
    rw [← gg p hp,← gg q hq,e]
  have ta (p) (hp : p ∈ P) : high p ∩ A = A :=
    inter_eq_right.mpr (subset_insert _ _)
  have ba (p) (hp : p ∈ P) : low p ∩ A = {a} := by
    ext z
    have pa := disjoint_left.mp f.fan.2.1.symm hp
    simp only [low,mem_inter,mem_insert,mem_singleton]
    grind
  have ha' := f.ha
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
    have u := (f.heavy_trace hx h).1
    rcases mem_union.mp g with t|t
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp t
      have z := u.2 (by rw [top p hp]; exact singleton_nonempty _)
      rw [ta p hp] at z
      omega
    obtain ⟨p,hp,rfl⟩ := mem_image.mp t
    have z := u.1
    rw [ba p hp,card_singleton] at z
    omega
  have m := f.dims
  have k := f.hk
  have le : (T ∪ (P.image high ∪ P.image low)).card + 6*L.card ≤ L.card^2 + 7 := by
    apply bound (L := L) f.ok f.ih f.fan.1 (fun _ h => mem_insert_of_mem (mem_union_right _ h))
      (by omega) (by omega)
    rw [size]
    intro W hw
    rcases mem_union.mp hw with u|u
    · exact (f.heavy_trace hx u).2
    rcases mem_union.mp u with v|v
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp v
      have pa := disjoint_left.mp f.fan.2.1.symm hp
      have card : (high p).card = A.card + 1 := card_insert_of_notMem pa
      have sub : high p ⊆ L := insert_subset_iff.mpr
        ⟨mem_insert_of_mem (mem_union_right _ hp),fun _ h => mem_insert_of_mem (mem_union_left _ h)⟩
      rw [top p hp,card_singleton,card]
      exact ⟨le_rfl,by omega,le_rfl,high p,f.fan.2.2 p hp,inter_eq_left.mpr sub⟩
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

end SplitSharp
namespace SplitSharp
open Finset OP2807.Bridge SyncFan SplitTwoBlock

variable {n : ℕ} {S : Finset (Finset (Fin n))}
  {A P X Y : Finset (Fin n)} {d y : Fin n}

/-- A pair avoiding the common marker is complementary to a pair
containing it on the other block. -/
private lemma pairsOfStars (tags : P.card = 3) (hd : d ∉ P)
    (dy : Disjoint Y (insert d P)) (cx : X = (Y ∪ insert d P)ᶜ)
    (sx : ∀ p ∈ P, Side S (insert d (insert p X)))
    (sy : ∀ p ∈ P, Side S (insert d (insert p Y))) :
    ∀ a ∈ insert d P, ∀ b ∈ insert d P, a ≠ b →
      Side S (insert a (insert b X)) := by
  intro a ha b hb ab
  rcases mem_insert.mp ha with h | pa
  · subst a
    exact sx b ((mem_insert.mp hb).resolve_left ab.symm)
  rcases mem_insert.mp hb with h | pb
  · subst b
    rw [insert_comm]
    exact sx a pa
  obtain ⟨c,pc,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset (Fin n)).card < P.card by simp [ab,tags])
  simp only [mem_insert,mem_singleton,not_or] at out
  have ac := Ne.symm out.1
  have bc := Ne.symm out.2
  have ad := ne_of_mem_of_not_mem pa hd
  have bd := ne_of_mem_of_not_mem pb hd
  have pp : P = {a,b,c} := by
    have sub : ({a,b,c} : Finset (Fin n)) ⊆ P :=
      insert_subset_iff.mpr ⟨pa,insert_subset_iff.mpr ⟨pb,singleton_subset_iff.mpr pc⟩⟩
    exact (eq_of_subset_of_card_le sub (by simp [tags,ab,ac,bc])).symm
  have eq : insert a (insert b X) = (insert d (insert c Y))ᶜ := by
    rw [cx]
    ext z
    have zy : z ∈ Y → z ∉ insert d P := fun hz => disjoint_left.mp dy hz
    simp only [pp,mem_insert,mem_singleton,mem_union,mem_compl] at zy ⊢
    grind
  rw [eq]
  exact (sy c pc).flip

lemma block (fan : Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (ha : 4 ≤ A.card) (hk : 3 ≤ (A ∪ P)ᶜ.card)
    (per : ∀ V : Finset (Fin n), V.card ≤ 2 → Side S V)
    (root : ∀ V ∈ S, y ∉ V) (rich : ∀ i ∈ (A ∪ P)ᶜ, Rich S A P i)
    (ih : Smaller n) : S.card ≤ (3*n^2-11*n+16)/2 := by
  let X := (A ∪ P)ᶜ
  have ne : X.Nonempty := card_pos.mp (show 0 < (A ∪ P)ᶜ.card by omega)
  obtain ⟨d,hd,all⟩ := two_weakly_compatible_fan_marker_synchronization
    fan ok ha (Subset.refl X) ne rich
  let Y := A.erase d
  let H := insert d P
  have dp := disjoint_left.mp fan.2.1 hd
  have sz : 3 ≤ Y.card := by
    dsimp only [Y]
    rw [card_erase_of_mem hd]
    omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < Y.card by omega)
  have sx : ∀ p ∈ P, Side S (insert d (insert p X)) := by
    intro p hp
    obtain ⟨U,u,up,ua,xu⟩ := all p hp
    have eq : U = insert d (insert p X) := by
      ext i
      have ep : i ∈ U ∧ i ∈ P ↔ i = p := by rw [← mem_inter,up,mem_singleton]
      have ea : i ∈ U ∧ i ∈ A ↔ i = d := by rw [← mem_inter,ua,mem_singleton]
      have ex : i ∈ X → i ∈ U := fun h => xu h
      simp only [X,mem_compl,mem_union,mem_insert] at ex ⊢
      tauto
    rwa [← eq]
  have sy : ∀ p ∈ P, Side S (insert d (insert p Y)) := by
    intro p hp
    rw [insert_comm,show insert d Y = A from insert_erase hd]
    exact fan.2.2 p hp
  have xy : Disjoint X Y := by
    refine disjoint_left.mpr fun i ix iy => ?_
    exact mem_compl.mp ix (mem_union_left _ (mem_erase.mp iy).2)
  have xh : Disjoint X H := by
    refine disjoint_left.mpr fun i ix im => mem_compl.mp ix ?_
    rcases mem_insert.mp im with h | h
    · exact mem_union_left _ (h.symm ▸ hd)
    exact mem_union_right _ h
  have yh : Disjoint Y H := by
    refine disjoint_left.mpr fun i iy im => ?_
    obtain ⟨id',ia⟩ := mem_erase.mp iy
    exact disjoint_left.mp fan.2.1 ia ((mem_insert.mp im).resolve_left id')
  have cover : X ∪ Y ∪ H = univ := by
    ext i
    simp only [X,Y,H,mem_univ,mem_union,mem_compl,mem_insert,mem_erase]
    tauto
  have cx : X = (Y ∪ H)ᶜ := by
    ext i
    simp only [X,Y,H,mem_compl,mem_union,mem_insert,mem_erase]
    grind
  have cy : Y = (X ∪ H)ᶜ := by
    ext i
    simp only [X,Y,H,mem_compl,mem_union,mem_insert,mem_erase]
    grind
  have px := pairsOfStars fan.1 dp yh cx sx sy
  have py := pairsOfStars fan.1 dp xh cy sy sx
  have tags : H.card = 4 := by
    dsimp only [H]
    rw [card_insert_of_notMem dp,fan.1]
  let T := S.image (SplitTwoBlock.norm z)
  have eq : Same S T := same_norm S z
  have f : Frame T X Y H z := by
    refine ⟨?_,?_,fun V h => (eq V).mp (per V h),xy,xh,yh,cover,tags,hk,sz,hz,
      fun a u b v h => (eq _).mp (px a u b v h),
      fun a u b v h => (eq _).mp (py a u b v h)⟩
    · rintro ⟨p,r,B,pr,pb,rb,k,w⟩
      apply ok
      refine ⟨p,r,B,pr,pb,rb,k,?_⟩
      intro a h
      obtain ⟨V,hV,e,t⟩ := w a h
      rcases (eq V).mpr (Or.inl hV) with g | g
      · exact ⟨V,g,e,t⟩
      refine ⟨Vᶜ,g,by simpa only [mem_compl,not_iff_not] using e,?_⟩
      intro b hb
      simpa only [mem_compl,not_iff_not] using t b hb
    · intro V hV
      obtain ⟨U,_,rfl⟩ := mem_image.mp hV
      by_cases h : z ∈ U <;> simp [SplitTwoBlock.norm,h]
  have sub : S ⊆ T.image (SplitTwoBlock.norm y) := by
    intro V hV
    have hy := root V hV
    rcases (eq V).mp (Or.inl hV) with g | g
    · exact mem_image.mpr ⟨V,g,by rw [SplitTwoBlock.norm,if_neg hy]⟩
    exact mem_image.mpr ⟨Vᶜ,g,by rw [SplitTwoBlock.norm,if_pos (mem_compl.mpr hy),compl_compl]⟩
  exact ((card_le_card sub).trans card_image_le).trans
    (two_weakly_compatible_two_block_upper_bound f ih)

end SplitSharp
namespace SplitSharp
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitPuncture
variable {n : ℕ} {S T : Finset (Finset (Fin n))} {i j p q a x y : Fin n}
  {A P D U V W B C X : Finset (Fin n)}

lemma Setup.middle (f : Setup S A P) (hi : i ∈ (A ∪ P)ᶜ) (poor : ¬ Rich S A P i) :
    (rows S P).card + 6*n ≤ n^2 + 7 := by
  classical
  let X := (A ∪ P)ᶜ
  have hk : 3 ≤ X.card := f.hk
  have ix : i ∈ X := hi
  have em : 1 ≤ (X.erase i).card := by rw [card_erase_of_mem ix]; omega
  obtain ⟨x,hx⟩ := card_pos.mp em
  obtain ⟨xi,xin⟩ := mem_erase.mp hx
  have m : i ∈ X.erase x := mem_erase.mpr ⟨xi.symm,hi⟩
  have t := f.spend hi poor ((erase_subset i (X.erase x)).trans (erase_subset x X)) (notMem_erase _ _)
  rw [insert_erase m,card_erase_of_mem m,card_erase_of_mem xin,
    show X.card - 1 - 1 + 1 = X.card - 1 by omega] at t
  have v := f.thick_bound xin
  have w := f.thin_bound
  have z : (thick S A P).card + (thin S A P).card = (rows S P).card :=
    card_filter_add_card_filter_not (s := rows S P) (Heavy A P)
  have ha := f.ha
  have k : X.card^2 + 4*X.card + 2 + A.card^2 + 2*A.card + (X.card-1)*(2*(A.card-2))
      + 6*n = n^2 + 15 := by
    have nd : A.card + X.card + 3 = n := f.dims
    obtain ⟨a,h⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨b,g⟩ := Nat.exists_eq_add_of_le hk
    simp only [← nd]
    rw [g,h,show 3+b-1 = 2+b by omega,show 4+a-2 = 2+a by omega]
    ring
  change (thin S A P).card ≤ X.card^2 + 4*X.card + 2 at w
  change (proj (thick S A P) (X.erase x)).card + 7 ≤ _ at v
  omega

lemma rooted (hn : 8 ≤ n) (root : ∀ V ∈ S, (⟨0,by omega⟩ : Fin n) ∉ V)
    (hp : P.card = 3) (m : (rows S P).card + 6*n ≤ n^2 + 7) :
    S.card ≤ (3*n^2-11*n+16)/2 := by
  let z : Fin n := ⟨0,by omega⟩
  let R := ((univ : Finset (Fin n)).erase z).powerset.filter
    fun B => B.card ≤ 2 ∨ n - 2 ≤ B.card
  have sub : S ⊆ (rows S P).image (SplitTwoBlock.norm z) ∪ R := by
    intro V hv
    have zv : z ∉ V := root _ hv
    by_cases t : V.card ≤ 2 ∨ n-2 ≤ V.card
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_powerset.mpr
        (fun _ h => mem_erase.mpr ⟨ne_of_mem_of_not_mem h zv,mem_univ _⟩),t⟩)
    have a : 3 ≤ V.card := by omega
    have b : V.card + 3 ≤ n := by omega
    apply mem_union_left
    by_cases d : (V ∩ P).card ≤ 1
    · exact mem_image.mpr ⟨V,mem_rows.mpr ⟨.inl hv,d,a,b⟩,by rw [SplitTwoBlock.norm,if_neg zv]⟩
    have e : (Vᶜ ∩ P).card ≤ 1 := by
      have k := card_sdiff_add_card_inter P V
      rw [sdiff_eq_inter_compl,inter_comm P Vᶜ,inter_comm P V,hp] at k
      omega
    have l := card_compl_add_card V
    rw [Fintype.card_fin] at l
    exact mem_image.mpr ⟨Vᶜ,mem_rows.mpr ⟨(show Side S V from .inl hv).flip,e,by omega,by omega⟩,
      by rw [SplitTwoBlock.norm,if_pos (mem_compl.mpr zv),compl_compl]⟩
  have upper := ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right card_image_le R.card)
  have rc : R.card = (n-1)*(n-2)/2 + 2*n := split_sides_peripheral_card n (by omega)
  have poly : (n - 1) * (n - 2) + 3*n = n^2 + 2 := by
    obtain ⟨k,ek⟩ := Nat.exists_eq_add_of_le hn
    rw [ek,show 8+k-1 = 7+k by omega,show 8+k-2 = 6+k by omega]
    ring
  omega

end SplitSharp

theorem two_weakly_compatible_sharp_fan_upper_bound {n : ℕ} (hn : 8 ≤ n)
    {S : Finset (Finset (Fin n))} {A P : Finset (Fin n)}
    (fan : OP2807.Bridge.Fan S A P) (ok : split_sides_two_weakly_compatible S)
    (ha : 4 ≤ A.card) (hk : 3 ≤ (A ∪ P)ᶜ.card)
    (per : ∀ V : Finset (Fin n), V.card ≤ 2 → OP2807.Bridge.Side S V)
    (root : ∀ V ∈ S, (⟨0, by omega⟩ : Fin n) ∉ V)
    (sharp : ∀ i ∈ (A ∪ P)ᶜ, SplitSharp.Sharp S A P i)
    (ih : SplitTwoBlock.Smaller n) : S.card ≤ (3*n^2-11*n+16)/2 := by
  have f : SplitSharp.Setup S A P := ⟨fan,ok,ha,hk,sharp,ih⟩
  by_cases all : ∀ i ∈ (A ∪ P)ᶜ, SyncFan.Rich S A P i
  · exact SplitSharp.block fan ok ha hk per root all ih
  push Not at all
  obtain ⟨i,hi,miss⟩ := all
  exact SplitSharp.rooted hn root fan.1 (f.middle hi miss)
