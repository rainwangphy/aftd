import AFTD.Prelude
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSharpFanUpperBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTwoBlockUpperBound
import AFTD.Kb.Tcs.SplitSidesProjectionLossAndSquares
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible

/-!
# two_weakly_compatible_fan_projection_inequality

Topic: combinatorics   Node: c1edbcb97b70

Provenance: helper lemma. OP-3554. Extends the projected triangle count using the fan method of AFTD OP-2807 and the split obstruction in arXiv:2612.01710 section 2. See the two-point projection in campaign IN-3552.

Let S be a 2-weakly compatible split system on n labels containing A plus each tag as sides. A has m ≥ 4 elements, the set P of three tags is disjoint from A, and k ≥ 3 residual labels form the rest. Keep any pair K in A. Represent a split by its side with at most one tag. A row is such a side with at least three labels on both sides. A thick row uses at least two points of A and, if tagged, misses at least one point of A. The other rows are thin. For a residual i let r_i be the number of pairs differing only in i among thick rows after forgetting all other residuals, duplicates merged. In each pair take the member without i and restrict it to K and the tags. Count once each resulting set containing one tag and one point of K for which adding i gives no trace of a thin row after the same deletions keeping i, K and the tags. Denote this count by c_i. Assume the proposed upper bound on orders from eight through n−1. Write M for the number of rows, T for the number of thin rows, L for the number of distinct thin traces retaining at least three labels on both sides after deleting A outside K, and u for the number of distinct thick traces on A and the tags. Then M + L + ∑ c_i ≤ T + u + k² + 4k + 2 + ∑ r_i. In particular if T + u + ∑ r_i + 4 ≤ m² + 2k(m−2) + L + ∑ c_i then M ≤ n² − 6n + 7.
-/

set_option maxHeartbeats 2400000
namespace SplitAccount
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture
variable {n : ℕ} {S T : Finset (Finset (Fin n))} {i j p q a x y : Fin n}
  {A P K D U V W B C X : Finset (Fin n)}

structure Data (S : Finset (Finset (Fin n))) (A P K : Finset (Fin n)) : Prop where
  fan : Fan S A P
  ok : split_sides_two_weakly_compatible S
  ha : 4 ≤ A.card
  hk : 3 ≤ (A ∪ P)ᶜ.card
  ka : K ⊆ A
  sz : K.card = 2

noncomputable def kept (S : Finset (Finset (Fin n))) (A P K : Finset (Fin n)) :=
  (proj (thin S A P) (A \ K)).filter fun W =>
    3 ≤ W.card ∧ W.card+3 ≤ (A \ K)ᶜ.card

noncomputable def base (S : Finset (Finset (Fin n))) (A P K : Finset (Fin n)) :=
  proj (thin S A P) (A \ K) ∪ (P ×ˢ K).image (fun z => ({z.1,z.2} : Finset (Fin n)))

noncomputable def wide (S : Finset (Finset (Fin n))) (A P K : Finset (Fin n)) :=
  base S A P K ∪ ((proj (thick S A P) (A \ K)).filter fun W =>
    (W ∩ P).card = 1 ∧ (W ∩ K).card = 1)

noncomputable def lastFace (S : Finset (Finset (Fin n))) (A P : Finset (Fin n)) (i : Fin n) :=
  face (proj (thick S A P) ((A ∪ P)ᶜ.erase i)) i

noncomputable def credit (S : Finset (Finset (Fin n))) (A P K : Finset (Fin n)) (i : Fin n) :=
  ((lastFace S A P i).image (fun W => W \ (A \ K))).filter fun B =>
    (B ∩ P).card = 1 ∧ (B ∩ K).card = 1 ∧
    insert i B ∉ proj (base S A P K) ((A ∪ P)ᶜ.erase i)

end SplitAccount
namespace SplitAccount
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture
variable {n : ℕ} {X : Finset (Fin n)}

lemma telescope {F U V : Finset (Finset (Fin n))} {r s : Fin n → ℕ}
    (cost : ∀ i ∈ X, ∀ D ⊆ X, i ∉ D →
      (face (proj F D) i).card + (face (proj V D) i).card + s i ≤
        (face (proj U D) i).card + r i)
    (le : V ⊆ U) :
    F.card + V.card + (∑ i ∈ X, s i) ≤ (proj F X).card + U.card + ∑ i ∈ X, r i := by
  have partial_bound (D : Finset (Fin n)) (sub : D ⊆ X) :
      F.card + V.card + (∑ i ∈ D, s i) + (proj U D).card ≤
        (proj F D).card + U.card + (∑ i ∈ D, r i) + (proj V D).card := by
    induction D using Finset.induction_on with
    | empty => simp [proj] <;> omega
    | @insert i D hi ih =>
      have ix := sub (mem_insert_self i D)
      have dx : D ⊆ X := fun z hz => sub (mem_insert_of_mem hz)
      have prev := ih dx
      have limit := cost i ix D dx hi
      have pf := SplitPuncture.partition (proj F D) i
      have pu := SplitPuncture.partition (proj U D) i
      have pv := SplitPuncture.partition (proj V D) i
      rw [SplitTwoBlock.Spread.step] at pf pu pv
      rw [sum_insert hi, sum_insert hi]
      omega
  have total := partial_bound X (Subset.refl X)
  have last : (proj V X).card ≤ (proj U X).card :=
    card_le_card (SplitTwoBlock.proj_subset le)
  omega

end SplitAccount
namespace SplitAccount
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture
variable {n : ℕ} {S T : Finset (Finset (Fin n))} {i j p q a x y : Fin n}
  {A P K D U V W B C X : Finset (Fin n)}

/-- Compare an upper lift over B with a lower lift over C. The two
common outside points force nesting, and i determines its direction. -/
private lemma faceSubset (f : Data S A P K) (hi : i ∈ (A ∪ P)ᶜ) (id' : i ∉ D)
    (sub : D ⊆ (A ∪ P)ᶜ) (hb : B ∈ face (proj (thick S A P) D) i)
    (hc : C ∈ face (proj (thick S A P) D) i)
    (ea : B ∩ A = C ∩ A) (ep : B ∩ P = C ∩ P) : C ⊆ B := by
  obtain ⟨_,_,u⟩ := mem_face.mp hb
  obtain ⟨v,ic,_⟩ := mem_face.mp hc
  obtain ⟨U,hu,eu⟩ := mem_image.mp u
  obtain ⟨V,hv,ev⟩ := mem_image.mp v
  change U \ D = insert i B at eu
  change V \ D = C at ev
  obtain ⟨⟨su,pt,_⟩,lo,_⟩ := mem_thick.mp hu
  have sameA : U ∩ A = V ∩ A :=
    (SplitSharp.trace sub eu).1.trans ((ins hi B).1.trans
      (ea.trans (SplitSharp.trace sub ev).1.symm))
  have sameP : U ∩ P = V ∩ P :=
    (SplitSharp.trace sub eu).2.trans ((ins hi B).2.trans
      (ep.trans (SplitSharp.trace sub ev).2.symm))
  have miss : 1 < (P \ U).card := by
    have h := card_sdiff_add_card_inter P U
    rw [inter_comm,f.fan.1] at h
    omega
  obtain ⟨a,au,b,bu,ab⟩ := one_lt_card.mp lo
  have av : a ∈ V := (mem_inter.mp (show a ∈ V ∩ A by rw [← sameA]; exact au)).1
  have bv : b ∈ V := (mem_inter.mp (show b ∈ V ∩ A by rw [← sameA]; exact bu)).1
  have iu := (Spread.lift_mem eu id').mpr (mem_insert_self i B)
  have iv := mt (Spread.lift_mem ev id').mp ic
  have ia : i ∈ Aᶜ := mem_compl.mpr fun h => mem_compl.mp hi (mem_union_left _ h)
  rcases f.fan.chain f.ok su (mem_thick.mp hv).1.1 sameP miss au av bu bv ab with s|s
  · exact (iv (mem_inter.mp (s (mem_inter.mpr ⟨iu,ia⟩))).1).elim
  intro j jc
  by_cases ja : j ∈ A
  · exact (mem_inter.mp (show j ∈ B ∩ A by rw [ea]; exact mem_inter.mpr ⟨jc,ja⟩)).1
  have jd : j ∉ D := (mem_sdiff.mp (show j ∈ V \ D by rw [ev]; exact jc)).2
  have jv := (Spread.lift_mem ev jd).mpr jc
  have ju := (mem_inter.mp (s (mem_inter.mpr ⟨jv,mem_compl.mpr ja⟩))).1
  exact (mem_insert.mp ((Spread.lift_mem eu jd).mp ju)).resolve_left
    (ne_of_mem_of_not_mem jc ic)

lemma Data.inj (f : Data S A P K) (hi : i ∈ (A ∪ P)ᶜ) (id' : i ∉ D)
    (sub : D ⊆ (A ∪ P)ᶜ) :
    Set.InjOn (fun B : Finset (Fin n) => B \ ((A ∪ P)ᶜ.erase i))
      (↑(face (proj (thick S A P) D) i) : Set (Finset (Fin n))) := by
  intro B hb C hc e
  change B \ ((A ∪ P)ᶜ.erase i) = C \ ((A ∪ P)ᶜ.erase i) at e
  have b := SplitSharp.trace (erase_subset i (A ∪ P)ᶜ) e
  have c := SplitSharp.trace (V := C) (erase_subset i (A ∪ P)ᶜ) rfl
  have ea := b.1.trans c.1.symm
  have ep := b.2.trans c.2.symm
  exact Subset.antisymm (faceSubset f hi id' sub hc hb ea.symm ep.symm)
    (faceSubset f hi id' sub hb hc ea ep)

end SplitAccount
namespace SplitAccount
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture
variable {n : ℕ} {S T : Finset (Finset (Fin n))} {i j p q a x y : Fin n}
  {A P K D U V W B C X : Finset (Fin n)}

lemma flip (W A D : Finset (Fin n)) : (W \ A) \ D = (W \ D) \ A := by
  ext z
  simp only [mem_sdiff]
  tauto

lemma Data.pull (f : Data S A P K) (sub : D ⊆ (A ∪ P)ᶜ.erase i)
    (hb : B ∈ proj (thick S A P) D)
    (tag : (((B \ (A \ K)) \ ((A ∪ P)ᶜ.erase i)) ∩ P).card = 1)
    (one : (((B \ (A \ K)) \ ((A ∪ P)ᶜ.erase i)) ∩ K).card = 1) :
    B \ (A \ K) ∈ proj (wide S A P K) D := by
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hb
  rw [flip U D,Spread.more _ sub] at tag one
  have t := SplitSharp.trace (erase_subset i (A ∪ P)ᶜ) (V := U \ (A \ K)) rfl
  rw [← t.2] at tag
  have eq : (U \ (A \ K)) ∩ K = ((U \ (A \ K)) \ ((A ∪ P)ᶜ.erase i)) ∩ K := by
    have h := congrArg (fun V => V ∩ K) t.1
    simpa only [inter_assoc,inter_eq_right.mpr f.ka] using h
  rw [← eq] at one
  exact mem_image.mpr ⟨U \ (A \ K),mem_union_right _
    (mem_filter.mpr ⟨mem_image_of_mem _ hu,tag,one⟩),flip _ _ _⟩

lemma Data.pay (f : Data S A P K) (hi : i ∈ (A ∪ P)ᶜ)
    (id' : i ∉ D) (sub : D ⊆ (A ∪ P)ᶜ)
    (hb : B ∈ face (proj (thick S A P) D) i)
    (e : (B \ ((A ∪ P)ᶜ.erase i)) \ (A \ K) = W)
    (cw : W ∈ credit S A P K i) :
    (B \ (A \ K)) ∈ face (proj (wide S A P K) D) i \ face (proj (base S A P K) D) i := by
  obtain ⟨low,miss,high⟩ := mem_face.mp hb
  obtain ⟨_,p,k,bad⟩ := mem_filter.mp cw
  have sd : D ⊆ (A ∪ P)ᶜ.erase i := fun _ h =>
    mem_erase.mpr ⟨ne_of_mem_of_not_mem h id',sub h⟩
  have ia : i ∉ A \ K := fun h =>
    mem_compl.mp hi (mem_union_left _ (mem_sdiff.mp h).1)
  rw [flip] at e
  have u : ((insert i B) \ (A \ K)) \ ((A ∪ P)ᶜ.erase i) = insert i W := by
    rw [insert_sdiff_of_notMem _ ia,insert_sdiff_of_notMem _ (notMem_erase _ _),e]
  refine mem_sdiff.mpr ⟨mem_face.mpr ⟨f.pull sd low (by rwa [e]) (by rwa [e]),
    fun h => miss (mem_sdiff.mp h).1,?_⟩,?_⟩
  · rw [← insert_sdiff_of_notMem _ ia]
    have ik : i ∉ K := fun h => mem_compl.mp hi (mem_union_left _ (f.ka h))
    apply f.pull sd high
    · rwa [u,(SplitSharp.ins hi W).2]
    rw [u]
    have eq : insert i W ∩ K = W ∩ K := by
      ext z
      simp only [mem_inter,mem_insert]
      grind
    rwa [eq]
  intro h
  have more := Spread.project_face sub id' h
  rw [e] at more
  exact bad (mem_face.mp more).2.2

lemma Data.cost (f : Data S A P K) (hi : i ∈ (A ∪ P)ᶜ)
    (sub : D ⊆ (A ∪ P)ᶜ) (id' : i ∉ D) :
    (face (proj (thick S A P) D) i).card +
    (face (proj (base S A P K) D) i).card + (credit S A P K i).card ≤
    (face (proj (wide S A P K) D) i).card + (lastFace S A P i).card := by
  let Z := (A ∪ P)ᶜ.erase i
  let F := face (proj (thick S A P) D) i
  let L := lastFace S A P i
  let U := face (proj (wide S A P K) D) i
  let V := face (proj (base S A P K) D) i
  let R := F.image (fun W => W \ Z)
  have size : R.card = F.card := card_image_of_injOn (f.inj hi id' sub)
  have rl : R ⊆ L := by
    intro B hb
    obtain ⟨W,hw,rfl⟩ := mem_image.mp hb
    exact Spread.project_face sub id' hw
  have vu : V ⊆ U := by
    have h : proj (base S A P K) D ⊆ proj (wide S A P K) D :=
      proj_subset subset_union_left
    intro B hb
    obtain ⟨l,m,u⟩ := mem_face.mp hb
    exact mem_face.mpr ⟨h l,m,h u⟩
  have inc : credit S A P K i ⊆ ((L \ R).image (fun B => B \ (A \ K))) ∪
      ((U \ V).image (fun B => B \ Z)) := by
    intro W cw
    obtain ⟨B,hb,e⟩ := mem_image.mp (mem_filter.mp cw).1
    by_cases h : B ∈ R
    · obtain ⟨C,hc,rfl⟩ := mem_image.mp h
      refine mem_union_right _ (mem_image.mpr ⟨_,f.pay hi id' sub hc e cw,?_⟩)
      exact (flip C (A \ K) Z).trans e
    exact mem_union_left _ (mem_image.mpr ⟨B,mem_sdiff.mpr ⟨hb,h⟩,e⟩)
  have h : (credit S A P K i).card ≤ (L \ R).card + (U \ V).card :=
    ((card_le_card inc).trans (card_union_le _ _)).trans (Nat.add_le_add card_image_le card_image_le)
  rw [card_sdiff_of_subset rl,card_sdiff_of_subset vu] at h
  have a := card_le_card rl
  have b := card_le_card vu
  change F.card + V.card + _ ≤ U.card + L.card
  omega

end SplitAccount
namespace SplitAccount
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture
variable {n : ℕ} {S T : Finset (Finset (Fin n))} {i j p q a x y : Fin n}
  {A P K D U V W B C X : Finset (Fin n)}

/-- A new mixed trace outside the base is nonperipheral on the smaller ground set. -/
lemma Data.bound (f : Data S A P K) (ih : Smaller n) :
    (kept S A P K).card + (wide S A P K).card ≤
      (base S A P K).card + (A ∪ P)ᶜ.card^2 + 4*(A ∪ P)ᶜ.card + 2 := by
  classical
  let L := (A \ K)ᶜ
  let R := (A ∪ P)ᶜ
  let E := wide S A P K \ base S A P K
  have dim : L.card = R.card + 5 := by
    have h := card_compl_add_card (A ∪ P)
    rw [card_union_of_disjoint f.fan.2.1,f.fan.1,Fintype.card_fin] at h
    have a := f.ha
    unfold L R
    rw [card_compl,Fintype.card_fin,card_sdiff_of_subset f.ka,f.sz]
    omega
  have pl : P ⊆ L := by
    intro z hz
    exact mem_compl.mpr (fun w => disjoint_left.mp f.fan.2.1 (mem_sdiff.mp w).1 hz)
  have big : 8 ≤ L.card := by
    rw [dim]
    have h : 3 ≤ R.card := f.hk
    omega
  have small : L.card < n := by
    unfold L
    rw [card_compl,Fintype.card_fin,card_sdiff_of_subset f.ka,f.sz]
    have a := f.ha
    have h : A.card ≤ n := by simpa using card_le_card (subset_univ A)
    omega
  have realRows : ∀ W ∈ kept S A P K ∪ E, (W ∩ P).card ≤ 1 ∧
      3 ≤ W.card ∧ W.card + 3 ≤ L.card ∧ ∃ V, Side S V ∧ V ∩ L = W := by
    intro W hw
    rcases mem_union.mp hw with hk|he
    · obtain ⟨ht,lo,hi⟩ := mem_filter.mp hk
      obtain ⟨V,hv,eq⟩ := mem_image.mp ht
      have row := (mem_thin.mp hv).1
      have sub : W ∩ P ⊆ V ∩ P := by
        rw [← eq]
        exact inter_subset_inter_right sdiff_subset
      refine ⟨(card_le_card sub).trans row.2.1,lo,hi,V,row.1,?_⟩
      unfold L
      rwa [← sdiff_eq_inter_compl]
    obtain ⟨hw,absent⟩ := mem_sdiff.mp he
    rcases mem_union.mp hw with hb|extra
    · exact (absent hb).elim
    obtain ⟨ht,wp,wk⟩ := mem_filter.mp extra
    obtain ⟨V,hv,eq⟩ := mem_image.mp ht
    have low : 3 ≤ W.card := by
      obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (W ∩ P).card by omega)
      obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (W ∩ K).card by omega)
      obtain ⟨pw,pp⟩ := mem_inter.mp hp
      obtain ⟨aw,ak⟩ := mem_inter.mp ha
      have pa : p ≠ a := ne_of_mem_of_not_mem pp
        (disjoint_left.mp f.fan.2.1 (f.ka ak))
      have sub : ({p,a} : Finset (Fin n)) ⊆ W := by
        intro u hu
        rcases mem_insert.mp hu with e|h
        · exact e.symm ▸ pw
        · exact (mem_singleton.mp h).symm ▸ aw
      have two : ({p,a} : Finset (Fin n)).card = 2 := by simp [pa]
      by_contra! bad
      have same : ({p,a} : Finset (Fin n)) = W :=
        eq_of_subset_of_card_le sub (by omega)
      apply absent
      exact mem_union_right _ (mem_image.mpr ⟨(p,a),mem_product.mpr ⟨pp,ak⟩,same⟩)
    have sub : W ⊆ R ∪ ((W ∩ P) ∪ (W ∩ K)) := by
      intro z hz
      by_cases h : z ∈ A ∪ P
      · apply mem_union_right
        rcases mem_union.mp h with za|zp
        · have out : z ∉ A \ K := (mem_sdiff.mp (eq.symm ▸ hz : z ∈ V \ (A \ K))).2
          have zk : z ∈ K := by
            by_contra no
            exact out (mem_sdiff.mpr ⟨za,no⟩)
          exact mem_union_right _ (mem_inter.mpr ⟨hz,zk⟩)
        · exact mem_union_left _ (mem_inter.mpr ⟨hz,zp⟩)
      exact mem_union_left _ (mem_compl.mpr h)
    have high : W.card + 3 ≤ L.card := by
      have outer := (card_le_card sub).trans (card_union_le _ _)
      have inner := card_union_le (W ∩ P) (W ∩ K)
      omega
    refine ⟨wp.le,low,high,V,(mem_thick.mp hv).1.1,?_⟩
    unfold L
    rwa [← sdiff_eq_inter_compl]
  have dis : Disjoint (kept S A P K) E := by
    refine disjoint_left.mpr ?_
    intro W hw he
    exact (mem_sdiff.mp he).2 (mem_union_left _ (mem_filter.mp hw).1)
  have sub : base S A P K ⊆ wide S A P K :=
    fun _ hb => mem_union_left _ hb
  have h := SplitSharp.bound f.ok ih f.fan.1 pl big small realRows
  rw [card_union_of_disjoint dis,dim] at h
  have count : E.card = (wide S A P K).card - (base S A P K).card :=
    card_sdiff_of_subset sub
  have sq : (R.card + 5)^2 = R.card^2 + 10*R.card + 25 := by ring
  change (kept S A P K).card + (wide S A P K).card ≤
    (base S A P K).card + R.card^2 + 4*R.card + 2
  omega

end SplitAccount
namespace SplitAccount
open Finset OP2807.Bridge SyncFan SplitMarkers SplitTwoBlock SplitSharp SplitPuncture
variable {n : ℕ} {S T : Finset (Finset (Fin n))} {i j p q a x y : Fin n}
  {A P K D U V W B C X : Finset (Fin n)}

lemma Data.compare (f : Data S A P K) (ih : Smaller n) :
    (rows S P).card + (kept S A P K).card +
      (∑ i ∈ (A ∪ P)ᶜ, (credit S A P K i).card) ≤
      (thin S A P).card + (proj (thick S A P) (A ∪ P)ᶜ).card +
      (A ∪ P)ᶜ.card^2 + 4*(A ∪ P)ᶜ.card + 2 +
      ∑ i ∈ (A ∪ P)ᶜ, (lastFace S A P i).card := by
  classical
  have t := telescope (X := (A ∪ P)ᶜ) (F := thick S A P) (U := wide S A P K)
    (V := base S A P K) (r := fun i => (lastFace S A P i).card)
    (s := fun i => (credit S A P K i).card)
    (fun _ h _ sub id' => f.cost h sub id') subset_union_left
  have b := f.bound ih
  have z : (thick S A P).card + (thin S A P).card = (rows S P).card :=
    card_filter_add_card_filter_not (s := rows S P) (Heavy A P)
  omega

def Balanced (S : Finset (Finset (Fin n))) (A P K : Finset (Fin n)) : Prop :=
  (thin S A P).card + (proj (thick S A P) (A ∪ P)ᶜ).card +
    (∑ i ∈ (A ∪ P)ᶜ, (lastFace S A P i).card) + 4 ≤
    A.card^2 + 2*(A ∪ P)ᶜ.card*(A.card-2) + (kept S A P K).card +
    (∑ i ∈ (A ∪ P)ᶜ, (credit S A P K i).card)

lemma Data.upper (f : Data S A P K) (ih : Smaller n) (b : Balanced S A P K) :
    (rows S P).card + 6*n ≤ n^2 + 7 := by
  have t := f.compare ih
  have m := card_compl_add_card (A ∪ P)
  rw [card_union_of_disjoint f.fan.2.1,f.fan.1,Fintype.card_fin] at m
  have eq : A.card^2 + 2*(A ∪ P)ᶜ.card*(A.card-2) +
      (A ∪ P)ᶜ.card^2 + 4*(A ∪ P)ᶜ.card + 6*n = n^2 + 9 := by
    obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le f.ha
    simp only [← m]
    rw [h,show 4+k-2 = 2+k by omega]
    ring
  unfold Balanced at b
  omega

end SplitAccount

open SplitSharp SplitAccount SplitTwoBlock

theorem two_weakly_compatible_fan_projection_inequality {n : ℕ}
    {S : Finset (Finset (Fin n))} {A P K : Finset (Fin n)}
    (f : SplitAccount.Data S A P K) (ih : SplitTwoBlock.Smaller n) :
    ((SplitSharp.rows S P).card + (SplitAccount.kept S A P K).card +
      (∑ i ∈ (A ∪ P)ᶜ, (SplitAccount.credit S A P K i).card) ≤
      (SplitSharp.thin S A P).card + (SplitTwoBlock.proj (SplitSharp.thick S A P) (A ∪ P)ᶜ).card +
      (A ∪ P)ᶜ.card^2 + 4*(A ∪ P)ᶜ.card + 2 +
      ∑ i ∈ (A ∪ P)ᶜ, (SplitAccount.lastFace S A P i).card) ∧
    (SplitAccount.Balanced S A P K → (SplitSharp.rows S P).card + 6*n ≤ n^2 + 7) := by
  exact ⟨f.compare ih,f.upper ih⟩
