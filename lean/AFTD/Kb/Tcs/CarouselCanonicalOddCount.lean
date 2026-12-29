import AFTD.Prelude
import AFTD.Kb.Tcs.CarouselCanonicalEvenStep
import AFTD.Kb.Tcs.CarouselShadowRatio
import AFTD.Kb.Tcs.Op3412BinomialSupportCount
import AFTD.Kb.Tcs.Op3412ExactMaximum
import AFTD.Kb.Tcs.CarouselStandardCount
import AFTD.Kb.Tcs.CarouselPoolStandard
import AFTD.Kb.Tcs.CarouselSupportEquality
import AFTD.Kb.Tcs.AlternatingTransitiveCount
import AFTD.Kb.Tcs.Op3412CountViaSupports
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Op3412SkewSupportPartition
import AFTD.Kb.Tcs.DigraphInducedCopyCount
import AFTD.Kb.Tcs.DigraphHasInducedCopy
import AFTD.Kb.Tcs.CanonicalCarouselTournament
import AFTD.Kb.Tcs.IsAlternatingTransitiveSet
import AFTD.Kb.Tcs.DigraphIsTournament
import AFTD.Kb.Tcs.CarouselExchangeJump
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# carousel_canonical_odd_count

Topic: combinatorics   Node: 8fecdde27453

Provenance: helper lemma. Step toward canonical_carousel_unique_maximizer, OP-4571. Conjecture 3 of arXiv:2103.07047.

The order n canonical carousel contains exactly the sharp two-binomial count of odd order m carousels for every odd m at least three.
-/

namespace Cr
open Finset
variable {V : Type} [DecidableEq V] {S : V → V → ℤ} {X U : Finset V}
  {a b c e u v z : V} {m n : ℕ} {f : V → ℕ}

theorem Std.of_enum (w : Fin m → V) (inj : Function.Injective w)
    (edge : ∀ i j : Fin m, i < j → S (w i) (w j) = alt i.val j.val) :
    Std S (univ.image w) := by
  classical
  let p (z : V) : ℕ := if h : ∃ i, w i = z then (Classical.choose h).val else 0
  have pv (i : Fin m) : p (w i) = i.val := by
    have h : ∃ j, w j = w i := ⟨i,rfl⟩
    unfold p
    rw [dif_pos h,inj (Classical.choose_spec h)]
  refine ⟨p,⟨⟨?_⟩,?_⟩⟩
  · rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    ext k
    rw [mem_range,mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      rw [pv]
      exact i.isLt
    intro l
    exact ⟨_,mem_image_of_mem w (mem_univ (⟨k,l⟩ : Fin m)),pv _⟩
  intro x hx y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  rw [pv,pv]
  exact edge i j

theorem alt_color {p : Fin m → Fin n}
    (h : ∀ (i : ℕ) (e : i + 1 < m),
      AltAttain.col n (p ⟨i, by omega⟩) ≠ AltAttain.col n (p ⟨i+1,e⟩))
    (i j : Fin m) (l : i ≤ j) :
    alt (p i).val (p j).val = alt i.val j.val := by
  have ind (r : ℕ) (le : i.val ≤ r) (lt : r < m) :
      alt (p i).val (p ⟨r,lt⟩).val = alt i.val r := by
    induction r, le using Nat.le_induction with
    | base => simp [alt]
    | succ k _ ih =>
      have hk : k < m := by omega
      have next : alt (p ⟨k,hk⟩).val (p ⟨k+1,lt⟩).val = -1 := by
        have ne := h k lt
        simp only [AltAttain.col,ne_eq,decide_eq_decide] at ne
        unfold alt
        split <;> omega
      rw [← alt_trans _ (p ⟨k,hk⟩).val _,next,ih hk,alt_pair,mul_neg_one]
  exact ind _ l j.isLt

theorem Std.lower (st : Std S U) (m : ℕ) (hm : 1 ≤ m) :
    B m U.card ≤ (copies S m U).card := by
  classical
  obtain ⟨f,r⟩ := st
  choose g hg using fun i : Fin U.card => r.toRank.atIdx i.val i.isLt
  have inj : Function.Injective g := by
    intro i j h
    exact Fin.ext ((hg i).2.symm.trans ((congrArg f h).trans (hg j).2))
  have l := AltAttain.lower U.card m hm
  unfold alternating_transitive_count at l
  refine le_trans l ?_
  refine card_le_card_of_injOn (fun X => X.image g) ?_ ?_
  · intro X hx
    obtain ⟨_,_,p,hp,img,inc,col⟩ := mem_filter.mp hx
    refine mem_copies.mpr ⟨?_,?_,?_⟩
    · intro x h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (hg i).1
    · rw [card_image_of_injective _ inj,← img,card_image_of_injective _ hp,
        card_univ,Fintype.card_fin]
    change Std S (X.image g)
    rw [← img,image_image]
    refine Std.of_enum _ (inj.comp hp) ?_
    intro i j ij
    have lt : (p i).val < (p j).val := inc i j ij
    simp only [Function.comp_apply]
    rw [r.edge _ (hg (p i)).1 _ (hg (p j)).1 (by rw [(hg _).2,(hg _).2]; exact lt),
      (hg _).2,(hg _).2]
    exact alt_color col i j ij.le
  intro X _ Y _ h
  exact (image_injective inj) h

theorem supports_bound {T : Digraph (Fin n)} (ht : digraph_is_tournament T)
    (F : Finset (Finset (Fin n))) (ho : Odd m) (hb : 1 ≤ m)
    (reg : ∀ X ∈ F, X.card = m ∧ Reg (signT T) X) : F.card ≤ B m n := by
  classical
  apply op3412_binomial_support_count hb T ht (fun _ => false)
  intro X hx
  obtain ⟨hc,r⟩ := reg X hx
  refine ⟨hc,false,?_⟩
  rw [AltGame.liftS,if_neg (Nat.not_even_iff_odd.mpr ho)]
  have hn : X.Nonempty := card_pos.mp (by omega)
  refine ⟨fun _ => 1,hn.image _,fun _ _ => one_pos,?_⟩
  intro i hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
  rw [sum_image (fun _ _ _ _ he => Option.some.inj he)]
  have eq (j : Fin n) :
      AltGame.sw T (fun _ => false) false (some v) (some j) = realS (signT T) v j := by
    by_cases e : v = j
    · subst j
      simp [AltGame.sw,realS,signT,ht.1]
    by_cases a : T.Adj j v <;>
      norm_num [AltGame.sw,AltGame.swColor,e,realS,signT,ht.2 v j e,a]
  simp_rw [eq]
  exact (r.ones (signT_skew ht) hn).2.2 v hv

theorem copies_le (hs : Skew S) (m : ℕ) (ho : Odd m) (hb : 3 ≤ m) (U : Finset V) :
    (copies S m U).card ≤ B m U.card := by
  classical
  let p : Fin U.card ≃ ↥U := (Fintype.equivFinOfCardEq (by simp : Fintype.card ↥U = U.card)).symm
  let g : Fin U.card → V := fun i => (p i).1
  have inj : Function.Injective g := fun _ _ e => p.injective (Subtype.ext e)
  let T : Digraph (Fin U.card) := ⟨fun i j => S (g i) (g j) = 1⟩
  have ht : digraph_is_tournament T := by
    refine ⟨fun i => ?_, fun i j ne => ?_⟩
    · change S (g i) (g i) ≠ 1
      rw [hs.diag]; decide
    change S (g i) (g j) = 1 ↔ S (g j) (g i) ≠ 1
    have := hs.unit (g i) (g j) (inj.ne ne)
    rw [hs.skew (g j) (g i)]
    omega
  have eq (i j : Fin U.card) : signT T i j = S (g i) (g j) := by
    by_cases e : i = j
    · subst j; rw [(signT_skew ht).diag,hs.diag]
    rcases hs.unit (g i) (g j) (inj.ne e) with l|l
    · exact ((signT_pos T i j).mpr l).trans l.symm
    rw [(signT_skew ht).skew i j,l]
    have t : T.Adj j i := by change S (g j) (g i) = 1; rw [hs.skew,l]; decide
    rw [(signT_pos T j i).mpr t]
  let pull (X : Finset V) := univ.filter fun i => g i ∈ X
  have back (X : Finset V) (hx : X ∈ copies S m U) : (pull X).image g = X := by
    ext x
    constructor
    · intro hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hi).2
    intro h
    let v : ↥U := ⟨x,(mem_copies.mp hx).1 h⟩
    have gv : g (p.symm v) = x := by simp [g,v]
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,by rw [gv]; exact h⟩,gv⟩
  have mono : Set.InjOn pull (copies S m U : Set (Finset V)) := by
    intro X hx Y hy h
    exact (back X hx).symm.trans ((congrArg (fun Z => Z.image g) h).trans (back Y hy))
  rw [← card_image_iff.mpr mono]
  apply supports_bound ht _ ho (by omega)
  intro Z hz
  obtain ⟨X,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨_,card,st⟩ := mem_copies.mp hx
  have r := st.reg hs (card.symm ▸ ho) (by omega)
  constructor
  · have := back X hx
    exact (card_image_of_injective (pull X) inj).symm.trans
      ((congrArg Finset.card this).trans card)
  intro i hi
  have t := r (g i) (mem_filter.mp hi).2
  unfold d at t ⊢
  rw [← back X hx,sum_image inj.injOn] at t
  simp_rw [eq]
  exact t

theorem Std.exact_count (st : Std S U) (hs : Skew S) (ho : Odd m) (hb : 3 ≤ m) :
    (copies S m U).card = B m U.card :=
  le_antisymm (copies_le hs m ho hb U) (st.lower m (by omega))

end Cr

theorem carousel_canonical_odd_count {m n : ℕ} (ho : Odd m) (hb : 3 ≤ m) :
    digraph_induced_copy_count (canonical_carousel_tournament m)
      (canonical_carousel_tournament n) = Cr.B m n := by
  have ht := Cr.tourn n
  have st : Cr.Std (Cr.signT (canonical_carousel_tournament n)) Finset.univ :=
    (Cr.std_whole ht).mpr ⟨Function.Embedding.refl _,fun _ _ => Iff.rfl⟩
  rw [carousel_standard_count ht,st.exact_count (Cr.signT_skew ht) ho hb,
    Finset.card_univ,Fintype.card_fin]
