import AFTD.Prelude
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_spread_orders_meet

Topic: combinatorics   Node: 836853ba563b

Provenance: helper lemma. IN-3772. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. Key new step to go from local concentration to sharp size, for the campaign after ulam_fixed_core. Both families can have arbitrarily low density.

Fix n=d+t. Let two nonempty families fix orders on A and B respectively, with t or more labels in their intersection and at most t+J labels on either side. Suppose every cross pair agrees on t labels and each particular extension by m more labels occurs on at most a fraction 1/w^m of its family. If w≥1024(d+(3J+2)^3), the fixed orders agree on at least t labels in the intersection.
-/

namespace USlice
open Finset UBound
open scoped Classical
variable {n w h : ℕ}

lemma single (B R : Pool n) (G : Fam n) (x : Fin n) (z : ℕ)
    (rb : R ⊆ B) (br : B.card ≤ R.card+h) (hp : 1 ≤ h) (fix : Uniform G B)
    (sp : Spread G B w) (xb : x ∉ B) :
    w*(G.filter fun b => Close (rk b R x) z (2*h)).card ≤ 8*h*G.card := by
  let F := G.filter fun b => Close (rk b R x) z (2*h)
  let O := Icc (z - 3*h) (z + 3*h)
  by_cases fn : F.Nonempty
  swap
  · change w*F.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp fn]
  have small : O.card ≤ 8*h := by unfold O; rw [Nat.card_Icc]; omega
  have into (a : Word n) (ha : a ∈ F) : rk a B x ∈ O := by
    have cl : Close (rk a R x) z (2*h) := (mem_filter.mp ha).2
    have := UPacket.rank_delta a rb x
    unfold Close at cl
    exact mem_Icc.mpr (by omega)
  obtain ⟨_,_,H,hf,_,count,val⟩ := pin F fn (fun a => rk a B x) O into small
  have hg := hf.trans (show F ⊆ G from filter_subset _ _)
  have uni : Uniform H (B ∪ {x}) := by
    intro c hc e he
    apply fillRank c e _ {x}
    · apply (fix c (hg hc) e (hg he)).mono
      exact fun y hy => (mem_union.mp (mem_sdiff.mp hy).1).resolve_right (mem_sdiff.mp hy).2
    intro y hy
    have yx := mem_singleton.mp (mem_inter.mp hy).2
    subst y
    simpa [rk,filter_insert] using (val c hc).trans (val e he).symm
  have bd := sp H hg {x} (by simpa using xb) uni
  rw [card_singleton,pow_one] at bd
  calc
    _ ≤ w*(8*h*H.card) := Nat.mul_le_mul_left _ count
    _ = 8*h*(w*H.card) := mul_left_comm _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ bd
end USlice

namespace USlice
open Finset UBound
open scoped Classical

lemma choose_far {n d w h : ℕ} (B R U : Pool n) (G : Fam n) (v : Fin n → ℕ)
    (rb : R ⊆ B) (br : B.card ≤ R.card+h) (uc : U.card ≤ h)
    (room : n ≤ B.card+d) (hp : 1 ≤ h) (wp : 1024*(d+h^3) ≤ w) (gn : G.Nonempty)
    (fix : Uniform G B) (sp : Spread G B w) :
    ∃ b ∈ G, (∀ x ∈ U, x ∉ B → ¬Close (rk b R x) (v x) (2*h)) ∧
      ∃ E : Pool n, E.card ≤ 20*h^2 ∧ ∀ x ∉ R,
        (∃ y ∈ U, Close (rk b R x) (v y) (2*h)) → x ∈ E := by
  classical
  have hsq : h ≤ h^2 := by simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 2)
  have hcu : h^2 ≤ h^3 := Nat.pow_le_pow_right hp (by decide)
  have wn : 0 < w := by omega
  let D (x y : Fin n) := G.filter fun b => Close (rk b R x) (v y) (2*h)
  have cost (x y : Fin n) (xb : x ∉ B) : w*(D x y).card ≤ 8*h*G.card :=
    single B R G x (v y) rb br hp fix sp xb
  have join (S : Pool n) (f : Fin n → Fam n) (sc : S.card ≤ h)
      (small : ∀ x ∈ S, w*(f x).card ≤ 8*h*G.card) :
      w*(S.biUnion f).card ≤ 8*h^2*G.card := by
    calc
      _ ≤ w * ∑ x ∈ S, (f x).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ x ∈ S, w*(f x).card := mul_sum _ _ _
      _ ≤ ∑ _x ∈ S, 8*h*G.card := sum_le_sum small
      _ = S.card * (8*h*G.card) := by simp
      _ ≤ h * (8*h*G.card) := Nat.mul_le_mul_right _ sc
      _ = _ := by ring
  -- First remove the words with a matching rank at the same symbol.
  let A := (U \ B).biUnion fun x => D x x
  have bad : w*A.card ≤ 8*h^2*G.card :=
    join (U \ B) (fun x => D x x) ((card_le_card sdiff_subset).trans uc)
      (fun x hx => cost x x (mem_sdiff.mp hx).2)
  have few : 2*A.card ≤ G.card := by
    apply Nat.le_of_mul_le_mul_left _ wn
    calc
      _ = 2*(w*A.card) := mul_left_comm _ _ _
      _ ≤ 2*(8*h^2*G.card) := Nat.mul_le_mul_left _ bad
      _ = (16*h^2)*G.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  let H := G \ A
  have half : G.card ≤ 2*H.card := by
    unfold H
    have := le_card_sdiff A G
    omega
  have hn : H.Nonempty := card_pos.mp (by have := card_pos.mpr gn; omega)
  -- Minimize the number of symbols outside B close to any target.
  let X : Pool n := univ \ B
  have xc : X.card ≤ d := by
    unfold X
    rw [card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_fin]
    omega
  let C (x : Fin n) := U.biUnion (D x)
  let L (b : Word n) := X.filter fun x => b ∈ C x
  obtain ⟨b, hb, least⟩ := H.exists_min_image (fun c => (L c).card) hn
  have inc : (∑ c ∈ H, (L c).card) = ∑ x ∈ X, (H.filter fun c => c ∈ C x).card := by
    simp only [L, card_filter]
    exact sum_comm
  have each (x : Fin n) (hx : x ∈ X) :
      w*(H.filter fun c => c ∈ C x).card ≤ 8*h^2*G.card := by
    have sub : (H.filter fun c => c ∈ C x) ⊆ C x := fun c hc => (mem_filter.mp hc).2
    exact (Nat.mul_le_mul_left w (card_le_card sub)).trans
      (join U (D x) uc (fun y _ => cost x y (mem_sdiff.mp hx).2))
  have low : (L b).card ≤ h^2 := by
    apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr hn)
    apply Nat.le_of_mul_le_mul_left _ wn
    calc
      w * (H.card * (L b).card) = w * ∑ _c ∈ H, (L b).card := by simp
      _ ≤ w * ∑ c ∈ H, (L c).card := Nat.mul_le_mul_left _ (sum_le_sum least)
      _ = ∑ x ∈ X, w * (H.filter fun c => c ∈ C x).card := by rw [inc, mul_sum]
      _ ≤ ∑ _x ∈ X, 8*h^2*G.card := sum_le_sum each
      _ = X.card * (8*h^2*G.card) := by simp
      _ ≤ d * (8*h^2*(2*H.card)) := Nat.mul_le_mul xc (Nat.mul_le_mul_left _ half)
      _ = (16*d) * (H.card*h^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨bg, good⟩ := mem_sdiff.mp hb
  refine ⟨b, bg, ?_, (B \ R) ∪ L b, ?_, ?_⟩
  · intro x xu xb close
    exact good (mem_biUnion.mpr ⟨x, mem_sdiff.mpr ⟨xu, xb⟩, mem_filter.mpr ⟨bg, close⟩⟩)
  · have sz := card_union_le (B \ R) (L b)
    rw [card_sdiff_of_subset rb] at sz
    omega
  intro x xr near
  by_cases xb : x ∈ B
  · exact mem_union_left _ (mem_sdiff.mpr ⟨xb, xr⟩)
  obtain ⟨y, yu, close⟩ := near
  exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, xb⟩,
    mem_biUnion.mpr ⟨y, yu, mem_filter.mpr ⟨bg, close⟩⟩⟩)

end USlice

namespace USlice
open Finset UBound
open scoped Classical

lemma choose_clean {n d h w : ℕ} (F : Fam n) (A R E : Pool n) (b : Word n) (z : Fin n → ℕ)
    (ra : R ⊆ A) (ar : A.card ≤ R.card+h) (small : E.card ≤ 20*h^2)
    (room : n ≤ A.card+d) (hp : 1 ≤ h) (wp : 1024*(d+h^3) ≤ w) (fn : F.Nonempty)
    (uni : Uniform F A) (sp : Spread F A w) :
    ∃ c ∈ F, ¬Many c A z ∧ ∀ x ∈ E, x ∉ A → ¬Close (rk c R x) (rk b R x) (2*h) := by
  classical
  have pos : 0 < w := by have : 0 < h^3 := Nat.pow_pos hp; omega
  let D (x : Fin n) := F.filter fun a => Close (rk a R x) (rk b R x) (2*h)
  let K := (E \ A).biUnion D
  have bound (x : Fin n) (hx : x ∈ E \ A) : w*(D x).card ≤ 8*h*F.card :=
    single A R F x _ ra ar hp uni sp (mem_sdiff.mp hx).2
  have few : 4*K.card ≤ F.card := by
    apply Nat.le_of_mul_le_mul_left _ pos
    have le := (card_le_card (show E \ A ⊆ E from sdiff_subset)).trans small
    calc
      w*(4*K.card) = 4*(w*K.card) := mul_left_comm _ _ _
      _ ≤ 4*(w*∑ x ∈ E \ A, (D x).card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ card_biUnion_le)
      _ = 4*∑ x ∈ E \ A, w*(D x).card := by rw [mul_sum]
      _ ≤ 4*∑ _x ∈ E \ A, 8*h*F.card := Nat.mul_le_mul_left _ (sum_le_sum bound)
      _ = 4*((E \ A).card*(8*h*F.card)) := by simp
      _ ≤ 4*(20*h^2*(8*h*F.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ le)
      _ = (640*h^3)*F.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  let H := F.filter fun a => Many a A z
  have bad : 8*H.card ≤ F.card := ulam_rank_tail F A z room (by omega) uni sp
  have miss : ¬ F ⊆ H ∪ K := by
    intro sub
    have := (card_le_card sub).trans (card_union_le _ _)
    have p := card_pos.mpr fn
    omega
  obtain ⟨c,hc,good⟩ := not_subset.mp miss
  refine ⟨c,hc,fun m => good (mem_union_left _ (mem_filter.mpr ⟨hc,m⟩)),?_⟩
  intro x xe xa cl
  exact good (mem_union_right _ (mem_biUnion.mpr
    ⟨x,mem_sdiff.mpr ⟨xe,xa⟩,mem_filter.mpr ⟨hc,cl⟩⟩))
end USlice

namespace USlice
open Finset UBound

lemma core {n t J : ℕ} (S : Pool n) (a b : Word n)
    (bounds : t ≤ S.card ∧ S.card ≤ t+J)
    (bad : ¬ ∃ L ⊆ S, t ≤ L.card ∧ Same a b L) :
    ∃ R ⊆ S, S.card ≤ R.card + 2*(J+1) ∧
      ∀ L : Pool n, t ≤ L.card → Same a b (L ∩ S) → (R \ L).card < (L \ S).card := by
  classical
  obtain ⟨loS, hiS⟩ := bounds
  have excess : S.card - t < UBound.dist a b S := by
    obtain ⟨E, es, size, agree⟩ := deletion a b S
    by_contra! le
    refine bad ⟨S \ E, sdiff_subset, ?_, agree⟩
    rw [card_sdiff_of_subset es, size]
    omega
  let P := S.powerset.filter fun U => S.card - t < UBound.dist a b U
  have pn : P.Nonempty :=
    ⟨S, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl S), excess⟩⟩
  obtain ⟨U, hu, least⟩ := P.exists_min_image Finset.card pn
  obtain ⟨us, high⟩ := mem_filter.mp hu
  have sub : U ⊆ S := mem_powerset.mp us
  have cap : UBound.dist a b U ≤ J+1 := by
    obtain ⟨A, au, size, _⟩ := deletion a b U
    have pos : 0 < A.card := by omega
    obtain ⟨x, xa⟩ := card_pos.mp pos
    have xu := au xa
    have low : UBound.dist a b (U.erase x) ≤ S.card - t := by
      by_contra! h
      have smaller : U.erase x ∈ P :=
        mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset x U).trans sub), h⟩
      exact (card_erase_lt_of_mem xu).not_ge (least _ smaller)
    obtain ⟨E, _, ee, same⟩ := deletion a b (U.erase x)
    have step : UBound.dist a b U ≤ (insert x E).card := by
      apply UBound.dist_le
      refine same.mono ?_
      intro y hy
      simp only [mem_sdiff, mem_insert, not_or] at hy
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hy.2.1, hy.1⟩, hy.2.2⟩
    have ins := card_insert_le x E
    omega
  obtain ⟨D, du, small, full, _⟩ := ulam_distance_witness cap
  have ds := du.trans sub
  let R := S \ D
  have rs : R ⊆ S := sdiff_subset
  refine ⟨R, rs, ?_, ?_⟩
  · have size : R.card + D.card = S.card := card_sdiff_add_card_eq_card ds
    omega
  intro L big same
  have loss : UBound.dist a b D ≤ (D \ L).card := by
    apply UBound.dist_le
    refine same.mono ?_
    intro x hx
    obtain ⟨xd, keep⟩ := mem_sdiff.mp hx
    refine mem_inter.mpr ⟨?_, ds xd⟩
    by_contra xl
    exact keep (mem_sdiff.mpr ⟨xd, xl⟩)
  have dis : Disjoint (D \ L) (R \ L) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    exact (mem_sdiff.mp (mem_sdiff.mp hy).1).2 (mem_sdiff.mp hx).1
  have spent : (D \ L).card + (R \ L).card ≤ (S \ L).card := by
    rw [← card_union_of_disjoint dis]
    exact card_le_card (union_subset (sdiff_subset_sdiff ds (Subset.refl L))
      (sdiff_subset_sdiff rs (Subset.refl L)))
  have total := card_sdiff_add_card_inter S L
  have other := card_sdiff_add_card_inter L S
  rw [inter_comm L S] at other
  omega

end USlice

namespace USlice
open Finset UBound UPacket
variable {n h : ℕ}

noncomputable def aim (U R : Pool n) (v : Fin n → ℕ) (b : Word n) (x : Fin n) : ℕ :=
  rk b R x + (U.filter fun y => v y < rk b R x).card

lemma rank_same {a c : Word n} {A R : Pool n} {x : Fin n} (co : Same a c A)
    (ra : R ⊆ A) (xa : x ∈ A) : rk a R x = rk c R x := by
  unfold rk
  apply congrArg Finset.card
  exact filter_congr fun y hy => co y (ra hy) x xa

private lemma offset (c b : Word n) (R A : Pool n) (v : Fin n → ℕ)
    (ra : R ⊆ A) (anchor : ∀ y ∈ A \ R, v y = rk c R y)
    (x : Fin n) (cl : Close (rk c R x) (rk b R x) (2*h))
    (far : ∀ y ∈ A \ R, ¬Close (rk b R x) (v y) (2*h)) :
    rk c A x = rk c R x + ((A \ R).filter fun y => v y < rk b R x).card := by
  have yes : ((A \ R).filter fun y => v y < rk b R x) =
      ((A \ R).filter fun y => pos c y < pos c x) := by
    apply filter_congr
    intro y hy
    have neg := far y hy
    rw [anchor y hy] at neg ⊢
    unfold Close at neg cl
    constructor
    · exact fun lt => pos_of_rk (S := R) (by omega)
    intro lt
    have := rk_mono (S := R) lt.le
    omega
  rw [yes]
  unfold rk
  have sub : R ∪ (A \ R) = A := union_sdiff_of_subset ra
  conv => lhs; rw [← sub, filter_union]
  apply card_union_of_disjoint
  exact disjoint_left.mpr fun _ hy hz => (mem_sdiff.mp (mem_filter.mp hz).1).2 (mem_filter.mp hy).1

lemma charge (c b : Word n) (A B R E L : Pool n) (v : Fin n → ℕ)
    (ra : R ⊆ A) (rb : R ⊆ B) (ar : A.card ≤ R.card+h)
    (anchor : ∀ y ∈ A \ R, v y = rk c R y)
    (avoid : ∀ x ∈ A \ R, x ∉ B → ¬Close (rk b R x) (v x) (2*h))
    (risk : ∀ x ∉ R, (∃ y ∈ A \ R, Close (rk b R x) (v y) (2*h)) → x ∈ E)
    (clean : ∀ x ∈ E, x ∉ A → ¬Close (rk c R x) (rk b R x) (2*h))
    (loss : (R \ L).card < (L \ (A ∩ B)).card)
    (same : Same c b L) : Many c A (aim (A \ R) R v b) := by
  let p := (L \ (A ∩ B)).card
  let m := (L \ A).card
  change (R \ L).card < p at loss
  have close (x) (xl : x ∈ L) : Close (rk c R x) (rk b R x) p := by
    have hc := match_rank (S := R) same xl
    have hb := match_rank (S := R) same.symm xl
    have tot := card_sdiff_add_card_inter R L
    rw [inter_comm R L] at tot
    unfold Close
    omega
  have uc : (A \ R).card ≤ h := by rw [card_sdiff_of_subset ra]; omega
  by_cases short : p ≤ 2*h
  · have smallclose (x) (xl : x ∈ L) : Close (rk c R x) (rk b R x) (2*h) := by
      have := close x xl
      unfold Close at *
      omega
    have pm : p ≤ m := by
      apply card_le_card
      intro x hx
      obtain ⟨xl,miss⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨xl,?_⟩
      intro xa
      have xb : x ∉ B := fun h => miss (mem_inter.mpr ⟨xa,h⟩)
      have xu : x ∈ A \ R := mem_sdiff.mpr ⟨xa,fun h => xb (rb h)⟩
      apply avoid x xu xb
      rw [anchor x xu]
      exact ⟨(smallclose x xl).2,(smallclose x xl).1⟩
    refine ⟨L \ A,show 0 < m by omega,
      disjoint_left.mpr (fun _ hx hz => (mem_sdiff.mp hz).2 hx),?_⟩
    intro x hx
    obtain ⟨xl,xa⟩ := mem_sdiff.mp hx
    have far (y) (yu : y ∈ A \ R) (cy : Close (rk b R x) (v y) (2*h)) : False :=
      clean x (risk x (fun h => xa (ra h)) ⟨y,yu,cy⟩) xa (smallclose x xl)
    have cl := close x xl
    change Close (rk c A x) (aim _ _ _ _ _) (3*m)
    rw [offset c b R A v ra anchor x (smallclose x xl) far]
    unfold Close at cl ⊢; unfold aim
    omega
  have gap : p ≤ m+h := by
    have sub : L \ (A ∩ B) ⊆ (L \ A) ∪ (A \ R) := by
      intro x hx
      obtain ⟨xl,ns⟩ := mem_sdiff.mp hx
      by_cases xa : x ∈ A
      · exact mem_union_right _ (mem_sdiff.mpr ⟨xa,fun xr => ns (mem_inter.mpr ⟨xa,rb xr⟩)⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨xl,xa⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl uc))
  refine ⟨L \ A,show 0 < m by omega,
    disjoint_left.mpr (fun _ hx hz => (mem_sdiff.mp hz).2 hx),?_⟩
  intro x hx
  have cl := close x (mem_sdiff.mp hx).1
  have count := (card_le_card (filter_subset (fun y => v y < rk b R x) (A \ R))).trans uc
  have delta := rank_delta c ra x
  change Close (rk c A x) (aim _ _ _ _ _) (3*m)
  unfold Close at cl ⊢; unfold aim
  omega
end USlice

open Finset UBound USlice

theorem ulam_spread_orders_meet {n d t J w : ℕ} (dn : n = d+t)
    (A B : Pool n) (F G : Fam n) (a b : Word n) (ha : a ∈ F) (hb : b ∈ G)
    (ac : A.card ≤ t+J) (bc : B.card ≤ t+J) (meet : t ≤ (A ∩ B).card)
    (cost : 1024*(d+(3*J+2)^3) ≤ w)
    (fa : Uniform F A) (gb : Uniform G B) (sf : Spread F A w) (sg : Spread G B w)
    (cross : ∀ c ∈ F, ∀ e ∈ G, t ≤ ulam_lcs n c e) :
    ∃ L ⊆ A ∩ B, t ≤ L.card ∧ Same a b L := by
  classical
  by_contra bad
  let h := 3*J+2
  have hp : 1 ≤ h := by unfold h; omega
  have ca := card_le_card (show A ∩ B ⊆ A from inter_subset_left)
  have cb := card_le_card (show A ∩ B ⊆ B from inter_subset_right)
  obtain ⟨R,sub,small,pay⟩ := USlice.core (A ∩ B) a b ⟨meet,ca.trans ac⟩ bad
  have ra := sub.trans inter_subset_left
  have rb := sub.trans inter_subset_right
  have ar : A.card ≤ R.card+h := by unfold h; omega
  have br : B.card ≤ R.card+h := by unfold h; omega
  have ur : (A \ R).card ≤ h := by rw [card_sdiff_of_subset ra]; omega
  let v := rk a R
  obtain ⟨e,he,avoid,E,ec,risk⟩ := choose_far B R (A \ R) G v rb br ur
    (show n ≤ B.card+d by omega) hp cost ⟨b,hb⟩ gb sg
  obtain ⟨c,hc,good,clean⟩ := choose_clean F A R E e (aim (A \ R) R v e)
    ra ar ec (show n ≤ A.card+d by omega) hp cost ⟨a,ha⟩ fa sf
  obtain ⟨D,du,dc,same⟩ := deletion c e univ
  have le : n-d ≤ ulam_lcs n c e := by have := cross c hc e he; omega
  have upper := dist_of_lcs le
  let L := univ \ D
  have big : t ≤ L.card := by
    unfold L
    rw [card_sdiff_of_subset du,card_univ,Fintype.card_fin]
    omega
  have align : Same a b (L ∩ (A ∩ B)) := by
    have la : L ∩ (A ∩ B) ⊆ A := inter_subset_right.trans inter_subset_left
    have lb : L ∩ (A ∩ B) ⊆ B := inter_subset_right.trans inter_subset_right
    exact ((fa a ha c hc).mono la).trans
      ((same.mono inter_subset_left).trans ((gb e he b hb).mono lb))
  exact good (charge c e A B R E L v ra rb ar
    (fun y hy => rank_same (fa a ha c hc) ra (mem_sdiff.mp hy).1)
    avoid risk clean (pay L big align) same)
