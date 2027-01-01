import AFTD.Prelude
import AFTD.Kb.Tcs.UlamSpreadOrdersMeet
import AFTD.Kb.Tcs.UlamSupportStability
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_local_linear

Topic: combinatorics   Node: 54e18bdebf7b

Provenance: helper lemma. IN-3772. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. Local step requested after ulam_fixed_core. Quantitative form adapted to iterative use. Radius one includes the lifted ball test for a single-outlier estimate.

Put n=d+t with t at least four. Let a family of diameter d or less be within u deletions of one order on a fixed t-set. Suppose (2t+1)(2t(t+1))^u ≤ 2^J, t ≥ 2048(d+(3J+2)^3) and t>2^54 (128 J²)^6. Then size at least n falling d forces a full cylinder with d free labels. This covers radius one for all sufficiently large t with t≥4096d.
-/

namespace USlice
open UBound Finset

lemma maximize {n t d J w : ℕ} (dn : n = d+t) (F : Fam n) (W : Pool n)
    (wt : W.card = t) (wp : 0 < w) (cost : 2*w ≤ t) (fixed : Uniform F W)
    (big : n.descFactorial d < 2^J*F.card) :
    ∃ G ⊆ F, G.Nonempty ∧ ∃ A : Pool n, W ⊆ A ∧ A.card ≤ t+J ∧
      Uniform G A ∧ Spread G A w := by
  classical
  let P := (F.powerset ×ˢ (univ : Pool n).powerset).filter fun p =>
    W ⊆ p.2 ∧ Uniform p.1 p.2
  have valid {H : Fam n} {R : Pool n} (hf : H ⊆ F) (wr : W ⊆ R)
      (uni : Uniform H R) : (H,R) ∈ P :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr hf, mem_powerset.mpr (subset_univ _)⟩,
      wr, uni⟩
  have pn : P.Nonempty := ⟨(F,W), valid (Subset.refl F) (Subset.refl W) fixed⟩
  obtain ⟨⟨G,A⟩, mem, high⟩ :=
    P.exists_max_image (fun p => w^(p.2.card-t)*p.1.card) pn
  obtain ⟨pair, wa, uni⟩ := mem_filter.mp mem
  have gf : G ⊆ F := mem_powerset.mp (mem_product.mp pair).1
  have best {H : Fam n} {R : Pool n} (hf : H ⊆ F) (wr : W ⊆ R)
      (co : Uniform H R) : w^(R.card-t)*H.card ≤ w^(A.card-t)*G.card :=
    high _ (valid hf wr co)
  have base : F.card ≤ w^(A.card-t)*G.card := by
    simpa only [wt, Nat.sub_self, pow_zero, one_mul] using
      best (Subset.refl F) (Subset.refl W) fixed
  have fp : 0 < F.card := Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt big)
  have gn : G.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (fp.trans_le base))
  have ta : t ≤ A.card := wt.symm.le.trans (card_le_card wa)
  have an : A.card ≤ n := by simpa using card_le_univ A
  refine ⟨G, gf, gn, A, wa, ?_, uni, ?_⟩
  · obtain ⟨b, hb⟩ := gn
    have sub : G ⊆ cylinder b (univ \ A) := by
      intro c hc
      apply mem_cylinder.mpr
      have comp : (univ : Pool n) \ (univ \ A) = A := by
        ext x
        simp
      rw [comp]
      exact uni c hc b hb
    have ambient := card_le_card sub
    rw [card_cylinder, card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin] at ambient
    have split := Nat.descFactorial_mul_descFactorial (n := n) (k := n-A.card) (m := d)
      (by omega)
    rw [show n-(n-A.card) = A.card by omega, show d-(n-A.card) = A.card-t by omega] at split
    have factor : (2*w)^(A.card-t) ≤ A.card.descFactorial (A.card-t) := by
      refine le_trans ?_ (Nat.pow_sub_le_descFactorial _ _)
      exact Nat.pow_le_pow_left (by omega) _
    by_contra! lt
    apply big.not_ge
    calc
      2^J*F.card ≤ 2^(A.card-t)*(w^(A.card-t)*G.card) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) base
      _ = (2*w)^(A.card-t)*G.card := by rw [mul_pow, mul_assoc]
      _ ≤ A.card.descFactorial (A.card-t) * n.descFactorial (n-A.card) :=
        Nat.mul_le_mul factor ambient
      _ = n.descFactorial d := split
  intro H hg T dis co
  have extend := best (hg.trans gf) (wa.trans subset_union_left) co
  have sum : (A ∪ T).card-t = (A.card-t)+T.card := by
    rw [card_union_of_disjoint dis]
    omega
  rw [sum, pow_add, mul_assoc] at extend
  exact Nat.le_of_mul_le_mul_left extend (Nat.pow_pos wp)

end USlice

namespace USlice
open Finset UBound
open scoped Classical

def Ready {n : ℕ} (F : Fam n) (W : Pool n) (t J w : ℕ) (a : Word n) : Prop :=
  ∃ G ⊆ F, a ∈ G ∧ ∃ A : Pool n, W ⊆ A ∧ A.card ≤ t+J ∧ Uniform G A ∧ Spread G A w

lemma certify {n t d J w P Z : ℕ} (dn : n = d+t) (F : Fam n) (W : Pool n)
    (wt : W.card = t) (wp : 0 < w) (cost : 2*w ≤ t) (cheap : Z*P ≤ 2^J)
    (splitF : ∀ D ⊆ F, D.Nonempty → ∃ H ⊆ D, D.card ≤ P*H.card ∧ Uniform H W) :
    ∃ C ⊆ F, Z * (F \ C).card ≤ n.descFactorial d ∧
      ∀ a ∈ C, Ready F W t J w a := by
  let C := F.filter (Ready F W t J w)
  have cf : C ⊆ F := filter_subset _ _
  refine ⟨C,cf,?_,fun a ha => (mem_filter.mp ha).2⟩
  let D := F \ C
  by_contra! hi
  change n.descFactorial d < Z*D.card at hi
  have df : D ⊆ F := sdiff_subset
  obtain ⟨H,hd,large,uniform⟩ := splitF D df
    (card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt hi)))
  have score : n.descFactorial d < 2^J*H.card := by
    refine hi.trans_le ((Nat.mul_le_mul_left _ large).trans ?_)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ cheap
  obtain ⟨G,gh,⟨a,ha⟩,A,wa,size,fix,sp⟩ := maximize dn H W wt wp cost uniform score
  exact (mem_sdiff.mp (hd (gh ha))).2 (mem_filter.mpr ⟨df (hd (gh ha)),G,gh.trans (hd.trans df),
    ha,A,wa,size,fix,sp⟩)

end USlice

namespace USlice
open UBound Finset

lemma local_split {n t u : ℕ} (F : Fam n) (W : Pool n) (a : Word n)
    (wt : W.card = t) (ht : 4 ≤ t) (near : ∀ b ∈ F, UBound.dist a b W ≤ u)
    (D : Fam n) (df : D ⊆ F) (dn : D.Nonempty) :
    ∃ H ⊆ D, D.card ≤ (2*t*(t+1))^u*H.card ∧ Uniform H W := by
  classical
  choose gone del using fun b : Word n => deletion a b W
  have into (b) (hb : b ∈ D) : gone b ∈ UBound.atMost W u :=
    atMost_mem (del b).1 ((del b).2.1.le.trans (near _ (df hb)))
  obtain ⟨T,tm,G,gd,gn,bg,eq⟩ := pin D dn gone _ into (atMost_bound W u t (by omega) wt.le)
  obtain ⟨c,hc⟩ := id gn
  have tc : T.card ≤ u := by rw [← eq c hc,(del c).2.1]; exact near _ (df (gd hc))
  have anchor (b : Word n) (hb : b ∈ G) : Same a b (W \ T) := by
    rw [← eq b hb]
    exact (del b).2.2
  have rank (b : Word n) (_ : b ∈ G) (x : Fin n) (_ : x ∈ T) :
      rk b W x ∈ range (t+1) := by
    have := UPacket.rk_bound b W x
    exact mem_range.mpr (by omega)
  obtain ⟨H,hg,_,bh,val⟩ := pinVals G gn T (fun b => rk b W) (fun _ => range (t+1)) (t+1)
    rank (fun _ _ => (card_range _).le)
  refine ⟨H,hg.trans gd,?_,?_⟩
  · rw [mul_pow,mul_assoc]
    exact bg.trans (Nat.mul_le_mul_left _ (bh.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) tc))))
  intro b hb e he
  exact fillRank b e W T ((anchor b (hg hb)).symm.trans (anchor e (hg he)))
    (fun x hx => val b hb e he x (mem_inter.mp hx).2)

end USlice

namespace USlice
open Finset UBound

private lemma cylinder_spread {n : ℕ} (v : Word n) (V : Pool n) :
    Spread (cylinder v (univ \ V)) V V.card := by
  intro H _ T dis same
  by_cases ne : H.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨c,hc⟩ := ne
  have sub : H ⊆ cylinder c (univ \ (V ∪ T)) := by
    intro e he
    apply mem_cylinder.mpr
    simpa using same e he c hc
  have bound := (card_le_card sub).trans_eq (card_cylinder c (univ \ (V ∪ T)))
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at bound
  have size := card_union_of_disjoint dis
  have room : (V ∪ T).card ≤ n := by simpa using card_le_univ (V ∪ T)
  have low : V.card^T.card ≤ (V ∪ T).card.descFactorial T.card := by
    refine le_trans (Nat.pow_le_pow_left ?_ _) (Nat.pow_sub_le_descFactorial _ _)
    omega
  have eq := Nat.descFactorial_mul_descFactorial (n := n)
    (show n-(V ∪ T).card ≤ n-V.card by omega)
  rw [show n-(n-(V ∪ T).card) = (V ∪ T).card by omega,
    show n-V.card-(n-(V ∪ T).card) = T.card by omega] at eq
  rw [card_cylinder,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  exact (Nat.mul_le_mul low bound).trans_eq eq

lemma include_all {n d t : ℕ} (dn : n = d+t) (bound : 1024*d ≤ t) (ht : 4 ≤ t)
    (V : Pool n) (v : Word n) (C : Fam n) (vt : V.card = t)
    (pure : ∀ c ∈ C, Same c v V) (big : n.descFactorial d ≤ 2*C.card)
    (b : Word n) (anti : ∀ c ∈ C, t ≤ ulam_lcs n c b) : Same b v V := by
  classical
  let G := cylinder v (univ \ V)
  have cg : C ⊆ G := by
    intro c hc
    apply mem_cylinder.mpr
    simpa using pure c hc
  have fixed : Uniform G V := by
    intro c hc e he
    have cv : Same c v V := by simpa using mem_cylinder.mp hc
    have ev : Same e v V := by simpa using mem_cylinder.mp he
    exact cv.trans ev.symm
  have sp : Spread G V t := by rw [← vt]; exact cylinder_spread v V
  have size : G.card = n.descFactorial d := by
    unfold G
    rw [card_cylinder,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      show n-V.card = d by omega]
  let z (x : Fin n) := rk b V x
  have tail := ulam_rank_tail (d := d) (w := t) G V z (by omega) bound fixed sp
  have outside : ¬ C ⊆ (G.filter fun a => Many a V z) := by
    intro sub
    have := card_le_card sub
    have pos : 0 < n.descFactorial d := Nat.descFactorial_pos.mpr (show d < n by omega).le
    omega
  obtain ⟨c,hc,miss⟩ := not_subset.mp outside
  have rare : ¬ Many c V z := fun h => miss (mem_filter.mpr ⟨cg hc,h⟩)
  obtain ⟨D,du,dc,co⟩ := deletion c b univ
  let L := (univ : Pool n) \ D
  have long : t ≤ L.card := by
    unfold L
    rw [card_sdiff_of_subset du,card_univ,Fintype.card_fin,dc,UBound.dist_univ]
    have := anti c hc
    omega
  change Same c b L at co
  have lv : L ⊆ V := by
    intro x hx
    by_contra xv
    apply rare
    refine ⟨L \ V,card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,xv⟩⟩,disjoint_sdiff,?_⟩
    intro y hy
    have yl := (mem_sdiff.mp hy).1
    have hi := UPacket.match_rank (S := V) co yl
    have lo := UPacket.match_rank (S := V) co.symm yl
    have split := card_sdiff_add_card_inter L V
    unfold Close z
    omega
  have eq := eq_of_subset_of_card_le lv (show V.card ≤ L.card by omega)
  rw [eq] at co
  exact co.symm.trans (pure c hc)

end USlice

namespace USlice
open Finset UBound
lemma finish {n d t J w : ℕ} (dn : n = d+t) (ht : 4 ≤ t)
    (cost : 1024*(d+(3*J+2)^3) ≤ w) (wc : 2*w ≤ t) (room : 2^54*(128*J^2)^6 < t)
    (F : Fam n) (anti : Anti F d) (W : Pool n) (wt : W.card = t)
    (big : n.descFactorial d ≤ F.card) (C : Fam n) (cf : C ⊆ F)
    (large : (2*t)*n.descFactorial d ≤ (2*t+1)*C.card) (ready : ∀ a ∈ C, Ready F W t J w a) :
    ∃ (Q : Pool n) (b : Word n), Q.card = d ∧ F = cylinder b Q := by
  classical
  have pick (c : Word n) : ∃ G : Fam n, ∃ A : Pool n, c ∈ C →
      G ⊆ F ∧ c ∈ G ∧ W ⊆ A ∧ A.card ≤ t+J ∧ Uniform G A ∧ Spread G A w := by
    by_cases hc : c ∈ C
    · obtain ⟨G,gf,cg,A,rest⟩ := ready c hc
      exact ⟨G,A,fun _ => ⟨gf,cg,rest⟩⟩
    exact ⟨∅,∅,fun h => (hc h).elim⟩
  choose G A valid using pick
  let R (c : Word n) := A c \ W
  have small (c : Word n) (hc : c ∈ C) : (R c).card ≤ J := by
    obtain ⟨_,_,wa,sz,_⟩ := valid c hc
    unfold R
    rw [card_sdiff_of_subset wa]
    omega
  have meet (c : Word n) (hc : c ∈ C) (e : Word n) (he : e ∈ C) :
      ∃ L ⊆ W ∪ (R c ∩ R e), t ≤ L.card ∧ Same c e L := by
    obtain ⟨gf,cg,wc,cc,uf,sf⟩ := valid c hc
    obtain ⟨kf,ek,we,ec,uk,sk⟩ := valid e he
    have cap : t ≤ (A c ∩ A e).card := wt.symm.le.trans (card_le_card (subset_inter wc we))
    obtain ⟨L,sub,sz,same⟩ := ulam_spread_orders_meet dn (A c) (A e) (G c) (G e)
      c e cg ek cc ec cap cost uf uk sf sk (fun i hi j hj => by
        have := anti i (gf hi) j (kf hj)
        omega)
    refine ⟨L,?_,sz,same⟩
    intro x hx
    by_cases xw : x ∈ W
    · exact mem_union_left _ xw
    obtain ⟨xc,xe⟩ := mem_inter.mp (sub hx)
    exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨xc,xw⟩,mem_sdiff.mpr ⟨xe,xw⟩⟩)
  obtain ⟨V,v,vt,pure⟩ := ulam_support_stability dn C W R wt small room ht meet large
  have half : n.descFactorial d ≤ 2*C.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*t by omega)
    rw [← mul_assoc]
    exact large.trans (Nat.mul_le_mul_right _ (by omega))
  have dc : (univ \ V).card = d := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  refine ⟨_,v,dc,eq_of_subset_of_card_le ?_ (by rw [card_cylinder,dc]; exact big)⟩
  intro b hb
  have same := include_all dn (by omega) ht V v C vt pure half b (fun c hc => by
    have := anti c (cf hc) b hb
    omega)
  exact mem_cylinder.mpr (by simpa using same)

end USlice

open Finset UBound USlice

theorem ulam_local_linear {n d t J u : ℕ} (dn : n = d+t) (ht : 4 ≤ t)
    (linear : 2048*(d+(3*J+2)^3) ≤ t) (room : 2^54*(128*J^2)^6 < t)
    (log : (2*t+1)*(2*t*(t+1))^u ≤ 2^J)
    (F : Fam n) (anti : Anti F d) (W : Pool n) (wt : W.card = t)
    (a : Word n) (near : ∀ b ∈ F, UBound.dist a b W ≤ u)
    (big : n.descFactorial d ≤ F.card) :
    ∃ (Q : Pool n) (b : Word n), Q.card = d ∧ F = cylinder b Q := by
  classical
  let w := 1024*(d+(3*J+2)^3)
  have wp : 0 < w := by unfold w; positivity
  have cost : 2*w ≤ t := by unfold w; omega
  obtain ⟨C,cf,loss,ready⟩ := certify dn F W wt wp cost log (local_split F W a wt ht near)
  have large : (2*t)*n.descFactorial d ≤ (2*t+1)*C.card := by
    have size := card_sdiff_add_card_eq_card cf
    have tot := Nat.mul_le_mul_left (2*t+1) big
    rw [← size,mul_add,add_mul (2*t) 1 (n.descFactorial d),one_mul] at tot
    omega
  exact finish dn ht (le_refl w) cost room F anti W wt big C cf large ready
