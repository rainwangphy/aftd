import AFTD.Prelude
import AFTD.Kb.Tcs.UlamRarePositionCharge
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_extend_center

Topic: combinatorics   Node: ec7b9663daff

Provenance: helper lemma. IN-3659, OP-4544. Conjecture 1 in arXiv:2403.02276. Theorems 1.1 and 1.2 and §6 of arXiv:2612.40620 give an exponential sufficient threshold and ask to lower it. Helper for ulam_polynomial_anticode. Compare the external intersection bound in arXiv:2612.40620 Lemma 3.6. The triple coverage and the center are derived from the same counting argument.

Let n,d be positive. Suppose B⊆F, F has diameter at most d, |B|>64d² n^(d−1), and |Q|+2h=d. Each i in B has an h-set Hi disjoint from Q, and every pair i,j in B agrees outside Q∪Hi∪Hj. There is a center b such that every member of F has distance at most h from b off Q.
-/

namespace UBound
open Finset

private lemma glue_order {n : ℕ} (R : Fin n → Fin n → Prop)
    (irr : ∀ x, ¬ R x x) (chain : ∀ x y z, R x y → R y z → R x z)
    (total : ∀ x y, x ≠ y → R x y ∨ R y x) :
    ∃ b : Word n, ∀ x y, R x y ↔ pos b x < pos b y := by
  classical
  let P (x : Fin n) := univ.filter fun y => R y x
  have absent (x : Fin n) : x ∉ P x := fun h => irr x (mem_filter.mp h).2
  have bound (x : Fin n) : (P x).card < n := by
    have proper : P x ⊂ univ :=
      ⟨subset_univ _, fun h => absent x (h (mem_univ x))⟩
    simpa using card_lt_card proper
  have lt (x y : Fin n) (xy : R x y) : (P x).card < (P y).card := by
    apply card_lt_card
    refine ⟨?_, ?_⟩
    · intro z hz
      exact mem_filter.mpr ⟨mem_univ z, chain z x y (mem_filter.mp hz).2 xy⟩
    · exact fun h => absent x (h (mem_filter.mpr ⟨mem_univ x, xy⟩))
  let r (x : Fin n) : Fin n := ⟨(P x).card, bound x⟩
  have inj : Function.Injective r := by
    intro x y eq
    have same : (P x).card = (P y).card := congrArg Fin.val eq
    by_contra ne
    rcases total x y ne with h | h
    · exact (lt x y h).ne same
    · exact (lt y x h).ne same.symm
  let b : Word n := (Equiv.ofBijective r (Finite.injective_iff_bijective.mp inj)).symm
  refine ⟨b, ?_⟩
  intro x y
  change R x y ↔ (P x).card < (P y).card
  refine ⟨lt x y, ?_⟩
  intro h
  have ne : x ≠ y := fun eq => h.ne (congrArg (fun z => (P z).card) eq)
  exact (total x y ne).resolve_right fun yx => lt_asymm h (lt y x yx)

lemma glue {n : ℕ} (F : Fam n) (H : Word n → Pool n) (Q : Pool n)
    (co : ∀ a ∈ F, ∀ b ∈ F, Same a b (univ \ (Q ∪ H a ∪ H b)))
    (miss : ∀ x ∈ univ \ Q, ∀ y ∈ univ \ Q, ∀ z ∈ univ \ Q,
      ∃ a ∈ F, x ∉ H a ∧ y ∉ H a ∧ z ∉ H a) :
    ∃ b : Word n, ∀ a ∈ F, Same a b (univ \ (Q ∪ H a)) := by
  classical
  let R (x y : Fin n) : Prop :=
    if x ∈ Q then (if y ∈ Q then x < y else True)
    else if y ∈ Q then False
    else ∃ a ∈ F, x ∉ H a ∧ y ∉ H a ∧ pos a x < pos a y
  have onPair {x y : Fin n} (hx : x ∉ Q) (hy : y ∉ Q)
      {a : Word n} (ha : a ∈ F) (ax : x ∉ H a) (ay : y ∉ H a) :
      R x y ↔ pos a x < pos a y := by
    simp only [R, if_neg hx, if_neg hy]
    constructor
    · rintro ⟨b, hb, bx, by', h⟩
      have xm : x ∈ univ \ (Q ∪ H b ∪ H a) := by simp [hx, bx, ax]
      have ym : y ∈ univ \ (Q ∪ H b ∪ H a) := by simp [hy, by', ay]
      exact (co b hb a ha x xm y ym).mp h
    · exact fun h => ⟨a, ha, ax, ay, h⟩
  have out {x : Fin n} (hx : x ∉ Q) : x ∈ univ \ Q :=
    mem_sdiff.mpr ⟨mem_univ x, hx⟩
  have irr (x : Fin n) : ¬ R x x := by
    by_cases hx : x ∈ Q
    · simp [R, hx]
    obtain ⟨a, ha, ax, _, _⟩ := miss x (out hx) x (out hx) x (out hx)
    exact fun h => lt_irrefl _ ((onPair hx hx ha ax ax).mp h)
  have chain (x y z : Fin n) (xy : R x y) (yz : R y z) : R x z := by
    by_cases hx : x ∈ Q
    · by_cases hz : z ∈ Q
      · by_cases hy : y ∈ Q
        · simp only [R, if_pos hx, if_pos hy, if_pos hz] at xy yz ⊢
          exact lt_trans xy yz
        · simp [R, hy, hz] at yz
      · simp [R, hx, hz]
    by_cases hy : y ∈ Q
    · simp [R, hx, hy] at xy
    by_cases hz : z ∈ Q
    · simp [R, hy, hz] at yz
    obtain ⟨a, ha, ax, ay, az⟩ := miss x (out hx) y (out hy) z (out hz)
    exact (onPair hx hz ha ax az).mpr
      (lt_trans ((onPair hx hy ha ax ay).mp xy) ((onPair hy hz ha ay az).mp yz))
  have total (x y : Fin n) (ne : x ≠ y) : R x y ∨ R y x := by
    by_cases hx : x ∈ Q
    · by_cases hy : y ∈ Q
      · simp only [R, if_pos hx, if_pos hy]
        exact lt_or_gt_of_ne ne
      · exact Or.inl (by simp [R, hx, hy])
    by_cases hy : y ∈ Q
    · exact Or.inr (by simp [R, hx, hy])
    obtain ⟨a, ha, ax, ay, _⟩ := miss x (out hx) y (out hy) x (out hx)
    have diff : pos a x ≠ pos a y := fun h => ne (a.symm.injective (Fin.ext h))
    exact (lt_or_gt_of_ne diff).imp (onPair hx hy ha ax ay).mpr (onPair hy hx ha ay ax).mpr
  obtain ⟨b, hb⟩ := glue_order R irr chain total
  refine ⟨b, ?_⟩
  intro a ha x hx y hy
  have xq : x ∉ Q := fun h => (mem_sdiff.mp hx).2 (mem_union_left _ h)
  have yq : y ∉ Q := fun h => (mem_sdiff.mp hy).2 (mem_union_left _ h)
  have ax : x ∉ H a := fun h => (mem_sdiff.mp hx).2 (mem_union_right _ h)
  have ay : y ∉ H a := fun h => (mem_sdiff.mp hy).2 (mem_union_right _ h)
  exact (onPair xq yq ha ax ay).symm.trans (hb x y)

end UBound

namespace UBound
open Finset
variable {n : ℕ}

private lemma spread_pick (F : Fam n) (hf : F.Nonempty) (X : Pool n)
    (p : Word n → Fin n → Prop) (hp : ∀ a ∈ F, ∃ x ∈ X, p a x) :
    ∃ x ∈ X, ∃ G ⊆ F, G.Nonempty ∧ F.card ≤ X.card * G.card ∧ ∀ a ∈ G, p a x := by
  classical
  obtain ⟨b,hb⟩ := hf
  let f (a : Word n) := if ha : a ∈ F then (hp a ha).choose else (hp b hb).choose
  have spec (a) (ha : a ∈ F) : f a ∈ X ∧ p a (f a) := by
    dsimp only [f]
    rw [dif_pos ha]
    exact (hp a ha).choose_spec
  obtain ⟨x,hx,G,sub,hg,bd,val⟩ :=
    pin F ⟨b,hb⟩ f X (fun a ha => (spec a ha).1) le_rfl
  refine ⟨x,hx,G,sub,hg,bd,?_⟩
  intro a ha
  rw [← val a ha]
  exact (spec a (sub ha)).2

private lemma spread_set (F : Fam n) (hf : F.Nonempty) (f : Word n → Pool n)
    (k : ℕ) (hk : ∀ a ∈ F, (f a).card = k) :
    ∃ T : Pool n, ∃ G ⊆ F, G.Nonempty ∧ F.card ≤ n^k * G.card ∧
      ∀ a ∈ G, f a = T := by
  have bd : ((univ : Pool n).powersetCard k).card ≤ n^k := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  obtain ⟨T,_,G,hg⟩ := pin F hf f ((univ : Pool n).powersetCard k) (fun a ha =>
    mem_powersetCard.mpr ⟨subset_univ _, hk a ha⟩) bd
  exact ⟨T,G,hg⟩

private lemma spread_pos (F : Fam n) (hf : F.Nonempty) (D : Pool n)
    (inj : ∀ a ∈ F, ∀ b ∈ F, (∀ x ∈ D, pos a x = pos b x) → a = b) :
    F.card ≤ n^D.card := by
  obtain ⟨G,sub,_,bd,val⟩ := pinVals F hf D pos (fun _ => range n) n
    (fun a _ x _ => mem_range.mpr (a.symm x).isLt) (fun _ _ => (card_range n).le)
  have one : G.card ≤ 1 := card_le_one.mpr fun a ha b hb =>
    inj a (sub ha) b (sub hb) (val a ha b hb)
  exact bd.trans ((Nat.mul_le_mul_left _ one).trans (mul_one _).le)

private lemma spread_same (B G : Fam n) (sub : G ⊆ B)
    (Q T : Pool n) (H : Word n → Pool n)
    (hs : ∀ a ∈ B, ∀ b ∈ B, Same a b (univ \ (Q ∪ H a ∪ H b)))
    (fixT : ∀ a ∈ G, H a = T) :
    ∀ a ∈ G, ∀ b ∈ G, (∀ x ∈ Q ∪ T, pos a x = pos b x) → a = b := by
  intro a ha b hb hp
  refine fill a b (Q ∪ T) ?_ hp
  simpa only [fixT a ha,fixT b hb,union_assoc,union_idempotent] using hs a (sub ha) b (sub hb)

private lemma spread_close (F : Fam n) (hf : F.Nonempty) (D : Pool n) (b : Word n)
    (d : ℕ) (inj : ∀ a ∈ F, ∀ z ∈ F, (∀ x ∈ D, pos a x = pos z x) → a = z)
    (near : ∀ a ∈ F, ∃ x ∈ D, Nat.dist (pos a x) (pos b x) ≤ d) :
    F.card ≤ D.card * ((2*d+1) * n^(D.card-1)) := by
  obtain ⟨x,hx,G,subg,hg,bg,close⟩ :=
    spread_pick F hf D (fun a x => Nat.dist (pos a x) (pos b x) ≤ d) near
  have width : (Icc (pos b x - d) (pos b x + d)).card ≤ 2*d+1 := by
    rw [Nat.card_Icc]
    omega
  have inside (a) (ha : a ∈ G) : pos a x ∈ Icc (pos b x - d) (pos b x + d) := by
    have hh := close a ha
    change Nat.dist (pos a x) (pos b x) ≤ d at hh
    unfold Nat.dist at hh
    exact mem_Icc.mpr (by omega)
  obtain ⟨v,_,L,subl,hl,bl,val⟩ := pin G hg (fun a => pos a x) _ inside width
  have cl : L.card ≤ n^(D.card-1) := by
    rw [← card_erase_of_mem hx]
    refine spread_pos L hl (D.erase x) ?_
    intro a ha z hz hp
    apply inj a (subg (subl ha)) z (subg (subl hz))
    intro y hy
    by_cases h : y = x
    · subst y
      exact (val a ha).trans (val z hz).symm
    exact hp y (mem_erase.mpr ⟨h,hy⟩)
  exact bg.trans (Nat.mul_le_mul_left _ (bl.trans (Nat.mul_le_mul_left _ cl)))

lemma spread {n d h : ℕ} (B : Fam n) (Q : Pool n) (H : Word n → Pool n)
    (hd : 0 < d) (hn : 0 < n) (eq : Q.card + 2*h = d)
    (hc : ∀ a ∈ B, (H a).card = h ∧ Disjoint (H a) Q)
    (hs : ∀ a ∈ B, ∀ b ∈ B, Same a b (univ \ (Q ∪ H a ∪ H b)))
    (big : 64*d*d*n^(d-1) < B.card) (W : Pool n) (hw : W.card ≤ 8*d*d) (b : Word n) :
    ∃ a ∈ B, Disjoint (H a) W ∧ ∀ x ∈ Q ∪ H a, d < Nat.dist (pos a x) (pos b x) := by
  classical
  by_contra hfail
  let A := B.filter fun a => Disjoint (H a) W
  let C := B.filter fun a => ¬ Disjoint (H a) W
  have split : A.card + C.card = B.card := card_filter_add_card_filter_not (s := B) (fun a => Disjoint (H a) W)
  have size (G : Fam n) (sub : G ⊆ B) (hg : G.Nonempty) (T : Pool n)
      (ft : ∀ a ∈ G, H a = T) : (Q ∪ T).card = Q.card + h := by
    obtain ⟨a,ha⟩ := hg
    obtain ⟨ct,dis⟩ := hc a (sub ha)
    rw [← ft a ha,card_union_of_disjoint dis.symm,ct]
  have first : C.card ≤ 8*d*d*n^(d-1) := by
    by_cases hC : C.Nonempty
    · have subC : C ⊆ B := filter_subset _ _
      have hit : ∀ a ∈ C, ∃ x ∈ W, x ∈ H a := by
        intro a ha
        obtain ⟨x,hx,hxw⟩ := not_disjoint_iff.mp (mem_filter.mp ha).2
        exact ⟨x,hxw,hx⟩
      obtain ⟨x,_,G,subg,hg,bg,hx⟩ := spread_pick C hC W (fun a x => x ∈ H a) hit
      have short (a) (ha : a ∈ G) : ((H a).erase x).card = h-1 := by
        rw [card_erase_of_mem (hx a ha),(hc a (subC (subg ha))).1]
      obtain ⟨S,L,subl,hl,bl,val⟩ :=
        spread_set G hg (fun a => (H a).erase x) (h-1) short
      have ft : ∀ a ∈ L, H a = insert x S := by
        intro a ha
        rw [← val a ha,insert_erase (hx a (subl ha))]
      have subL : L ⊆ B := subl.trans (subg.trans subC)
      have sl := size L subL hl (insert x S) ft
      have cl := spread_pos L hl (Q ∪ insert x S) (spread_same B L subL Q (insert x S) H hs ft)
      rw [sl] at cl
      obtain ⟨a,ha⟩ := hg
      have hpos : 0 < (H a).card := card_pos.mpr ⟨x,hx a ha⟩
      rw [(hc a (subC (subg ha))).1] at hpos
      calc
        C.card ≤ W.card * G.card := bg
        _ ≤ (8*d*d) * (n^(h-1) * n^(Q.card+h)) :=
          Nat.mul_le_mul hw (bl.trans (Nat.mul_le_mul_left _ cl))
        _ = _ := by rw [← pow_add, show h-1+(Q.card+h) = d-1 by omega]
    rw [not_nonempty_iff_eq_empty.mp hC,card_empty]
    exact Nat.zero_le _
  have second : A.card ≤ 3*d*d*n^(d-1) := by
    by_cases hA : A.Nonempty
    · have subA : A ⊆ B := filter_subset _ _
      obtain ⟨T,G,subg,hg,bg,ft⟩ :=
        spread_set A hA H h (fun a ha => (hc a (subA ha)).1)
      have subG : G ⊆ B := subg.trans subA
      have near : ∀ a ∈ G, ∃ x ∈ Q ∪ T, Nat.dist (pos a x) (pos b x) ≤ d := by
        intro a ha
        by_contra! far
        refine hfail ⟨a,subG ha,(mem_filter.mp (subg ha)).2,?_⟩
        rw [ft a ha]
        exact far
      have cap := spread_close G hg (Q ∪ T) b d (spread_same B G subG Q T H hs ft) near
      rw [size G subG hg T ft] at cap
      have bd : (Q.card+h)*(2*d+1) ≤ 3*d*d := by
        calc
          _ ≤ d*(3*d) := Nat.mul_le_mul (by omega) (by omega)
          _ = _ := by ring
      calc
        A.card ≤ n^h * ((Q.card+h)*((2*d+1)*n^(Q.card+h-1))) :=
          bg.trans (Nat.mul_le_mul_left _ cap)
        _ = (Q.card+h)*(2*d+1)*n^(h+(Q.card+h-1)) := by rw [pow_add]; ring
        _ ≤ 3*d*d*n^(d-1) := Nat.mul_le_mul bd (Nat.pow_le_pow_right hn (by omega))
    rw [not_nonempty_iff_eq_empty.mp hA,card_empty]
    exact Nat.zero_le _
  rw [show 8*d*d*n^(d-1) = 8*(d*d*n^(d-1)) by ring] at first
  rw [show 3*d*d*n^(d-1) = 3*(d*d*n^(d-1)) by ring] at second
  rw [show 64*d*d*n^(d-1) = 64*(d*d*n^(d-1)) by ring] at big
  omega

end UBound

namespace UBound
open Finset

end UBound

open Finset UBound

theorem ulam_extend_center {n d h : ℕ} (F B : Fam n) (Q : Pool n) (H : Word n → Pool n)
    (hd : 0 < d) (hn : 0 < n) (eq : Q.card + 2*h = d)
    (hc : ∀ a ∈ B, (H a).card = h ∧ Disjoint (H a) Q)
    (hs : ∀ a ∈ B, ∀ b ∈ B, Same a b (univ \ (Q ∪ H a ∪ H b)))
    (big : 64*d*d*n^(d-1) < B.card) (sub : B ⊆ F) (anti : Anti F d) :
    ∃ b : Word n, ∀ a ∈ F, UBound.dist a b (univ \ Q) ≤ h := by
  obtain ⟨f,hf⟩ := card_pos.mp ((Nat.zero_le _).trans_lt big)
  have miss : ∀ x ∈ univ \ Q, ∀ y ∈ univ \ Q, ∀ z ∈ univ \ Q,
      ∃ a ∈ B, x ∉ H a ∧ y ∉ H a ∧ z ∉ H a := by
    intro x _ y _ z _
    have lim : ({x,y,z} : Pool n).card ≤ 8*d*d := by
      have short : ({x,y,z} : Pool n).card ≤ 3 := by
        have first := card_insert_le x ({y,z} : Pool n)
        have second := card_insert_le y ({z} : Pool n)
        rw [card_singleton] at second
        omega
      have sq : 0 < d*d := Nat.mul_pos hd hd
      rw [mul_assoc]
      omega
    obtain ⟨a,ha,dis,_⟩ := spread B Q H hd hn eq hc hs big {x,y,z} lim f
    exact ⟨a,ha,disjoint_left.mp dis.symm (by simp),
      disjoint_left.mp dis.symm (by simp),disjoint_left.mp dis.symm (by simp)⟩
  obtain ⟨b,center⟩ := glue B H Q hs miss
  have fb : UBound.dist f b (univ \ Q) ≤ h := by
    have same : Same f b ((univ \ Q) \ H f) :=
      (center f hf).mono (by intro i hi; simp at hi ⊢; tauto)
    exact (dist_le same).trans (hc f hf).1.le
  refine ⟨b,?_⟩
  intro a ha
  have ab : UBound.dist a b (univ \ Q) ≤ 2*d := by
    have af : UBound.dist a f (univ \ Q) ≤ d :=
      (dist_mono a f (subset_univ _)).trans (dist_of_lcs (anti a ha f (sub hf)))
    exact (dist_triangle a f b _).trans (by omega)
  obtain ⟨W,ws,bound,exactW,_⟩ := ulam_distance_witness ab
  have lim : W.card ≤ 8*d*d := by
    have dd : d ≤ d*d := by simpa using Nat.mul_le_mul_left d hd
    rw [mul_assoc]
    omega
  obtain ⟨c,hc',dis,far⟩ := spread B Q H hd hn eq hc hs big W lim a
  have budget := off_bound (dist_of_lcs (anti c (sub hc') a ha)) far
  rw [card_union_of_disjoint (hc c hc').2.symm, (hc c hc').1] at budget
  have incl : W ⊆ univ \ (Q ∪ H c) := by
    intro x hx
    have nq := (mem_sdiff.mp (ws hx)).2
    have nh := disjoint_left.mp dis.symm hx
    exact mem_sdiff.mpr ⟨mem_univ _,fun hmem => (mem_union.mp hmem).elim nq nh⟩
  have tri := dist_triangle a c b W
  rw [dist_symm a c,dist_zero ((center c hc').mono incl),add_zero] at tri
  have le := tri.trans (dist_mono c a incl)
  omega
