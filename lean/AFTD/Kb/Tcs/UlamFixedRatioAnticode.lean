import AFTD.Prelude
import AFTD.Kb.Tcs.UlamBlockOrdersMeet
import AFTD.Kb.Tcs.UlamSpreadOrdersLoss
import AFTD.Kb.Tcs.UlamLinearAnticode
import AFTD.Kb.Tcs.UlamSliceContraction
import AFTD.Kb.Tcs.UlamLocalLinear
import AFTD.Kb.Tcs.UlamSupportStability
import AFTD.Kb.Tcs.UlamSpreadOrdersMeet
import AFTD.Kb.Tcs.UlamTransitiveChartCount
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamTransitiveSqrt
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamSqrtConcentration
import AFTD.Kb.Tcs.UlamCommonOrderCore

/-!
# ulam_fixed_ratio_anticode

Topic: combinatorics   Node: 5a335e611334

Provenance: original. Related work: IN-3772. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. Fixed-ratio form of OP-4544 in the direction of Section 6 Problem 2 of arXiv:2612.40620. The earlier ulam_linear_anticode only covers d≤t/4096 for large t. See state/campaigns/ulam_anticode_conjecture/fixed-ratios.md.

For every natural number R there is a natural number T such that for all natural n,t,d with n=d+t, d≤R*t and t≥T, the following holds. Let F be a finite set of permutations of n labels with Ulam diameter at most d, meaning that each pair agrees in relative order on at least t labels. If F has at least n falling d members, then there exist a set Q of exactly d free labels and a permutation b such that F equals cylinder b Q, the full family of all permutations agreeing with b in relative order on the t labels outside Q. Permutations map positions to labels.
-/

namespace URepair
open UBound Finset USlice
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

end URepair

namespace URepair
open UBound Finset USlice

lemma sendfar {n k : ℕ} (a z : Word n) (V D : Pool n) (vd : Disjoint V D)
    (room : 2*k < V.card) :
    ∃ c : Word n, Same a c (univ \ D) ∧
      ∀ x ∈ D, ¬Close (rk c V x) (rk z V x) k := by
  let key (x : Fin n) : ℕ :=
    if x ∈ D then (if rk z V x ≤ k then n+1 else 0) else pos a x + 1
  obtain ⟨c,ord⟩ := UChart.realizing key
  have rest (x : Fin n) (hx : x ∉ D) : key x = pos a x + 1 := by
    simp only [key,if_neg hx]
  have inc (x : Fin n) (hx : x ∉ D) (y : Fin n) (hy : y ∉ D)
      (lt : pos a x < pos a y) : pos c x < pos c y := by
    apply ord x y
    rw [rest x hx,rest y hy]
    omega
  refine ⟨c,?_,?_⟩
  · intro x hx y hy
    have xd := (mem_sdiff.mp hx).2
    have yd := (mem_sdiff.mp hy).2
    refine ⟨inc x xd y yd,?_⟩
    intro h
    by_contra! ge
    have ne : pos a y ≠ pos a x := fun e => h.ne (congrArg (pos c) (pos_inj a e).symm)
    exact h.asymm (inc y yd x xd (lt_of_le_of_ne ge ne))
  intro x hx close
  unfold Close at close
  by_cases low : rk z V x ≤ k
  · have last : key x = n+1 := by simp only [key,if_pos hx,if_pos low]
    have before (y : Fin n) (hy : y ∈ V) : pos c y < pos c x := by
      apply ord y x
      rw [rest y (disjoint_left.mp vd hy),last]
      exact Nat.succ_lt_succ (a.symm y).isLt
    have high : rk c V x = V.card := by
      unfold rk
      rw [filter_true_of_mem before]
    omega
  have first : key x = 0 := by simp only [key,if_pos hx,if_neg low]
  have after (y : Fin n) (hy : y ∈ V) : ¬ pos c y < pos c x := by
    have lt : pos c x < pos c y := by
      apply ord x y
      rw [first,rest y (disjoint_left.mp vd hy)]
      exact Nat.succ_pos _
    exact lt.asymm
  have zero : rk c V x = 0 := by
    unfold rk
    rw [filter_false_of_mem after,card_empty]
  omega

end URepair

namespace URepair
open Finset UBound USlice

lemma pind {n s : ℕ} (F : Fam n) (fn : F.Nonempty) (D : Word n → Pool n)
    (small : ∀ a ∈ F, (D a).card ≤ s) :
    ∃ T : Pool n, ∃ H ⊆ F, F.card ≤ 2^(s+1)*(n+1)^(2*s)*H.card ∧
      (∀ a ∈ H, D a = T) ∧ ∀ a ∈ H, ∀ b ∈ H, Same a b (univ \ T) → a = b := by
  classical
  obtain ⟨m, G, gf, gn, cost, size⟩ := UBound.pinNat F fn (fun a => (D a).card)
  have ms : m ≤ s := by
    obtain ⟨a, ha⟩ := gn
    exact (size a ha).symm.le.trans (small a (gf ha))
  have into (a) (ha : a ∈ G) : D a ∈ (univ : Pool n).powersetCard m :=
    mem_powersetCard.mpr ⟨subset_univ _, size a ha⟩
  have fee : ((univ : Pool n).powersetCard m).card ≤ (n+1)^s := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact (Nat.choose_le_pow n m).trans ((Nat.pow_le_pow_left (Nat.le_succ n) m).trans
      (Nat.pow_le_pow_right (Nat.succ_pos n) ms))
  obtain ⟨T, tm, P, pg, pn, charge, fixed⟩ := UBound.pin G gn D _ into fee
  have ts : T.card ≤ s := (mem_powersetCard.mp tm).2.le.trans ms
  have rank (a : Word n) (_ : a ∈ P) (x : Fin n) (_ : x ∈ T) :
      rk a univ x ∈ range (n+1) := by
    unfold rk
    rw [count_preceding]
    exact mem_range.mpr ((a.symm x).isLt.trans (Nat.lt_succ_self n))
  obtain ⟨H, hp, _, price, val⟩ := UBound.pinVals P pn T (fun a => rk a univ)
    (fun _ => range (n+1)) (n+1) rank (fun _ _ => (card_range _).le)
  refine ⟨T, H, hp.trans (pg.trans gf), ?_, fun a ha => fixed a (hp ha), ?_⟩
  · have bound : P.card ≤ (n+1)^s * H.card :=
      price.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos n) ts))
    calc
      _ ≤ 2^(m+1) * G.card := cost
      _ ≤ 2^(s+1) * ((n+1)^s * ((n+1)^s * H.card)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
          (charge.trans (Nat.mul_le_mul_left _ bound))
      _ = _ := by rw [two_mul s, pow_add (n+1) s s]; ring
  intro a ha b hb same
  refine UBound.fill a b T same ?_
  intro x hx
  have eq : rk a univ x = rk b univ x := val a ha b hb x hx
  unfold rk at eq
  rwa [count_preceding, count_preceding] at eq

end URepair

namespace URepair
open UBound Finset USlice
open scoped Classical

noncomputable def danger {n : ℕ} (V : Pool n) (z : Word n) (k : ℕ) (a : Word n) :=
  (univ \ V).filter fun x => Close (rk a V x) (rk z V x) (2*k)

lemma manynear {n d t k s : ℕ} (V : Pool n) (F : Fam n) (z : Word n)
    (dn : n=d+t) (vt : V.card = t) (kp : 0 < k) (cost : 32*k*d ≤ t*s)
    (fix : Uniform F V) (sp : Spread F V t) :
    4*(F.filter fun a => s < (danger V z k a).card).card ≤ F.card := by
  let X := univ \ V
  have xd : X.card = d := by
    unfold X
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  let G (x : Fin n) := F.filter fun a => Close (rk a V x) (rk z V x) (2*k)
  have each (x : Fin n) (hx : x ∈ X) : t*(G x).card ≤ 8*k*F.card :=
    USlice.single V V F x (rk z V x) (Subset.refl V) (by omega) kp fix sp (mem_sdiff.mp hx).2
  have inc : ∑ a ∈ F, (danger V z k a).card = ∑ x ∈ X, (G x).card := by
    simp only [danger, X, G, card_filter]
    exact sum_comm
  let Y := F.filter fun a => s < (danger V z k a).card
  change 4*Y.card ≤ F.card
  by_cases yn : Y.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp yn]
  have dp : 0 < d := by
    obtain ⟨a, ha⟩ := id yn
    have sub : danger V z k a ⊆ X := filter_subset _ _
    have big : s < (danger V z k a).card := (mem_filter.mp ha).2
    exact (Nat.zero_le s).trans_lt ((big.trans_le (card_le_card sub)).trans_eq xd)
  have tp : 0 < t := Nat.pos_of_mul_pos_right
    ((Nat.mul_pos (Nat.mul_pos (by decide : 0 < 32) kp) dp).trans_le cost)
  have low (a : Word n) (ha : a ∈ Y) : 32*k*d < t*(danger V z k a).card :=
    cost.trans_lt (Nat.mul_lt_mul_of_pos_left (mem_filter.mp ha).2 tp)
  have strict : (4*Y.card)*(8*k*d) < F.card*(8*k*d) := by
    calc
      _ = ∑ _a ∈ Y, 32*k*d := by rw [sum_const, smul_eq_mul]; ring
      _ < ∑ a ∈ Y, t*(danger V z k a).card := sum_lt_sum_of_nonempty yn low
      _ ≤ ∑ a ∈ F, t*(danger V z k a).card := sum_le_sum_of_subset (filter_subset _ _)
      _ = ∑ x ∈ X, t*(G x).card := by rw [← mul_sum, inc, mul_sum]
      _ ≤ ∑ _x ∈ X, 8*k*F.card := sum_le_sum each
      _ = X.card * (8*k*F.card) := by simp
      _ = _ := by rw [xd]; ring
  exact (Nat.lt_of_mul_lt_mul_right strict).le

end URepair

namespace URepair
open UBound Finset USlice UThick
open scoped Classical

lemma breaks {n d t k s : ℕ} (a z c : Word n) (V : Pool n) (dn : n = d+t)
    (vt : V.card = t) (kp : 0 < k) (bad : ¬Same a z V)
    (small : (danger V z k a).card ≤ s) (safe : ¬Regular V V ∅ k a z)
    (still : Same a c (univ \ danger V z k a))
    (far : ∀ x ∈ danger V z k a, ¬Close (rk c V x) (rk z V x) (2*(s+k))) :
    ulam_lcs n c z < t := by
  by_contra! big
  obtain ⟨J,sub,dc,agree⟩ := deletion c z univ
  let M := univ \ J
  have mc : t ≤ M.card := by
    have lim := dist_of_lcs (d := d) (a := c) (b := z) (by omega)
    unfold M
    rw [card_sdiff_of_subset sub,card_univ,Fintype.card_fin]
    omega
  let D := danger V z k a
  have vd : Disjoint V D := disjoint_left.mpr fun _ h hx =>
    (mem_sdiff.mp (mem_filter.mp hx).1).2 h
  have vs : V ⊆ univ \ D := fun _ hx => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp vd hx⟩
  have co := still.mono vs
  have vmiss : ¬V ⊆ M := fun h => bad (co.trans (agree.mono h))
  let Y := M \ V
  have lose : (V \ M).card ≤ Y.card := by
    have a1 := card_sdiff_add_card_inter M V
    have a2 := card_sdiff_add_card_inter V M
    rw [inter_comm V M] at a2
    unfold Y
    omega
  have pos : 0 < Y.card := by
    obtain ⟨x,hx,xm⟩ := not_subset.mp vmiss
    exact (card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,xm⟩⟩).trans_le lose
  let T := Y \ D
  have tc : Y.card ≤ T.card+s := by
    have split := card_sdiff_add_card_inter Y D
    have few := (card_le_card (show Y ∩ D ⊆ D from inter_subset_right)).trans small
    unfold T
    omega
  have close (x) (hx : x ∈ Y) : Close (rk c V x) (rk z V x) Y.card := by
    have left := UPacket.match_rank (S := V) agree (mem_sdiff.mp hx).1
    have right := UPacket.match_rank (S := V) agree.symm (mem_sdiff.mp hx).1
    have ct := card_sdiff_add_card_inter V M
    rw [inter_comm V M] at ct
    change _ + (M ∩ V).card ≤ _ at left right
    unfold Close
    omega
  have long : k ≤ T.card ∧ (V \ M).card ≤ 4*T.card := by
    by_cases hit : ∃ x ∈ Y, x ∈ D
    · obtain ⟨x,hx,xd⟩ := hit
      have u := close x hx
      have v := far x xd
      unfold Close at u v
      omega
    have eq : T = Y := by
      apply Subset.antisymm sdiff_subset
      exact fun x hx => mem_sdiff.mpr ⟨hx,fun h => hit ⟨x,hx,h⟩⟩
    obtain ⟨x,hx⟩ := card_pos.mp pos
    have f := close x hx
    have xt : x ∈ T := by rw [eq]; exact hx
    have rkEq := rank_same (x := x) still vs (mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp xt).2⟩)
    have near : ¬Close (rk a V x) (rk z V x) (2*k) := by
      intro h
      exact hit ⟨x,hx,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩,h⟩⟩
    rw [rkEq] at near
    unfold Close at f near
    rw [eq]
    omega
  have tv : Disjoint V T := disjoint_left.mpr fun _ h hx =>
    (mem_sdiff.mp (mem_sdiff.mp hx).1).2 h
  have keep : V \ (V \ M) ⊆ M := by
    intro x hx
    by_contra h
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
  refine safe ⟨T,tv,long.1,by simp,V \ M,sdiff_subset,long.2,?_⟩
  have smallT : T ⊆ univ \ D := sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
  exact (still.mono (union_subset (sdiff_subset.trans vs) smallT)).trans
    (agree.mono (union_subset keep (sdiff_subset.trans sdiff_subset)))
end URepair

open UBound Finset USlice UThick URepair

lemma URepair.exclusion {n d t k s : ℕ} (dn : n = d+t)
    (V : Pool n) (v z : Word n) (vt : V.card = t) (outside : ¬Same z v V)
    (kp : 0 < k) (cost : 2^13*d ≤ t*k) (budget : 32*k*d ≤ t*s) (room : 4*(s+k) < t) :
    n.descFactorial d ≤ 2^(s+2)*(n+1)^(2*s) *
      ((cylinder v (univ \ V)).filter fun c => ulam_lcs n c z < t).card := by
  classical
  let G := cylinder v (univ \ V)
  have fixed (a) (ha : a ∈ G) : Same a v V := by simpa using mem_cylinder.mp ha
  have same : Uniform G V := fun a ha b hb => (fixed a ha).trans (fixed b hb).symm
  have sp : Spread G V t := by rw [← vt]; exact URepair.cylinder_spread v V
  have size : G.card = n.descFactorial d := by
    unfold G
    rw [card_cylinder,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      show n-V.card = d by omega]
  let D := danger V z k
  let A := G.filter fun a => s < (D a).card
  let B := G.filter fun a => Regular V V ∅ k a z
  have ac : 4*A.card ≤ G.card := manynear V G z dn vt kp budget same sp
  have bc : 8*B.card ≤ G.card := regular_bound G V V ∅ z (Subset.refl V)
    (show n ≤ V.card + d by omega) kp cost same sp (by simp)
  let F := G \ (A ∪ B)
  have len : G.card ≤ 2*F.card := by
    have sub := card_le_card (show G ∩ (A ∪ B) ⊆ A ∪ B from inter_subset_right)
    have lim := card_union_le A B
    have := card_sdiff_add_card_inter G (A ∪ B)
    unfold F
    omega
  have fn : F.Nonempty := by
    have pos : 0 < n.descFactorial d := Nat.descFactorial_pos.mpr (by omega)
    exact card_pos.mp (by omega)
  have fg : F ⊆ G := sdiff_subset
  have small (a) (ha : a ∈ F) : (D a).card ≤ s := le_of_not_gt fun h =>
    (mem_sdiff.mp ha).2 (mem_union_left _ (mem_filter.mpr ⟨fg ha,h⟩))
  obtain ⟨T,H,hf,bd,pins,inj⟩ := pind F fn D small
  let Z := G.filter fun c => ulam_lcs n c z < t
  have move (a : Word n) : ∃ c : Word n, a ∈ H → c ∈ Z ∧ Same a c (univ \ T) := by
    by_cases ah : a ∈ H
    swap
    · exact ⟨a,fun h => (ah h).elim⟩
    have af := hf ah
    have ag := fg af
    have vd : Disjoint V (D a) := disjoint_left.mpr fun _ h hx =>
      (mem_sdiff.mp (mem_filter.mp hx).1).2 h
    obtain ⟨c,co,far⟩ := sendfar (k := 2*(s+k)) a z V (D a) vd (by omega)
    have cg : c ∈ G := by
      have sub : V ⊆ univ \ D a := fun _ hx => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp vd hx⟩
      apply mem_cylinder.mpr
      simpa using (co.symm.mono sub).trans (fixed a ag)
    have avoid : ¬ Regular V V ∅ k a z := fun h =>
      (mem_sdiff.mp af).2 (mem_union_right _ (mem_filter.mpr ⟨ag,h⟩))
    have bad : ¬ Same a z V := fun h => outside (h.symm.trans (fixed a ag))
    have miss := breaks a z c V dn vt kp bad (small a af) avoid co far
    exact ⟨c,fun _ => ⟨mem_filter.mpr ⟨cg,miss⟩,by rwa [← pins a ah]⟩⟩
  choose f ok using move
  have into : H.card ≤ Z.card := by
    refine card_le_card_of_injOn f (fun a ha => (ok a ha).1) ?_
    intro a ha b hb eq
    have h := (ok a ha).2
    rw [eq] at h
    exact inj a ha b hb (h.trans (ok b hb).2.symm)
  calc
    _ = G.card := size.symm
    _ ≤ 2*F.card := len
    _ ≤ 2*(2^(s+1)*(n+1)^(2*s)*H.card) := Nat.mul_le_mul_left _ bd
    _ = 2^(s+2)*(n+1)^(2*s)*H.card := by rw [pow_succ 2 (s+1)]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ into

namespace UFixed
open UBound Finset USlice

lemma strongMax {n t d J w : ℕ} (dn : n = d+t) (F : Fam n) (W : Pool n)
    (wt : W.card = t) (wp : 0 < w) (cost : 2*w ≤ t) (fixed : Uniform F W)
    (big : n.descFactorial d < 2^J*F.card) :
    ∃ G ⊆ F, G.Nonempty ∧ ∃ A : Pool n, W ⊆ A ∧ A.card ≤ t+J ∧
      Uniform G A ∧ Spread G A w ∧ n.descFactorial (n-A.card) ≤ 2^J * G.card := by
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
  have split := Nat.descFactorial_mul_descFactorial (n := n) (k := n-A.card) (m := d)
    (by omega)
  rw [show n-(n-A.card) = A.card by omega, show d-(n-A.card) = A.card-t by omega] at split
  have factor : (2*w)^(A.card-t) ≤ A.card.descFactorial (A.card-t) := by
    refine le_trans ?_ (Nat.pow_sub_le_descFactorial _ _)
    exact Nat.pow_le_pow_left (by omega) _
  refine ⟨G, gf, gn, A, wa, ?_, uni, ?_, ?_⟩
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
    by_contra! lt
    apply big.not_ge
    calc
      2^J*F.card ≤ 2^(A.card-t)*(w^(A.card-t)*G.card) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) base
      _ = (2*w)^(A.card-t)*G.card := by rw [mul_pow, mul_assoc]
      _ ≤ A.card.descFactorial (A.card-t) * n.descFactorial (n-A.card) :=
        Nat.mul_le_mul factor ambient
      _ = n.descFactorial d := split
  · intro H hg T dis co
    have extend := best (hg.trans gf) (wa.trans subset_union_left) co
    have sum : (A ∪ T).card-t = (A.card-t)+T.card := by
      rw [card_union_of_disjoint dis]
      omega
    rw [sum, pow_add, mul_assoc] at extend
    exact Nat.le_of_mul_le_mul_left extend (Nat.pow_pos wp)
  have pay : w^(A.card-t) ≤ A.card.descFactorial (A.card-t) :=
    (Nat.pow_le_pow_left (show w ≤ 2*w by omega) _).trans factor
  apply Nat.le_of_mul_le_mul_left _ (show 0 < w^(A.card-t) from Nat.pow_pos wp)
  calc
    _ ≤ A.card.descFactorial (A.card-t) * n.descFactorial (n-A.card) :=
      Nat.mul_le_mul_right _ pay
    _ = n.descFactorial d := split
    _ ≤ 2^J * F.card := big.le
    _ ≤ 2^J * (w^(A.card-t)*G.card) := Nat.mul_le_mul_left _ base
    _ = _ := mul_left_comm _ _ _

end UFixed

namespace UFixed
open Finset UBound USlice
open scoped Classical

def Strong {n : ℕ} (F : Fam n) (W : Pool n) (t J w : ℕ) (a : Word n) : Prop :=
  ∃ G ⊆ F, a ∈ G ∧ ∃ A : Pool n, W ⊆ A ∧ A.card ≤ t+J ∧ Uniform G A ∧ Spread G A w ∧ n.descFactorial (n-A.card) ≤ 2^J * G.card

lemma strongCert {n t d J w P Z : ℕ} (dn : n = d+t) (F : Fam n) (W : Pool n)
    (wt : W.card = t) (wp : 0 < w) (cost : 2*w ≤ t) (cheap : Z*P ≤ 2^J)
    (splitF : ∀ D ⊆ F, D.Nonempty → ∃ H ⊆ D, D.card ≤ P*H.card ∧ Uniform H W) :
    ∃ C ⊆ F, Z * (F \ C).card ≤ n.descFactorial d ∧
      ∀ a ∈ C, Strong F W t J w a := by
  let C := F.filter (Strong F W t J w)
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
  obtain ⟨G,gh,⟨a,ha⟩,A,wa,size,fix,sp,dense⟩ := strongMax dn H W wt wp cost uniform score
  exact (mem_sdiff.mp (hd (gh ha))).2 (mem_filter.mpr ⟨df (hd (gh ha)),G,gh.trans (hd.trans df),
    ha,A,wa,size,fix,sp,dense⟩)

end UFixed

namespace UFixed
open UBound Finset USlice

lemma endpair {n t d u w J L m r k : ℕ} (dn : n=d+t)
    (A B W : Pool n) (F G : Fam n) (a b z : Word n) (ha : a ∈ F) (hb : b ∈ G)
    (wa : W ⊆ A) (wb : W ⊆ B) (wt : W.card = t)
    (ac : A.card ≤ t+J) (bc : B.card ≤ t+J)
    (na : UBound.dist z a W ≤ u) (nb : UBound.dist z b W ≤ u)
    (space : 2*u+3*J+2 ≤ L) (side : 2^14*J*(3*J+3) ≤ w) (wp : 0<w)
    (ml : 2*L ≤ m) (room : 12*d*L ≤ m*w) (log : 8*(t+1) ≤ 2^L)
    (sm : 6*L*(512*r) ≤ w) (lg : 12*m*(512*r)+2*J ≤ d)
    (width : n < 2^r) (kl : 6*k ≤ L)
    (price : 8*(t+1)*m.choose k*2^L ≤ k.factorial)
    (fa : Uniform F A) (sf : Spread F A w) (fd : n.descFactorial (n-A.card) ≤ 2^J*F.card)
    (gb : Uniform G B) (sg : Spread G B w) (gd : n.descFactorial (n-B.card) ≤ 2^J*G.card)
    (cross : ∀ c ∈ F, ∀ e ∈ G, t ≤ ulam_lcs n c e) :
    ∃ M ⊆ A ∩ B, t ≤ M.card ∧ Same a b M := by
  have ab : UBound.dist a b W ≤ 2*u := by
    have az : UBound.dist a z W ≤ u := by rw [UBound.dist_symm]; exact na
    exact (UBound.dist_triangle a z b W).trans (by omega)
  obtain ⟨D,dw,dc,co⟩ := deletion a b W
  let Q := W \ D
  have qi : Q ⊆ A ∩ B := sdiff_subset.trans (subset_inter wa wb)
  have qc : Q.card = t - D.card := by unfold Q; rw [card_sdiff_of_subset dw,wt]
  have meet : t ≤ (A ∩ B).card := wt.symm.le.trans (card_le_card (subset_inter wa wb))
  have ia := card_le_card (show A ∩ B ⊆ A from inter_subset_left)
  have ua := card_le_card (show A ⊆ A ∪ B from subset_union_left)
  have total := card_union_add_card_inter A B
  have left : (A \ B).card ≤ J := by
    have := card_sdiff_add_card_inter A B
    omega
  have right : (B \ A).card ≤ J := by
    have cnt := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at cnt
    omega
  have charge (p q : ℕ) (hp : p ≤ J) (hq : q ≤ J) :
      2^14*p*(q+2*(J+1)+(0+1)) ≤ w*(0+1)^2 := by
    rw [show w*(0+1)^2 = w by ring]
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) (by omega)) side
  let X := (univ : Pool n) \ (A ∪ B)
  have xc : X.card = n - (A ∪ B).card := by
    unfold X
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  have xd : X.card ≤ d := by omega
  have room' : 12*X.card*L ≤ m*w :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ xd)).trans room
  have price' : 8*(Q.card+1)*m.choose k*2^L ≤ k.factorial :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (show 8*(Q.card+1) ≤ 8*(t+1) by omega))).trans price
  have pw : 2^J ≤ 2^L := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨M,ms,sz,ok⟩ := ulam_block_orders_meet (g := 0) (h := 2*(J+1))
    (L := L) (w := w) (m := m) (r := r) (k := k) dn A B Q X F G a b ha hb
    meet (by omega) rfl qi co (by omega) (by omega)
    (charge _ _ right left) (charge _ _ left right)
    (by omega) wp ml room' (by omega) sm (by omega) (by omega) kl price'
    fa sf (fd.trans (Nat.mul_le_mul_right _ pw))
    gb sg (gd.trans (Nat.mul_le_mul_right _ pw)) cross
  exact ⟨M,ms,by omega,ok⟩

end UFixed

namespace UFixed
open Finset UBound USlice

lemma midcontract {n t d r k J w : ℕ} (dn : n = d+t) (log : n < 2^r)
    (width : 8*k ≤ t) (kp : 0 < k) (cost : 2592*(J+8*k) ≤ (4*k)*(4*k))
    (cheapn : n+1 ≤ 2^(4*k)) (wp : 0 < w) (cap : 2^13*d ≤ w*k)
    (price : 2^12*(3*J+8*k+2)^2*(w+16*d) ≤ w^2*k^2)
    (F C : Fam n) (anti : Anti F d) (_cf : C ⊆ F) (big : n.descFactorial d ≤ 2*C.card)
    (W : Pool n) (wt : W.card = t) (ready : ∀ a ∈ C, Ready F W t J w a) :
    ∃ V : Pool n, V.card = t ∧ ∃ z : Word n, ∀ b ∈ C, UBound.dist z b V ≤ 8*k+1+8*k*r := by
  have val : 0 < n.descFactorial d := Nat.descFactorial_pos.mpr (by omega)
  have cn : C.Nonempty := card_pos.mp (by omega)
  let l := t-8*k
  have tl : t = l+8*k := by unfold l; omega
  -- Both rows in each comparison need an assigned support.
  obtain ⟨G,gc,gn,S,j,sz,uni,stop,high⟩ := focus (show l ≤ n by omega) cn
  obtain ⟨z,zg⟩ := gn
  have cover : UCost.Hit C l S z := by
    intro b hb
    obtain ⟨H,hf,bh,A,wa,ac,same,sp⟩ := ready b hb
    refine secondhit (k := 4*k) A S G z b zg uni sz ac (by omega) (by omega)
      (by omega) cheapn stop ?_
    intro q hq
    obtain ⟨K,kf,qk,B,wb,bc,same',sp'⟩ := ready q (gc hq)
    have meet : t ≤ (A ∩ B).card := wt.symm.le.trans (card_le_card (subset_inter wa wb))
    have cross (c : Word n) (hc : c ∈ H) (e : Word n) (he : e ∈ K) :
        t ≤ ulam_lcs n c e := by
      have := anti c (hf hc) e (kf he)
      omega
    obtain ⟨L, ls, large, agree⟩ := ulam_spread_orders_loss dn A B H K b q bh qk
      ac bc meet wp kp cap price same same' sp sp' cross
    exact ⟨L, ls.trans inter_subset_left, large, agree⟩
  obtain ⟨V,vt,endbd⟩ := getorder dn (show t ≤ 2^r by omega) tl C C G (Subset.refl C)
    big S sz uni z cover high
  exact ⟨V,vt,z,endbd⟩

end UFixed

namespace UFixed
open UBound Finset USlice
lemma paybudget {M p c t u B : ℕ} (high : 2*t+1 ≤ B)
    (Z : ℕ) (ze : Z = (t+1)*B) (ut : u ≤ t)
    (cap : Z*M ≤ Z*p + (t-u)*M) (loss : Z*(p-c) ≤ M) :
    B*(M-c) ≤ M ∧ (2*t)*M ≤ (2*t+1)*c ∧ ∀ v < u, Z*M ≤ Z*c+(t-v)*M := by
  have all : Z*M ≤ Z*c + ((t-u)+1)*M := by
    have up := Nat.mul_le_mul_left Z (show p ≤ c + (p-c) by omega)
    rw [mul_add] at up
    rw [add_mul,one_mul]
    omega
  have g := Nat.mul_le_mul_right M (show t-u+1 ≤ t+1 by omega)
  have lim : B*(M-c) ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < t+1 by omega)
    rw [← mul_assoc,← ze,Nat.mul_sub]
    omega
  refine ⟨lim,?_,?_⟩
  · have h := (Nat.mul_le_mul_right (M-c) high).trans lim
    rw [Nat.mul_sub,add_mul (2*t) 1 M,one_mul] at h
    omega
  intro v vu
  exact all.trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (by omega)))
end UFixed

namespace UFixed
open UBound Finset USlice

lemma close_all {n t d U w J L m r k h s B : ℕ} (dn : n=d+t) (ht : 4 ≤ t)
    (hp : 0 < h) (cost : 2^13*d ≤ t*h) (budget : 32*h*d ≤ t*s) (rp : 4*(s+h) < t)
    (excl : 2^(s+2)*(n+1)^(2*s) < B)
    (space : 2*U+3*J+2 ≤ L) (side : 2^14*J*(3*J+3) ≤ w) (wp : 0<w)
    (ml : 2*L ≤ m) (room : 12*d*L ≤ m*w) (log : 8*(t+1) ≤ 2^L)
    (sm : 6*L*(512*r) ≤ w) (lg : 12*m*(512*r)+2*J ≤ d)
    (width : n < 2^r) (kl : 6*k ≤ L)
    (price : 8*(t+1)*m.choose k*2^L ≤ k.factorial)
    (stab : 2^54*(128*J^2)^6 < t)
    (F : Fam n) (anti : Anti F d) (W : Pool n) (wt : W.card = t)
    (big : n.descFactorial d ≤ F.card) (C : Fam n) (cf : C ⊆ F)
    (large : (2*t)*n.descFactorial d ≤ (2*t+1)*C.card)
    (tiny : B*(n.descFactorial d-C.card) ≤ n.descFactorial d)
    (z : Word n) (near : ∀ b ∈ C, UBound.dist z b W ≤ U)
    (ready : ∀ a ∈ C, Strong F W t J w a) :
    ∃ (Q : Pool n) (b : Word n), Q.card = d ∧ F = cylinder b Q := by
  classical
  have pick (c : Word n) : ∃ G : Fam n, ∃ A : Pool n, c ∈ C →
      G ⊆ F ∧ c ∈ G ∧ W ⊆ A ∧ A.card ≤ t+J ∧ Uniform G A ∧ Spread G A w ∧
        n.descFactorial (n-A.card) ≤ 2^J*G.card := by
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
      ∃ S ⊆ W ∪ (R c ∩ R e), t ≤ S.card ∧ Same c e S := by
    obtain ⟨gf,cg,wc,cc,uf,sf,df⟩ := valid c hc
    obtain ⟨kf,ek,we,ec,uk,sk,dk⟩ := valid e he
    obtain ⟨S,sub,sz,same⟩ := endpair dn (A c) (A e) W (G c) (G e) c e z cg ek
      wc we wt cc ec (near c hc) (near e he) space side wp ml room log sm lg width kl
      price uf sf df uk sk dk (fun i hi j hj => by
        have := anti i (gf hi) j (kf hj)
        omega)
    refine ⟨S,?_,sz,same⟩
    intro x hx
    by_cases xw : x ∈ W
    · exact mem_union_left _ xw
    obtain ⟨xc,xe⟩ := mem_inter.mp (sub hx)
    exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨xc,xw⟩,mem_sdiff.mpr ⟨xe,xw⟩⟩)
  obtain ⟨V,v,vt,pure⟩ := ulam_support_stability dn C W R wt small stab ht meet large
  have dc : (univ \ V).card = d := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  let Y := cylinder v (univ \ V)
  have cy : C ⊆ Y := fun c hc => mem_cylinder.mpr (by simpa using pure c hc)
  have yc : Y.card = n.descFactorial d := by unfold Y; rw [card_cylinder,dc]
  refine ⟨_,v,dc,eq_of_subset_of_card_le ?_ (yc.le.trans big)⟩
  intro b hb
  apply mem_cylinder.mpr
  rw [show (univ \ (univ \ V) : Pool n) = V by ext x; simp]
  by_contra outside
  have loss := URepair.exclusion dn V v b vt outside hp cost budget rp
  have sub : (Y.filter fun c => ulam_lcs n c b < t) ⊆ Y \ C := by
    intro c hc
    obtain ⟨hy,miss⟩ := mem_filter.mp hc
    refine mem_sdiff.mpr ⟨hy,fun h => ?_⟩
    have := anti c (cf h) b hb
    omega
  have up := loss.trans (Nat.mul_le_mul_left _ (card_le_card sub))
  rw [card_sdiff_of_subset cy,yc] at up
  have mp : 0 < n.descFactorial d := Nat.descFactorial_pos.mpr (by omega)
  have pos := Nat.pos_of_mul_pos_left (mp.trans_le up)
  exact (Nat.mul_lt_mul_of_pos_right excl pos).not_ge (tiny.trans up)
end UFixed

open Finset UBound USlice UFixed

lemma UFixed.tests {n t d U w J L m r k h s B : ℕ} (dn : n=d+t) (ht : 4 ≤ t)
    (hp : 0 < h) (cost : 2^13*d ≤ t*h) (budget : 32*h*d ≤ t*s) (rp : 4*(s+h) < t)
    (excl : 2^(s+2)*(n+1)^(2*s) < B) (high : 2*t+1 ≤ B)
    (wp : 0<w) (wc : 2*w ≤ t) (width : n < 2^r)
    (base : (t+1)*B*(2*t*(t+1))^U ≤ 2^J)
    (stab : 2^54*(128*J^2)^6 < t)
    (space : 2*U+3*J+2 ≤ L) (side : 2^14*J*(3*J+3) ≤ w)
    (ml : 2*L ≤ m) (room : 12*d*L ≤ m*w) (log : 8*(t+1) ≤ 2^L)
    (sm : 6*L*(512*r) ≤ w) (lg : 12*m*(512*r)+2*J ≤ d)
    (kl : 6*k ≤ L) (price : 8*(t+1)*m.choose k*2^L ≤ k.factorial)
    (steps : ∀ u : ℕ, U < u → u ≤ t → ∃ j q : ℕ,
      (t+1)*B*(2*t*(t+1))^u ≤ 2^j ∧ 0 < q ∧ 8*q+1+8*q*r < u ∧
      2592*(j+8*q) ≤ (4*q)*(4*q) ∧ n+1 ≤ 2^(4*q) ∧ 2^13*d ≤ w*q ∧
      2^12*(3*j+8*q+2)^2*(w+16*d) ≤ w^2*q^2)
    (F : Fam n) (anti : Anti F d) (big : n.descFactorial d ≤ F.card) :
    ∃ (Q : Pool n) (b : Word n), Q.card = d ∧ F = cylinder b Q := by
  classical
  let M := n.descFactorial d
  let Z := (t+1)*B
  have step (u : ℕ) (ut : u ≤ t) (P : Fam n) (pf : P ⊆ F)
      (cap : Z*M ≤ Z*P.card + (t-u)*M) (W : Pool n) (wt : W.card = t)
      (a : Word n) (near : ∀ b ∈ P, UBound.dist a b W ≤ u) :
      ∃ (Q : Pool n) (b : Word n), Q.card = d ∧ F = cylinder b Q := by
    induction u using Nat.strong_induction_on generalizing P W a with
    | h u ih =>
      have pick (j : ℕ) (bill : Z*(2*t*(t+1))^u ≤ 2^j) :
          ∃ C ⊆ P, B*(M-C.card) ≤ M ∧ (2*t)*M ≤ (2*t+1)*C.card ∧
          (∀ v < u, Z*M ≤ Z*C.card+(t-v)*M) ∧ ∀ b ∈ C, Strong F W t j w b := by
        obtain ⟨C,cp,loss,ready⟩ := strongCert dn P W wt wp wc bill (local_split P W a wt ht near)
        rw [card_sdiff_of_subset cp] at loss
        obtain ⟨tiny,large,cont⟩ := paybudget high Z rfl ut cap loss
        refine ⟨C,cp,tiny,large,cont,?_⟩
        intro b hb
        obtain ⟨G,gp,rest⟩ := ready b hb
        exact ⟨G,gp.trans pf,rest⟩
      by_cases done : u ≤ U
      · have cheap : Z*(2*t*(t+1))^u ≤ 2^J :=
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) done)).trans base
        obtain ⟨C,cp,tiny,large,_,ready⟩ := pick J cheap
        exact close_all dn ht hp cost budget rp excl space side wp ml room log sm lg width kl
          price stab F anti W wt big C (cp.trans pf) large tiny a
          (fun b hb => (near b (cp hb)).trans done) ready
      obtain ⟨j,q,bill,qp,drop,ct,cn,charge,good⟩ := steps u (by omega) ut
      obtain ⟨C,cp,_,large,cont,ready⟩ := pick j bill
      have half : M ≤ 2*C.card := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*t by omega)
        rw [← mul_assoc]
        exact large.trans (Nat.mul_le_mul_right _ (by omega))
      have rd (b) (hb : b ∈ C) : Ready F W t j w b := by
        obtain ⟨G,gf,bg,A,wa,sz,uni,sp,_⟩ := ready b hb
        exact ⟨G,gf,bg,A,wa,sz,uni,sp⟩
      obtain ⟨V,vt,z,nz⟩ := midcontract dn width (by omega) qp ct cn wp charge good
        F C anti (cp.trans pf) half W wt rd
      exact ih _ drop (by omega) C (cp.trans pf) (cont _ drop) V vt z nz
  obtain ⟨W,_,wt⟩ := exists_subset_card_eq (show t ≤ (univ : Pool n).card by
    rw [card_univ,Fintype.card_fin]; omega)
  refine step t le_rfl F (Subset.refl F) ?_ W wt 1 ?_
  · exact (Nat.mul_le_mul_left Z big).trans (Nat.le_add_right _ _)
  intro b _
  obtain ⟨D,sub,eq,_⟩ := deletion 1 b W
  exact eq.ge.trans ((card_le_card sub).trans wt.le)

namespace UFixed

private lemma limit_power (k : ℕ) (hk : 32 ≤ k) : 128*(k+1) ≤ 2^k := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega
lemma growth {n t d R H : ℕ} (dn : n = d+t) (dt : d ≤ R*t)
    (rh : R+1 ≤ H) (large : 2^48 ≤ H) (ht : 2^H ≤ t) :
    ∃ r : ℕ, H ≤ r ∧ n+1 ≤ 2^r ∧ (r+1)^100 ≤ t := by
  let r := Nat.clog 2 (n+1)
  have high : n+1 ≤ 2^r := Nat.le_pow_clog (by decide) (n+1)
  have hr : H ≤ r := le_of_not_gt fun h =>
    (show 2^H ≤ 2^r from ht.trans (by omega)).not_gt (Nat.pow_lt_pow_right (by decide) h)
  refine ⟨r,hr,high,?_⟩
  have scale : 32 ≤ r/128 := by omega
  have width : r+1 ≤ 2^(r/128) :=
    le_trans (by omega : r+1 ≤ 128*(r/128+1)) (limit_power _ scale)
  have exp : r/128*101 ≤ r-1 := by omega
  have N : (r+1)^101 ≤ n := by
    apply Nat.le_of_lt_succ
    calc
      _ ≤ (2^(r/128))^101 := Nat.pow_le_pow_left width _
      _ = 2^(r/128*101) := (pow_mul _ _ _).symm
      _ ≤ 2^(r-1) := Nat.pow_le_pow_right (by decide) exp
      _ < n+1 := Nat.pow_lt_of_lt_clog (show r-1 < Nat.clog 2 (n+1) from by change r-1 < r; omega)
  have cap : n ≤ (r+1)*t := by
    have := Nat.mul_le_mul_right t (show R ≤ r by omega)
    rw [add_mul,one_mul]
    omega
  rw [pow_succ' _ 100] at N
  exact Nat.le_of_mul_le_mul_left (N.trans cap) (Nat.succ_pos _)
end UFixed

namespace UFixed

lemma baseprice2 {n t d w b r : ℕ} (br : b = r+1) (bl : 2^48 ≤ b)
    (dp : d ≤ b*t) (dl : t ≤ 4096*d) (ht : b^100 ≤ t) (wl : t ≤ 3*w)
    (logn : n+1 ≤ 2^r) (tn : t ≤ n) :
    2^54*(128*(b^7)^2)^6 < t ∧
    2*(b^5)+3*(b^7)+2 ≤ 6*(b^8) ∧
    2^14*(b^7)*(3*(b^7)+3) ≤ w ∧
    2*(6*(b^8)) ≤ b^10 ∧
    12*d*(6*(b^8)) ≤ b^10*w ∧
    8*(t+1) ≤ 2^(6*(b^8)) ∧
    6*(6*(b^8))*(512*r) ≤ w ∧
    12*(b^10)*(512*r)+2*(b^7) ≤ d := by
  have rb : r ≤ b := by omega
  have bp : 1 < b := lt_of_lt_of_le (by decide : 1 < (2:ℕ)^48) bl
  have grow (i j : ℕ) (ij : i ≤ j) : b^i ≤ b^j :=
    Nat.pow_le_pow_right (by omega) ij
  have absorb (c i j : ℕ) (small : c ≤ 2^48) (ij : i < j) : c*b^i ≤ b^j := by
    calc
      _ ≤ b*b^i := Nat.mul_le_mul_right _ (small.trans bl)
      _ = b^(i+1) := (pow_succ' _ _).symm
      _ ≤ _ := grow _ _ ij
  have b7 : 0 < b^7 := Nat.pow_pos (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      _ = ((2:ℕ)^48)^2 * b^84 := by ring
      _ ≤ b^2 * b^84 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bl _)
      _ = b^86 := (pow_add b 2 84).symm
      _ < b^100 := Nat.pow_lt_pow_right bp (by decide)
      _ ≤ t := ht
  · have first := grow 5 7 (by decide)
    have mul7 := absorb 7 7 8 (by decide) (by decide)
    omega
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 by decide)
    calc
      _ ≤ 3*(2^14*b^7*(6*b^7)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = (3*2^14*6)*b^14 := by ring
      _ ≤ b^100 := absorb _ _ _ (by decide) (by decide)
      _ ≤ _ := ht.trans wl
  · rw [← mul_assoc]
    exact absorb _ _ _ (by decide) (by decide)
  · calc
      _ ≤ 12*(b*(3*w))*(6*b^8) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (dp.trans (Nat.mul_le_mul_left _ wl)))
      _ = (216*b^9)*w := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (absorb _ _ _ (by decide) (by decide))
  · have b8 : b ≤ b^8 := by simpa only [pow_one] using grow 1 8 (by decide)
    calc
      _ ≤ 8*2^r := Nat.mul_le_mul_left _ ((Nat.succ_le_succ tn).trans logn)
      _ = 2^(3+r) := by rw [pow_add 2 3]; rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 by decide)
    calc
      _ ≤ 3*(6*(6*b^8)*(512*b)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ rb))
      _ = (3*6*6*512)*b^9 := by ring
      _ ≤ b^100 := absorb _ _ _ (by decide) (by decide)
      _ ≤ _ := ht.trans wl
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 4096 by decide)
    calc
      _ ≤ 4096*(12*b^10*(512*b)+2*b^11) := Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ rb))
        (Nat.mul_le_mul_left _ (grow 7 11 (by decide))))
      _ = (4096*(12*512+2))*b^11 := by ring
      _ ≤ b^100 := absorb _ _ _ (by decide) (by decide)
      _ ≤ _ := ht.trans dl

end UFixed

namespace UFixed

private lemma mid_bill {t r b u : ℕ} (br : b = r+1) (bl : 2^48 ≤ b)
    (log : t+1 ≤ 2^r) (hu : b^5 < u) :
    (t+1)*2^(b^3)*(2*t*(t+1))^u ≤ 2^(b^2*u) := by
  have bp : 0 < b := by omega
  have tw : 2*t ≤ 2^b := by rw [br,pow_succ]; omega
  have one : t+1 ≤ 2^b := log.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have step : 2*t*(t+1) ≤ 2^(b+b) := by
    rw [pow_add]
    exact Nat.mul_le_mul tw one
  have cube : b^3 ≤ u := (Nat.pow_le_pow_right bp (by decide : 3 ≤ 5)).trans hu.le
  have low : b ≤ b^3 := by simpa using Nat.pow_le_pow_right bp (by decide : 1 ≤ 3)
  have quad : 4*b ≤ b^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have exp : b+b^3+(b+b)*u ≤ b^2*u := by
    calc
      _ ≤ 2*u+(b+b)*u := Nat.add_le_add (by omega) le_rfl
      _ = (2+(b+b))*u := (add_mul _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  calc
    _ ≤ 2^b*2^(b^3)*(2^(b+b))^u :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ one) (Nat.pow_le_pow_left step _)
    _ = 2^(b+b^3+(b+b)*u) := by rw [← pow_add,← pow_mul,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) exp

private lemma mid_last {t d b w j q : ℕ} (bl : 2^48 ≤ b) (dp : d ≤ b*t)
    (ht : b^100 ≤ t) (wl : t ≤ 3*w) (wh : w ≤ t)
    (bound : 3*j+8*q+2 ≤ 128*b^3*q) :
    2^12*(3*j+8*q+2)^2*(w+16*d) ≤ w^2*q^2 := by
  have bp : 0 < b := by omega
  have scale : 2^12*128^2*51*b^7 ≤ w := by
    have small : 3*(2^12*128^2*51*b^7) ≤ t := by
      calc
        _ = (3*2^12*128^2*51)*b^7 := by ring
        _ ≤ b*b^7 := Nat.mul_le_mul_right _ (by omega)
        _ = b^8 := by ring
        _ ≤ b^100 := Nat.pow_le_pow_right bp (by decide)
        _ ≤ t := ht
    omega
  have size : w+16*d ≤ 51*b*w := by
    have tb : t ≤ b*t := Nat.le_mul_of_pos_left _ bp
    calc
      _ ≤ 17*(b*t) := by omega
      _ ≤ 17*(b*(3*w)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ wl)
      _ = _ := by ring
  calc
    _ ≤ 2^12*(128*b^3*q)^2*(51*b*w) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)) size
    _ = (2^12*128^2*51*b^7)*w*q^2 := by ring
    _ ≤ w*w*q^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ scale)
    _ = _ := by rw [pow_two w]

lemma midprice {n t d w r b : ℕ} (br : b = r+1) (bl : 2^48 ≤ b)
    (dp : d ≤ b*t) (ht : b^100 ≤ t) (wl : t ≤ 3*w) (wh : w ≤ t)
    (log : n+1 ≤ 2^r) (tn : t ≤ n) :
    ∀ u : ℕ, b^5 < u → u ≤ t → ∃ j q : ℕ,
      (t+1)*2^(b^3)*(2*t*(t+1))^u ≤ 2^j ∧ 0 < q ∧ 8*q+1+8*q*r < u ∧
      2592*(j+8*q) ≤ (4*q)*(4*q) ∧ n+1 ≤ 2^(4*q) ∧ 2^13*d ≤ w*q ∧
      2^12*(3*j+8*q+2)^2*(w+16*d) ≤ w^2*q^2 := by
  intro u hu _
  let q := u/(16*b)
  have bp : 0 < b := by omega
  have divpos : 0 < 16*b := by omega
  have cube : b ≤ b^3 := by simpa using Nat.pow_le_pow_right bp (by decide : 1 ≤ 3)
  have low : 2^25*b^3 ≤ q := by
    apply (Nat.le_div_iff_mul_le divpos).mpr
    calc
      _ = 2^29*b^4 := by ring
      _ ≤ b*b^4 := Nat.mul_le_mul_right _ (by omega)
      _ = b^5 := by ring
      _ ≤ u := hu.le
  have qp : 0 < q := by omega
  have up : u ≤ 32*b*q := by
    have rem := Nat.mod_lt u divpos
    have eq : u%(16*b)+16*b*q = u := Nat.mod_add_div _ _
    calc
      u ≤ 16*b*(q+1) := by rw [mul_add,mul_one]; omega
      _ ≤ 16*b*(2*q) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have fit : 2*(8*q+8*q*r) ≤ u := by
    rw [show 2*(8*q+8*q*r) = q*(16*b) by rw [br]; ring]
    exact Nat.div_mul_le_self _ _
  have jq : b^2*u ≤ 32*(b^3*q) := by
    calc
      _ ≤ b^2*(32*b*q) := Nat.mul_le_mul_left _ up
      _ = _ := by ring
  have qsmall : q ≤ b^3*q := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨b^2*u,q,mid_bill br bl (by omega) hu,qp,by omega,?_,?_,?_,?_⟩
  · calc
      _ ≤ 2592*(40*(b^3*q)) := Nat.mul_le_mul_left _ (by omega)
      _ = (103680*b^3)*q := by ring
      _ ≤ q*q := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := Nat.mul_le_mul (by omega) (by omega)
  · exact log.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · calc
      _ ≤ 2^13*(b*(3*w)) := Nat.mul_le_mul_left _ (dp.trans (Nat.mul_le_mul_left b wl))
      _ = w*(24576*b) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · apply mid_last bl dp ht wl wh
    rw [mul_assoc 128 (b^3) q]
    omega

end UFixed

namespace UFixed

lemma bill2 {n t b r s : ℕ} (br : b=r+1) (bl : 2^48 ≤ b) (bs : s ≤ b)
    (logn : n+1 ≤ 2^r) (tn : t ≤ n) :
    2^(s+2)*(n+1)^(2*s) < 2^(b^3) ∧ 2*t+1 ≤ 2^(b^3) ∧
    (t+1)*2^(b^3)*(2*t*(t+1))^(b^5) ≤ 2^(b^7) ∧
    8*(t+1)*(b^10).choose (b^8)*2^(6*(b^8)) ≤ (b^8).factorial := by
  have bp : 0 < b := by omega
  have gain (i : ℕ) : 4*b^i ≤ b^(i+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  have two : 4*b ≤ b^2 := by simpa using gain 1
  have three : 4*b^2 ≤ b^3 := gain 2
  have six : b^3 ≤ b^6 := Nat.pow_le_pow_right bp (by decide)
  have tn' : t+1 ≤ 2^r := by omega
  have twice : 2*(t+1) ≤ 2^b := by
    rw [br, pow_succ']
    exact Nat.mul_le_mul_left _ tn'
  refine ⟨?_, ?_, ?_, ?_⟩
  · have step : r*(2*s) ≤ 2*b^2 := by
      calc
        _ ≤ b*(2*b) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ bs)
        _ = _ := by ring
    calc
      _ ≤ 2^(s+2)*(2^r)^(2*s) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left logn _)
      _ = 2^(s+2+r*(2*s)) := by rw [← pow_mul, ← pow_add]
      _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)
  · exact (show 2*t+1 ≤ 2*(t+1) by omega).trans
      (twice.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  · have pair : 2*t*(t+1) ≤ 2^(2*b) := by
      calc
        _ ≤ 2^b * 2^b := Nat.mul_le_mul (by omega) (by omega)
        _ = _ := by rw [← pow_add, two_mul]
    have seven : 4*b^6 ≤ b^7 := gain 6
    have exponent : r+b^3+2*b*b^5 ≤ b^7 := by
      rw [show 2*b*b^5 = 2*b^6 by ring]
      omega
    calc
      _ ≤ 2^r * 2^(b^3) * (2^(2*b))^(b^5) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ tn') (Nat.pow_le_pow_left pair _)
      _ = 2^(r+b^3+2*b*b^5) := by rw [← pow_mul, ← pow_add, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) exponent
  have eight : b^2 ≤ b^8 := Nat.pow_le_pow_right bp (by decide)
  have allowance : 8*(t+1)*2^(6*(b^8)) ≤ 128^(b^8) := by
    calc
      _ ≤ 8*2^r*2^(6*(b^8)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ tn')
      _ = 2^(3+r+6*(b^8)) := by rw [pow_add, pow_add, show (2 : ℕ)^3 = 8 by decide]
      _ ≤ 2^(7*(b^8)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by rw [pow_mul, show (2 : ℕ)^7 = 128 by decide]
  have cap : 9*b^10*128 ≤ b^8*b^8 := by
    calc
      _ = 1152*b^10 := by ring
      _ ≤ b^6*b^10 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  calc
    _ = (b^10).choose (b^8) * (8*(t+1)*2^(6*(b^8))) := by ring
    _ ≤ (b^10).choose (b^8) * 128^(b^8) := Nat.mul_le_mul_left _ allowance
    _ ≤ _ := UGrow.price cap

end UFixed

open UBound UFixed Finset

theorem ulam_fixed_ratio_anticode (R : ℕ) :
    ∃ T : ℕ, ∀ (n t d : ℕ), n = d+t → d ≤ R*t → T ≤ t →
      ∀ F : Fam n, Anti F d → n.descFactorial d ≤ F.card →
        ∃ (Q : Pool n) (b : Word n), Q.card = d ∧ F = cylinder b Q := by
  obtain ⟨h,he⟩ : ∃ h : ℕ, h = 8192*(R+1) := ⟨_,rfl⟩
  obtain ⟨s,se⟩ : ∃ s : ℕ, s = 32*h*(R+1) := ⟨_,rfl⟩
  obtain ⟨H,rh,hl,sh,hh⟩ : ∃ H : ℕ, R+1 ≤ H ∧ 2^48 ≤ H ∧ s ≤ H ∧ h ≤ H := by
    refine ⟨max (max (R+1) (2^48)) (max s h),?_,?_,?_,?_⟩
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hp : 0 < h := by rw [he]; positivity
  refine ⟨2^H,?_⟩
  intro n t d dn dt big F anti size
  by_cases low : 4096*d ≤ t
  · exact ulam_linear_anticode dn ((Nat.pow_le_pow_right (by decide)
      ((by decide : 2048 ≤ (2:ℕ)^48).trans hl)).trans big) low F anti size
  obtain ⟨r,hr,log,ht⟩ := growth dn dt rh hl big
  let b := r+1
  let w := t/2
  have bl : 2^48 ≤ b := (hl.trans hr).trans (Nat.le_succ _)
  have dp := dt.trans (Nat.mul_le_mul_right t (show R ≤ b by unfold b; omega))
  have tp : 4 ≤ t := by have := Nat.lt_two_pow_self (n := H); omega
  have wl : t ≤ 3*w := by unfold w; omega
  have wh : w ≤ t := by unfold w; omega
  have tn : t ≤ n := by omega
  have ab : d ≤ (R+1)*t := dt.trans (Nat.mul_le_mul_right _ (Nat.le_succ R))
  have cap : 2^13*d ≤ t*h := by
    rw [he]
    exact (Nat.mul_le_mul_left _ ab).trans_eq (by ring)
  have pay : 32*h*d ≤ t*s := by
    rw [se]
    exact (Nat.mul_le_mul_left _ ab).trans_eq (by ring)
  clear he se
  have room : 4*(s+h) < t := by
    have sq : b*b ≤ t := by
      rw [← pow_two]
      exact (Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 2 ≤ 100)).trans ht
    have e := (Nat.mul_le_mul_right b (show 9 ≤ b by omega)).trans sq
    unfold b at e
    omega
  obtain ⟨excl,high,base,price⟩ := bill2 (show b=r+1 from rfl) bl
    ((sh.trans hr).trans (Nat.le_succ _)) log tn
  obtain ⟨stab,space,side,ml,mroom,logs,sm,lg⟩ := baseprice2 (show b=r+1 from rfl)
    bl dp (by omega) ht wl log tn
  have steps := midprice (show b=r+1 from rfl) bl dp ht wl wh log tn
  exact UFixed.tests dn tp hp cap pay room excl high
    (show 0 < w by omega) (by unfold w; omega) (show n < 2^r from log)
    base stab space side ml mroom logs sm lg (le_refl _) price steps F anti size
