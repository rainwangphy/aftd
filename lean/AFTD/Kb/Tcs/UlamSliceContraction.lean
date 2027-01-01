import AFTD.Prelude
import AFTD.Kb.Tcs.UlamLocalLinear
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamSqrtConcentration
import AFTD.Kb.Tcs.UlamFixedCore
import AFTD.Kb.Tcs.UlamCommonOrderCore
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamSubexponentialBound

/-!
# ulam_slice_contraction

Topic: combinatorics   Node: 5b5c5eda2da4

Provenance: helper lemma. IN-3772. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. Contraction in the local argument. Adapts the two maximizations in the OP-4544 campaign notes using a separate width for each new alphabet.

Suppose n=d+t, t≤2^r, 0<k with 2k≤t and n+1≤2^k, and k²≥2592(J+2k). Let C be a subset of size at least half n falling d of a diameter-d anticode F. Each member of C belongs to some group inside F fixing a t-set W and at most J extra labels. In that group each particular extension by m more labels occurs with fraction at most 1/w^m, where w≥1024d is positive. There is a t-set on which C differs from one order by at most 2k+1+2kr deletions per row.
-/

namespace USlice
open Finset UBound

-- The gaps need at most 90^m m! codes when the core excess is at most m².
private lemma firsthit_price {m J d w : ℕ} (mp : 0 < m) (jm : J ≤ m*m)
    (cost : 1024*d ≤ w) (wp : 0 < w) :
    2^(m+1) * d.choose m * (4*(J+m)+m+m).choose m < w^m := by
  have power : m^m ≤ 3^m * m.factorial := by
    have e : Real.exp (m : ℝ) ≤ (3:ℝ)^m := by
      rw [← Real.exp_one_pow m]
      exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
    have ratio := (Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) m).trans e
    have le := (div_le_iff₀ (show (0:ℝ) < m.factorial by positivity)).mp ratio
    exact_mod_cast le
  have size : 4*(J+m)+m+m ≤ 10*m*m := by
    have mm : m ≤ m*m := by simpa using Nat.mul_le_mul_left m (show 1 ≤ m from mp)
    rw [mul_assoc]
    omega
  have gaps : (4*(J+m)+m+m).choose m ≤ 90^m * m.factorial := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos m)
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    calc
      _ ≤ (10*m*m)^m := (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left size _)
      _ = 10^m * m^m * m^m := by rw [mul_pow, mul_pow]
      _ ≤ 10^m * (3^m*m.factorial) * (3^m*m.factorial) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ power) power
      _ = _ := by rw [show (90 : ℕ) = 10*3*3 by decide, mul_pow, mul_pow]; ring
  have small : 2^(m+1) ≤ 4^m := by
    calc
      _ ≤ 2^(2*m) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by rw [pow_mul, show (2 : ℕ)^2 = 4 by decide]
  have choose : d.choose m * m.factorial ≤ d^m := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  calc
    _ ≤ 4^m * d.choose m * (90^m*m.factorial) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ small) gaps
    _ = 4^m * 90^m * (d.choose m * m.factorial) := by ring
    _ ≤ 4^m * 90^m * d^m := Nat.mul_le_mul_left _ choose
    _ = (4*90*d)^m := by rw [mul_pow, mul_pow]
    _ < _ := Nat.pow_lt_pow_left (by omega) mp.ne'

-- Use the gap reconstruction in UCost.step, pinning the number of new
-- symbols with pinNat so its price grows only with that number.
private lemma firsthit_stop {n d w J k : ℕ} (cost : 1024*d ≤ w) (wp : 0 < w)
    (kp : 1 ≤ k) (jk : J ≤ k*k) (A : Pool n) (G : Fam n) (gn : G.Nonempty)
    (room : n ≤ A.card+d) (uni : Uniform G A) (sp : Spread G A w) :
    ¬ UCost.Extend G A J k := by
  classical
  rintro ⟨b, prop⟩
  have pick (q : Word n) : ∃ T : Pool n, q ∈ G → k ≤ T.card ∧ Disjoint A T ∧
      ∃ Z ⊆ A, Z.card ≤ J+T.card ∧ Same q b ((A \ Z) ∪ T) := by
    by_cases qg : q ∈ G
    · obtain ⟨T, spec⟩ := prop q qg
      exact ⟨T, fun _ => spec⟩
    exact ⟨∅, fun r => (qg r).elim⟩
  choose tag good using pick
  let R : Pool n := univ \ A
  have small : R.card ≤ d := by
    unfold R
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨m, L, lg, ln, bd, me⟩ := pinNat G gn (fun q => (tag q).card)
  have labels (q : Word n) (ql : q ∈ L) : tag q ∈ R.powersetCard m := by
    refine mem_powersetCard.mpr ⟨?_, me q ql⟩
    intro x hx
    exact mem_sdiff.mpr ⟨mem_univ _, fun xs => disjoint_left.mp (good q (lg ql)).2.1 xs hx⟩
  have cnt : (R.powersetCard m).card ≤ d.choose m := by
    rw [card_powersetCard]
    exact Nat.choose_le_choose m small
  obtain ⟨T, tm, P, pl, pn, bd', te⟩ := pin L ln tag _ labels cnt
  have sz := (mem_powersetCard.mp tm).2
  have hits (q : Word n) (qp : q ∈ P) : k ≤ T.card ∧ Disjoint A T ∧
      ∃ Z ⊆ A, Z.card ≤ J+T.card ∧ Same q b ((A \ Z) ∪ T) := by
    rw [← te q qp]
    exact good q (lg (pl qp))
  obtain ⟨a, ap⟩ := pn
  have km : k ≤ m := (hits a ap).1.trans_eq sz
  have dis := (hits a ap).2.1
  have cheap (q : Word n) (qp : q ∈ P) :
      ∑ i ∈ range T.card, UCost.code q b T A i ≤ 4*(J+m)+m := by
    obtain ⟨Z, zs, size, agree⟩ := (hits q qp).2.2
    exact (UCost.gap_bound zs agree).trans (by omega)
  obtain ⟨H, hp, hn, bd'', eq⟩ := UCost.bars P ⟨a, ap⟩ (fun q => UCost.code q b T A)
    T.card (4*(J+m)+m) cheap
  have ord (q : Word n) (qh : q ∈ H) : Same q b T := by
    obtain ⟨Z, _, _, agree⟩ := (hits q (hp qh)).2.2
    exact agree.mono subset_union_right
  have hg := hp.trans (pl.trans lg)
  have fixed : Uniform H (A ∪ T) := by
    intro u uh v vh
    exact UCost.recover dis (uni _ (hg uh) _ (hg vh)) ((ord u uh).trans (ord v vh).symm)
      (UCost.decode (eq u uh v vh))
  have limit := sp H hg T dis fixed
  rw [sz] at bd'' limit
  have key := bd.trans (Nat.mul_le_mul_left _ (bd'.trans (Nat.mul_le_mul_left _ bd'')))
  have price := firsthit_price (by omega : 0 < m) (jk.trans (Nat.mul_le_mul km km)) cost wp
  apply limit.not_gt
  calc
    G.card ≤ 2^(m+1) * (d.choose m * ((4*(J+m)+m+m).choose m * H.card)) := key
    _ = 2^(m+1) * d.choose m * (4*(J+m)+m+m).choose m * H.card := by ring
    _ < w^m * H.card := Nat.mul_lt_mul_of_pos_right price (card_pos.mpr hn)

lemma firsthit {n d t w J k : ℕ} (dn : n = d+t) (cost : 1024*d ≤ w)
    (wp : 0 < w) (kp : 1 ≤ k) (jk : J ≤ k*k) (A : Pool n) (G : Fam n)
    (a b : Word n) (ag : a ∈ G) (lo : t ≤ A.card) (hi : A.card ≤ t+J)
    (uni : Uniform G A) (sp : Spread G A w) (anti : ∀ c ∈ G, t ≤ ulam_lcs n c b) :
    ∃ L ⊆ A, t ≤ L.card + k ∧ Same a b L := by
  classical
  by_contra miss
  apply firsthit_stop cost wp kp jk A G ⟨a, ag⟩ (by omega) uni sp
  refine ⟨b, fun q qg => ?_⟩
  obtain ⟨E, sub, eq, same⟩ := deletion q b univ
  have small : E.card ≤ d := eq.le.trans (dist_of_lcs ((show n-d ≤ t by omega).trans (anti q qg)))
  let U : Pool n := univ \ E
  have big : t ≤ U.card := by
    unfold U
    rw [card_sdiff_of_subset sub, card_univ, Fintype.card_fin]
    omega
  have p := card_sdiff_add_card_inter A U
  have r := card_sdiff_add_card_inter U A
  rw [inter_comm U A] at r
  have many : k ≤ (U \ A).card := by
    by_contra! few
    exact miss ⟨A ∩ U, inter_subset_left, by omega,
      ((uni a ag q qg).mono inter_subset_left).trans (same.mono inter_subset_right)⟩
  refine ⟨U \ A, many, disjoint_left.mpr (fun _ xs xt => (mem_sdiff.mp xt).2 xs),
    A \ U, sdiff_subset, by omega, same.mono ?_⟩
  intro x hx
  rcases mem_union.mp hx with first | last
  · change x ∈ U
    by_contra xu
    exact (mem_sdiff.mp first).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp first).1, xu⟩)
  exact (mem_sdiff.mp last).1

end USlice

namespace USlice
open UBound Finset

def OnSet {n : ℕ} (G : Fam n) (S R : Pool n) (j h : ℕ) : Prop :=
  ∃ b : Word n, ∀ q ∈ G, ∃ T : Pool n, T ⊆ R ∧ h ≤ T.card ∧ Disjoint S T ∧
    ∃ Z ⊆ S, Z.card ≤ j+T.card ∧ Same q b ((S \ Z) ∪ T)

-- In UCost.step only the counts of possible tag sizes and tag sets need
-- the size of the complement. Here both counts use the prescribed set R.
lemma refocus {n : ℕ} {G : Fam n} {S R : Pool n} {j h m : ℕ} (room : R.card ≤ m)
    (ne : G.Nonempty) (uni : UGrow.Fixed G S) (extn : OnSet G S R j h)
    (cost : 2592*m ≤ h*h) (cheap : m+1 ≤ 2^h) :
    ∃ H ⊆ G, H.Nonempty ∧ ∃ D : Pool n, ∃ k ≥ h, D.card = S.card + k ∧
      UGrow.Fixed H D ∧ G.card * j.factorial * 4^k ≤ H.card * (j+k).factorial := by
  classical
  obtain ⟨b,prop⟩ := extn
  have pick (q : Word n) : ∃ T : Pool n, q ∈ G → T ⊆ R ∧ h ≤ T.card ∧ Disjoint S T ∧
      ∃ Z ⊆ S, Z.card ≤ j+T.card ∧ Same q b ((S \ Z) ∪ T) := by
    by_cases qg : q ∈ G
    · obtain ⟨T,ok⟩ := prop q qg
      exact ⟨T,fun _ => ok⟩
    exact ⟨∅,fun r => (qg r).elim⟩
  choose tag good using pick
  have inside (q : Word n) (qg : q ∈ G) : (tag q).card ∈ range (m+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((card_le_card (good q qg).1).trans room))
  obtain ⟨k,_,L,lg,ln,bd,ke⟩ := pin G ne (fun q => (tag q).card) _ inside
    (le_of_eq (card_range (m+1)))
  have labels (q : Word n) (ql : q ∈ L) : tag q ∈ R.powersetCard k :=
    mem_powersetCard.mpr ⟨(good q (lg ql)).1,ke q ql⟩
  have cnt : (R.powersetCard k).card ≤ m.choose k := by
    rw [card_powersetCard]
    exact Nat.choose_le_choose k room
  obtain ⟨T,tm,P,pl,pn,bd',te⟩ := pin L ln tag _ labels cnt
  have tk := (mem_powersetCard.mp tm).2
  have hits (q : Word n) (qp : q ∈ P) : h ≤ T.card ∧ Disjoint S T ∧
      ∃ Z ⊆ S, Z.card ≤ j+T.card ∧ Same q b ((S \ Z) ∪ T) := by
    rw [← te q qp]
    exact (good q (lg (pl qp))).2
  obtain ⟨a,ap⟩ := pn
  have hk : h ≤ k := (hits a ap).1.trans_eq tk
  have dis := (hits a ap).2.1
  have cheapCode (q : Word n) (qp : q ∈ P) :
      ∑ i ∈ range T.card, UCost.code q b T S i ≤ 4*(j+k)+k := by
    obtain ⟨Z,zs,sz,agree⟩ := (hits q qp).2.2
    exact (UCost.gap_bound zs agree).trans (by omega)
  obtain ⟨H,hp,hn,bd'',eq⟩ := UCost.bars P ⟨a,ap⟩ (fun q => UCost.code q b T S)
    T.card (4*(j+k)+k) cheapCode
  have ord (q : Word n) (qh : q ∈ H) : Same q b T := by
    obtain ⟨Z,_,_,agree⟩ := (hits q (hp qh)).2.2
    exact agree.mono subset_union_right
  have hg := hp.trans (pl.trans lg)
  refine ⟨H,hg,hn,S ∪ T,k,hk,by rw [card_union_of_disjoint dis,tk],?_,?_⟩
  · intro u uh v vh
    exact UCost.recover dis (uni _ (hg uh) _ (hg vh)) ((ord u uh).trans (ord v vh).symm)
      (UCost.decode (eq u uh v vh))
  rw [tk] at bd''
  have key := bd.trans (Nat.mul_le_mul_left _ (bd'.trans (Nat.mul_le_mul_left _ bd'')))
  calc
    _ ≤ ((m+1) * (m.choose k * ((4*(j+k)+k+k).choose k * H.card))) * j.factorial * 4^k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ key)
    _ = H.card * ((m+1) * m.choose k * (4*(j+k)+k+k).choose k * j.factorial * 4^k) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (UCost.price j cost hk cheap)

end USlice

namespace USlice
open Finset UBound
lemma focus {n : ℕ} {F : Fam n} {w : ℕ} (wn : w ≤ n) (ne : F.Nonempty) :
    ∃ G ⊆ F, G.Nonempty ∧ ∃ S : Pool n, ∃ j : ℕ, S.card = w+j ∧ UGrow.Fixed G S ∧
      (∀ R : Pool n, ∀ h : ℕ, 0 < h → 2592*R.card ≤ h*h → R.card+1 ≤ 2^h → ¬OnSet G S R j h) ∧
      ∀ L ⊆ F, L.Nonempty → ∀ A : Pool n, A.card = w → UGrow.Fixed L A →
        L.card * 2^n ≤ UCost.score G j := by
  classical
  let P := (F.powerset ×ˢ ((univ : Pool n).powerset)).filter fun p =>
    p.1.Nonempty ∧ w ≤ p.2.card ∧ UGrow.Fixed p.1 p.2
  have valid {H : Fam n} {R : Pool n} (hf : H ⊆ F) (hn : H.Nonempty)
      (wr : w ≤ R.card) (uni : UGrow.Fixed H R) : (H,R) ∈ P :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr hf,mem_powerset.mpr (subset_univ _)⟩,
      hn,wr,uni⟩
  have pn : P.Nonempty := by
    obtain ⟨q,qf⟩ := ne
    refine ⟨({q},univ),valid (singleton_subset_iff.mpr qf) (singleton_nonempty q)
      (by simpa) ?_⟩
    intro a ha b hb
    rw [mem_singleton.mp ha,mem_singleton.mp hb]
    exact fun _ _ _ _ => Iff.rfl
  obtain ⟨⟨G,S⟩,mem,high⟩ :=
    P.exists_max_image (fun p => UCost.score p.1 (p.2.card-w)) pn
  obtain ⟨pair,gn,sw,fixed⟩ := mem_filter.mp mem
  have gf : G ⊆ F := mem_powerset.mp (mem_product.mp pair).1
  let j := S.card-w
  have eq : S.card = w+j := (Nat.add_sub_of_le sw).symm
  have best (H : Fam n) (R : Pool n) (hf : H ⊆ F) (hn : H.Nonempty)
      (wr : w ≤ R.card) (uni : UGrow.Fixed H R) :
      UCost.score H (R.card-w) ≤ UCost.score G j := high _ (valid hf hn wr uni)
  refine ⟨G,gf,gn,S,j,eq,fixed,?_,?_⟩
  · intro P h hp cost cheap extn
    obtain ⟨H,hg,hn,R,k,kh,sz,uni,more⟩ := refocus (le_refl P.card) gn fixed extn cost cheap
    change R.card = S.card + k at sz
    have rn : R.card ≤ n := by simpa using card_le_univ R
    have le := best H R (hg.trans gf) hn (by omega) uni
    rw [show R.card-w = j+k by omega] at le
    have strict : 2^k < (4:ℕ)^k := Nat.pow_lt_pow_left (by decide) (by omega)
    have pos : 0 < G.card*j.factorial :=
      Nat.mul_pos (card_pos.mpr gn) (Nat.factorial_pos _)
    apply le.not_gt
    unfold UCost.score
    calc
      _ = G.card*j.factorial * 2^k * 2^(n-(j+k)) := by
        rw [mul_assoc (G.card*j.factorial) (2^k),← pow_add,show k+(n-(j+k))=n-j by omega]
      _ < G.card*j.factorial * 4^k * 2^(n-(j+k)) :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left strict pos) (by positivity)
      _ ≤ _ := Nat.mul_le_mul_right _ more
  intro L lf ln A aw uni
  have le := best L A lf ln aw.ge uni
  simpa only [aw,Nat.sub_self,UCost.score,Nat.factorial_zero,mul_one,Nat.sub_zero] using le

end USlice

namespace USlice
open UBound Finset

lemma secondhit {n t w k j J : ℕ} (A S : Pool n) (G : Fam n) (a b : Word n)
    (ag : a ∈ G) (uni : UGrow.Fixed G S) (sz : S.card = w+j) (ac : A.card ≤ t+J)
    (wh : t = w+2*k) (kp : 1 ≤ k) (cost : 2592*(J+2*k) ≤ k*k) (cheap : n+1 ≤ 2^k)
    (stopped : ∀ R : Pool n, ∀ h : ℕ, 0 < h → 2592*R.card ≤ h*h →
      R.card+1 ≤ 2^h → ¬OnSet G S R j h)
    (hit : ∀ c ∈ G, ∃ L ⊆ A, t ≤ L.card+k ∧ Same b c L) :
    ∃ U ⊆ S, w ≤ U.card ∧ Same a b U := by
  classical
  by_contra miss
  let R := A \ S
  let h := max k (R.card-(J+k))
  have kh : k ≤ h := le_max_left _ _
  have rk : R.card ≤ h+(J+k) := by unfold h; omega
  have rn : R.card ≤ n := by simpa using card_le_univ R
  have scale : 2592*R.card ≤ h*h := by
    have je : 5184*k ≤ k*k := by omega
    have kb : 5184 ≤ k := Nat.le_of_mul_le_mul_right je kp
    have diff := Nat.mul_le_mul_left (h-k) kb
    have pos : 2592*(h-k) ≤ h*h-k*k := by
      have part : (h-k)*k + k*k = h*k := by rw [← add_mul,Nat.sub_add_cancel kh]
      have := Nat.mul_le_mul_left h kh
      rw [mul_comm (h-k) 5184] at diff
      omega
    have kk := Nat.mul_le_mul kh kh
    omega
  have low : R.card+1 ≤ 2^h := (Nat.succ_le_succ rn).trans
    (cheap.trans (Nat.pow_le_pow_right (by decide) kh))
  apply stopped R h (by omega) scale low
  refine ⟨b,fun q hq => ?_⟩
  obtain ⟨L,la,large,same⟩ := hit q hq
  have tr := card_sdiff_add_card_inter L S
  have ts := card_sdiff_add_card_inter S L
  rw [inter_comm S L] at ts
  have gap : (L ∩ S).card < w := by
    by_contra! ge
    exact miss ⟨L ∩ S,inter_subset_right,ge,
      ((uni a ag q hq).mono inter_subset_right).trans (same.symm.mono inter_subset_left)⟩
  have sl : L \ S ⊆ R := sdiff_subset_sdiff la (Subset.refl S)
  have add := card_sdiff_add_card_inter A S
  have sub := card_le_card (show L ∩ S ⊆ A ∩ S from inter_subset_inter la (Subset.refl S))
  have bound : h ≤ (L \ S).card := by
    unfold h R
    omega
  refine ⟨L \ S,sl,bound,disjoint_left.mpr (fun _ xs xt => (mem_sdiff.mp xt).2 xs),
    S \ L,sdiff_subset,by omega,same.symm.mono ?_⟩
  intro x hx
  rcases mem_union.mp hx with first|last
  · by_contra xu
    exact (mem_sdiff.mp first).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp first).1,xu⟩)
  exact (mem_sdiff.mp last).1
end USlice

namespace USlice
open UBound Finset

lemma getorder {n d t r w h j : ℕ} (dn : n = d+t) (log : t ≤ 2^r) (wh : t = w+h)
    (F C G : Fam n) (cf : C ⊆ F) (big : n.descFactorial d ≤ 2*C.card)
    (S : Pool n) (sz : S.card = w+j) (uni : UGrow.Fixed G S)
    (a : Word n) (cover : UCost.Hit C w S a)
    (high : ∀ L ⊆ F, L.Nonempty → ∀ A : Pool n, A.card = w → UGrow.Fixed L A →
      L.card * 2^n ≤ UCost.score G j) :
    ∃ W : Pool n, W.card = t ∧ ∀ b ∈ C, UBound.dist a b W ≤ h + 1 + h*r := by
  classical
  have dn' : d ≤ n := by omega
  have cp : 0 < C.card := Nat.pos_of_mul_pos_left ((Nat.descFactorial_pos.mpr dn').trans_le big)
  have mass : C.card * w.factorial * 2^j ≤ n.factorial := by
    have pick : ∀ q : Word n, ∃ V : Pool n, q ∈ C → V ⊆ S ∧ V.card = w ∧ Same a q V := by
      intro q
      by_cases qc : q ∈ C
      · obtain ⟨T,ts,l,agree⟩ := cover q qc
        obtain ⟨V,vt,eq⟩ := Finset.exists_subset_card_eq l
        exact ⟨V,fun _ => ⟨vt.trans ts,eq,agree.mono vt⟩⟩
      exact ⟨∅,fun hq => (qc hq).elim⟩
    choose tag cond using pick
    have inside (q : Word n) (qc : q ∈ C) : tag q ∈ S.powersetCard w :=
      mem_powersetCard.mpr ⟨(cond _ qc).1,(cond _ qc).2.1⟩
    have howmany : (S.powersetCard w).card ≤ S.card.choose w := by
      rw [card_powersetCard]
    obtain ⟨V,vm,L,lc,ln,bd,eq⟩ :=
      UBound.pin C (card_pos.mp cp) tag _ inside howmany
    have vw := (mem_powersetCard.mp vm).2
    have fixed : UGrow.Fixed L V := by
      have one (q : Word n) (ql : q ∈ L) : Same a q V := by
        rw [← eq q ql]
        exact (cond q (lc ql)).2.2
      exact fun c hc e he => (one c hc).symm.trans (one e he)
    have top := high L (lc.trans cf) ln V vw fixed
    have sn : S.card ≤ n := by simpa using card_le_univ S
    have fac : S.card.choose w * w.factorial * j.factorial = S.card.factorial := by
      rw [sz,add_comm w j,mul_assoc,mul_comm w.factorial,← mul_assoc,
        Nat.add_choose_mul_factorial_mul_factorial]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^n by positivity)
    calc
      _ = C.card * 2^n * (w.factorial * 2^j) := by ring
      _ ≤ (S.card.choose w * L.card) * 2^n * (w.factorial * 2^j) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ bd)
      _ = S.card.choose w * (L.card * 2^n) * (w.factorial * 2^j) := by ring
      _ ≤ S.card.choose w * UCost.score G j * (w.factorial * 2^j) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ top)
      _ = G.card * (S.card.choose w * w.factorial * j.factorial) * (2^(n-j) * 2^j) := by
        unfold UCost.score
        ring
      _ = G.card * S.card.factorial * 2^n := by
        rw [fac,← pow_add,Nat.sub_add_cancel (show j ≤ n by omega)]
      _ ≤ _ := Nat.mul_le_mul_right _ (UGrow.cap _ _ uni)
  have jl : j ≤ 1+h*r := by
    have prod := Nat.factorial_mul_descFactorial dn'
    rw [show n-d=t by omega] at prod
    have val : 2^j ≤ (2:ℕ)^(1+h*r) := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos cp (Nat.factorial_pos w))
      calc
        _ ≤ n.factorial := mass
        _ = t.factorial * n.descFactorial d := prod.symm
        _ ≤ (w.factorial * (2^r)^h) * (2*C.card) := Nat.mul_le_mul (UCost.fac wh log) big
        _ = _ := by rw [← pow_mul,mul_comm r h,pow_add,pow_one]; ring
    exact le_of_not_gt fun bad => val.not_gt (Nat.pow_lt_pow_right (by decide) bad)
  obtain ⟨V,vs,vw⟩ := Finset.exists_subset_card_eq (show w ≤ S.card by omega)
  obtain ⟨W,vw',_,wt⟩ := exists_subsuperset_card_eq (subset_univ V)
    (show V.card ≤ t by omega) (by rw [card_univ,Fintype.card_fin]; omega)
  refine ⟨W,wt,?_⟩
  intro b bc
  obtain ⟨T,ts,tw,same⟩ := cover b bc
  have drop := card_le_card (sdiff_subset_sdiff ts (Subset.refl V))
  rw [card_sdiff_of_subset vs] at drop
  have split := card_sdiff_add_card_inter T V
  have sub : T ∩ V ⊆ W := inter_subset_right.trans vw'
  have up := UBound.dist_le (S := W) (U := W \ (T ∩ V)) (same.mono (by
    intro x hx
    by_contra miss
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,
      fun z => miss (mem_inter.mp z).1⟩)))
  rw [card_sdiff_of_subset sub] at up
  omega

end USlice

open Finset UBound USlice

theorem ulam_slice_contraction {n t d r k J w : ℕ}
    (dn : n = d+t) (log : t ≤ 2^r) (width : 2*k ≤ t)
    (kp : 1 ≤ k) (cost : 2592*(J+2*k) ≤ k*k) (cheapn : n+1 ≤ 2^k)
    (wd : 1024*d ≤ w) (wp : 0 < w)
    (F C : Fam n) (anti : Anti F d) (cf : C ⊆ F) (big : n.descFactorial d ≤ 2*C.card)
    (W : Pool n) (wt : W.card = t) (ready : ∀ a ∈ C, Ready F W t J w a) :
    ∃ V : Pool n, V.card = t ∧ ∃ z : Word n, ∀ b ∈ C, UBound.dist z b V ≤ 2*k+1+2*k*r := by
  have val : 0 < n.descFactorial d := Nat.descFactorial_pos.mpr (by omega)
  have fn : F.Nonempty := (card_pos.mp (show 0 < C.card by omega)).mono cf
  let l := t-2*k
  have tl : t = l+2*k := by unfold l; omega
  obtain ⟨G,gf,gn,S,j,sz,uni,stop,high⟩ := focus (show l ≤ n by omega) fn
  obtain ⟨z,zg⟩ := gn
  have cover : UCost.Hit C l S z := by
    intro b hb
    obtain ⟨H,hf,bh,A,wa,ac,same,sp⟩ := ready b hb
    refine secondhit A S G z b zg uni sz ac tl kp cost cheapn stop ?_
    intro q hq
    apply firsthit dn wd wp kp (show J ≤ k*k by omega) A H b q bh
      (wt.symm.le.trans (card_le_card wa)) ac same sp
    intro c hc
    have := anti c (hf hc) q (gf hq)
    omega
  obtain ⟨V,vt,endbd⟩ := getorder dn log tl F C G cf big S sz uni z cover high
  exact ⟨V,vt,z,endbd⟩
