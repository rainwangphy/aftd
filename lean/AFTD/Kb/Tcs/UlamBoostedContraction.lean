import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFixedRatioAnticode
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamSliceContraction
import AFTD.Kb.Tcs.UlamSpreadOrdersLoss
import AFTD.Kb.Tcs.UlamSqrtConcentration
import AFTD.Kb.Tcs.UlamLocalLinear
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamCommonOrderCore
import AFTD.Kb.Tcs.UlamTransitiveSqrt
import AFTD.Kb.Tcs.UlamMergeOrders

/-!
# ulam_boosted_contraction

Topic: combinatorics   Node: 07edacb12e9b

Provenance: helper lemma. IN-3823, OP-4544. arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. See state/campaigns/ulam_anticode_conjecture/powers.md. A variable-base refinement of ulam_slice_contraction and UFixed.midcontract.

Write n=d+t. Let C be a subset of an anticode F of diameter at most d, with at least half of n falling d rows. Let W have size t. For each row in C suppose there is a subfamily of F containing it that fixes the order on some superset of W of size at most t+J and assigns at most a fraction w^(−m) to any prescribed extension by m further labels. Take D≥2, t≤D^4, 0<8k≤t, 2592 D(J+8k)≤(4k)^2, n+1≤2^(4k), w>0, 8192 d≤wk and 4096(3J+8k+2)^2(w+16d)≤w²k². Then on some set V of t labels every row of C lies within 1+40k deletions of the same reference order.
-/

set_option maxHeartbeats 1200000

namespace UWide
open UBound Finset USlice

-- At the larger scales maximize the factorial score with a variable base B.
-- The extra factor B is paid in the estimate for extending the chosen order.
private lemma boosted_pow_le (k : ℕ) : k^k ≤ 3^k * k.factorial := by
  have e : Real.exp (k : ℝ) ≤ (3:ℝ)^k := by
    rw [← Real.exp_one_pow k]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have ratio := (Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k).trans e
  have le := (div_le_iff₀ (show (0:ℝ) < k.factorial by positivity)).mp ratio
  exact_mod_cast le

private lemma boosted_pay (j k : ℕ) : j.factorial * (j+k)^k ≤ 6^k * (j+k).factorial := by
  rcases le_total k j with kj|jk
  · calc
      _ ≤ j.factorial * (6*(j+1))^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 6^k * (j.factorial * (j+1)^k) := by rw [mul_pow,mul_left_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ Nat.factorial_mul_pow_le_factorial
  have fk : k.factorial*j.factorial ≤ (j+k).factorial := by
    calc
      _ ≤ (j+k).choose k * (k.factorial*j.factorial) :=
        Nat.le_mul_of_pos_left _ (Nat.choose_pos (by omega))
      _ = _ := by rw [mul_comm k.factorial,← mul_assoc,Nat.add_choose_mul_factorial_mul_factorial]
  calc
    _ ≤ j.factorial * (2*k)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = j.factorial * (2^k * k^k) := by rw [mul_pow]
    _ ≤ j.factorial * (2^k * (3^k * k.factorial)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (boosted_pow_le k))
    _ = 6^k * (k.factorial * j.factorial) := by
      rw [show (6:ℕ) = 2*3 by decide,mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ fk

private lemma boosted_price {n h k B : ℕ} (j : ℕ) (cost : 2592*B*n ≤ h*h) (kh : h ≤ k)
    (cheap : n+1 ≤ 2^h) :
    (n+1) * n.choose k * (4*(j+k)+k+k).choose k * j.factorial * (4*B)^k ≤ (j+k).factorial := by
  have disc : n.choose k * (288*B)^k ≤ k.factorial :=
    UGrow.price (show 9*n*(288*B) ≤ k*k by
      rw [show 9*n*(288*B)=2592*B*n by ring]
      exact cost.trans (Nat.mul_le_mul kh kh))
  have ch : k.factorial * (4*(j+k)+k+k).choose k ≤ (6*(j+k))^k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 36^k by positivity)
  calc
    _ ≤ 36^k * (2^k * n.choose k * (4*(j+k)+k+k).choose k * j.factorial * (4*B)^k) := by
      gcongr
      exact cheap.trans (Nat.pow_le_pow_right (by decide) kh)
    _ = (n.choose k * (288*B)^k) * (4*(j+k)+k+k).choose k * j.factorial := by
      simp only [show 288*B = 36*(2*(4*B)) by ring, mul_pow]
      ring
    _ ≤ k.factorial * (4*(j+k)+k+k).choose k * j.factorial :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ disc)
    _ ≤ (6*(j+k))^k * j.factorial := Nat.mul_le_mul_right _ ch
    _ = 6^k * (j.factorial * (j+k)^k) := by rw [mul_pow]; ring
    _ ≤ 6^k * (6^k * (j+k).factorial) := Nat.mul_le_mul_left _ (boosted_pay j k)
    _ = _ := by rw [← mul_assoc,← mul_pow]; norm_num

private lemma boosted_refocus {n B : ℕ} {G : Fam n} {S R : Pool n} {j h m : ℕ} (room : R.card ≤ m)
    (ne : G.Nonempty) (uni : UGrow.Fixed G S) (extn : OnSet G S R j h)
    (cost : 2592*B*m ≤ h*h) (cheap : m+1 ≤ 2^h) :
    ∃ H ⊆ G, H.Nonempty ∧ ∃ D : Pool n, ∃ k ≥ h, D.card = S.card + k ∧
      UGrow.Fixed H D ∧ G.card * j.factorial * (4*B)^k ≤ H.card * (j+k).factorial := by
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
    _ ≤ ((m+1) * (m.choose k * ((4*(j+k)+k+k).choose k * H.card))) * j.factorial * (4*B)^k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ key)
    _ = H.card * ((m+1) * m.choose k * (4*(j+k)+k+k).choose k * j.factorial * (4*B)^k) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (boosted_price j cost hk cheap)

private def boosted_score {n : ℕ} (B : ℕ) (G : Fam n) (j : ℕ) : ℕ :=
  G.card * j.factorial * B^(n-j)

private lemma boosted_focus {n B : ℕ} {F : Fam n} {w : ℕ} (bp : 2 ≤ B) (wn : w ≤ n) (ne : F.Nonempty) :
    ∃ G ⊆ F, G.Nonempty ∧ ∃ S : Pool n, ∃ j : ℕ, S.card = w+j ∧ UGrow.Fixed G S ∧
      (∀ R : Pool n, ∀ h : ℕ, 0 < h → 2592*B*R.card ≤ h*h → R.card+1 ≤ 2^h → ¬OnSet G S R j h) ∧
      ∀ L ⊆ F, L.Nonempty → ∀ A : Pool n, A.card = w → UGrow.Fixed L A →
        L.card * B^n ≤ boosted_score B G j := by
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
    P.exists_max_image (fun p => boosted_score B p.1 (p.2.card-w)) pn
  obtain ⟨pair,gn,sw,fixed⟩ := mem_filter.mp mem
  have gf : G ⊆ F := mem_powerset.mp (mem_product.mp pair).1
  let j := S.card-w
  have eq : S.card = w+j := (Nat.add_sub_of_le sw).symm
  have best (H : Fam n) (R : Pool n) (hf : H ⊆ F) (hn : H.Nonempty)
      (wr : w ≤ R.card) (uni : UGrow.Fixed H R) :
      boosted_score B H (R.card-w) ≤ boosted_score B G j := high _ (valid hf hn wr uni)
  refine ⟨G,gf,gn,S,j,eq,fixed,?_,?_⟩
  · intro P h hp cost cheap extn
    obtain ⟨H,hg,hn,R,k,kh,sz,uni,more⟩ := boosted_refocus (le_refl P.card) gn fixed extn cost cheap
    change R.card = S.card + k at sz
    have rn : R.card ≤ n := by simpa using card_le_univ R
    have le := best H R (hg.trans gf) hn (by omega) uni
    rw [show R.card-w = j+k by omega] at le
    have strict : B^k < (4*B)^k := Nat.pow_lt_pow_left (by omega) (by omega)
    have bp' : 0 < B := by omega
    have pos : 0 < G.card*j.factorial :=
      Nat.mul_pos (card_pos.mpr gn) (Nat.factorial_pos _)
    apply le.not_gt
    unfold boosted_score
    calc
      _ = G.card*j.factorial * B^k * B^(n-(j+k)) := by
        rw [mul_assoc (G.card*j.factorial) (B^k),← pow_add,show k+(n-(j+k))=n-j by omega]
      _ < G.card*j.factorial * (4*B)^k * B^(n-(j+k)) :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left strict pos) (by positivity)
      _ ≤ _ := Nat.mul_le_mul_right _ more
  intro L lf ln A aw uni
  have le := best L A lf ln aw.ge uni
  simpa only [aw,Nat.sub_self,boosted_score,Nat.factorial_zero,mul_one,Nat.sub_zero] using le

private lemma boosted_secondhit {n t w k j J B : ℕ} (A S : Pool n) (G : Fam n) (a b : Word n)
    (ag : a ∈ G) (uni : UGrow.Fixed G S) (sz : S.card = w+j) (ac : A.card ≤ t+J)
    (wh : t = w+2*k) (kp : 1 ≤ k) (cost : 2592*B*(J+2*k) ≤ k*k) (cheap : n+1 ≤ 2^k)
    (stopped : ∀ R : Pool n, ∀ h : ℕ, 0 < h → 2592*B*R.card ≤ h*h →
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
  have scale : 2592*B*R.card ≤ h*h := by
    have kk : 2592*B*k ≤ k*k :=
      (Nat.mul_le_mul_left _ (show k ≤ J+2*k by omega)).trans cost
    have kb : 2592*B ≤ k := Nat.le_of_mul_le_mul_right kk kp
    calc
      _ ≤ 2592*B*((h-k)+(J+2*k)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2592*B*(h-k) + 2592*B*(J+2*k) := mul_add _ _ _
      _ ≤ k*(h-k) + k*k := Nat.add_le_add (Nat.mul_le_mul_right _ kb) cost
      _ = k*h := by rw [← mul_add,Nat.sub_add_cancel kh]
      _ ≤ h*h := Nat.mul_le_mul_right _ kh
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

private lemma boosted_getorder {n d t B w h j : ℕ} (dn : n = d+t) (bp : 2 ≤ B) (tb : t ≤ B^4) (wh : t = w+h)
    (F C G : Fam n) (cf : C ⊆ F) (big : n.descFactorial d ≤ 2*C.card)
    (S : Pool n) (sz : S.card = w+j) (uni : UGrow.Fixed G S)
    (a : Word n) (cover : UCost.Hit C w S a)
    (high : ∀ L ⊆ F, L.Nonempty → ∀ A : Pool n, A.card = w → UGrow.Fixed L A →
      L.card * B^n ≤ boosted_score B G j) :
    ∃ W : Pool n, W.card = t ∧ ∀ b ∈ C, UBound.dist a b W ≤ 1 + 5*h := by
  classical
  have dn' : d ≤ n := by omega
  have bp' : 0 < B := by omega
  have cp : 0 < C.card := Nat.pos_of_mul_pos_left ((Nat.descFactorial_pos.mpr dn').trans_le big)
  have mass : C.card * w.factorial * B^j ≤ n.factorial := by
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
    apply Nat.le_of_mul_le_mul_right _ (show 0 < B^n by positivity)
    calc
      _ = C.card * B^n * (w.factorial * B^j) := by ring
      _ ≤ (S.card.choose w * L.card) * B^n * (w.factorial * B^j) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ bd)
      _ = S.card.choose w * (L.card * B^n) * (w.factorial * B^j) := by ring
      _ ≤ S.card.choose w * boosted_score B G j * (w.factorial * B^j) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ top)
      _ = G.card * (S.card.choose w * w.factorial * j.factorial) * (B^(n-j) * B^j) := by
        unfold boosted_score
        ring
      _ = G.card * S.card.factorial * B^n := by
        rw [fac,← pow_add,Nat.sub_add_cancel (show j ≤ n by omega)]
      _ ≤ _ := Nat.mul_le_mul_right _ (UGrow.cap _ _ uni)
  have jl : j ≤ 1+4*h := by
    have prod := Nat.factorial_mul_descFactorial dn'
    rw [show n-d=t by omega] at prod
    have bill : t.factorial ≤ w.factorial * (B^4)^h := by
      have pay := Nat.factorial_mul_descFactorial (show h ≤ t by omega)
      rw [show t-h = w by omega] at pay
      exact pay.symm.le.trans (Nat.mul_le_mul_left _
        ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left tb _)))
    have val : B^j ≤ B^(1+4*h) := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos cp (Nat.factorial_pos w))
      calc
        _ ≤ n.factorial := mass
        _ = t.factorial * n.descFactorial d := prod.symm
        _ ≤ (w.factorial * (B^4)^h) * (B*C.card) :=
          Nat.mul_le_mul bill (big.trans (Nat.mul_le_mul_right _ bp))
        _ = _ := by rw [← pow_mul,pow_add B 1,pow_one]; ring
    exact le_of_not_gt fun bad => val.not_gt (Nat.pow_lt_pow_right (by omega) bad)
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

end UWide

open UWide UBound Finset USlice

theorem ulam_boosted_contraction {n t d k J w : ℕ} (dn : n = d+t)
    (D : ℕ) (dp : 2 ≤ D) (td : t ≤ D^4)
    (width : 8*k ≤ t) (kp : 0 < k) (cost : 2592*D*(J+8*k) ≤ (4*k)*(4*k))
    (cheapn : n+1 ≤ 2^(4*k)) (wp : 0 < w) (cap : 2^13*d ≤ w*k)
    (price : 2^12*(3*J+8*k+2)^2*(w+16*d) ≤ w^2*k^2)
    (F C : Fam n) (anti : Anti F d) (_cf : C ⊆ F) (big : n.descFactorial d ≤ 2*C.card)
    (W : Pool n) (wt : W.card = t) (ready : ∀ a ∈ C, Ready F W t J w a) :
    ∃ V : Pool n, V.card = t ∧ ∃ z : Word n, ∀ b ∈ C, UBound.dist z b V ≤ 1+40*k := by
  have val : 0 < n.descFactorial d := Nat.descFactorial_pos.mpr (by omega)
  have cn : C.Nonempty := card_pos.mp (by omega)
  let l := t-8*k
  have tl : t = l+8*k := by unfold l; omega
  -- Both rows in each comparison need an assigned support.
  obtain ⟨G,gc,gn,S,j,sz,uni,stop,high⟩ := boosted_focus dp (show l ≤ n by omega) cn
  obtain ⟨z,zg⟩ := gn
  have cover : UCost.Hit C l S z := by
    intro b hb
    obtain ⟨H,hf,bh,A,wa,ac,same,sp⟩ := ready b hb
    refine boosted_secondhit (B := D) (k := 4*k) A S G z b zg uni sz ac (by omega) (by omega)
      (by rw [show 2*(4*k) = 8*k by ring]; exact cost) cheapn stop ?_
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
  obtain ⟨V,vt,endbd⟩ := boosted_getorder dn dp td tl C C G (Subset.refl C)
    big S sz uni z cover high
  exact ⟨V,vt,z,by simpa only [show 5*(8*k) = 40*k by ring] using endbd⟩
