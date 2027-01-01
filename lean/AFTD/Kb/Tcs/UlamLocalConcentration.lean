import AFTD.Prelude
import AFTD.Kb.Tcs.UlamPowerParameters
import AFTD.Kb.Tcs.UlamPowerConcentration
import AFTD.Kb.Tcs.UlamSliceContraction
import AFTD.Kb.Tcs.UlamSupportStability
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.UlamSqrtConcentration
import AFTD.Kb.Tcs.UlamCommonOrderCore
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamLocalLinear
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.UlamFixedRatioAnticode

/-!
# ulam_local_concentration

Topic: combinatorics   Node: d3eff1846a82

Provenance: helper lemma. IN-3847, OP-4544. Dimension-free structural reduction of UFinal.iteration from ulam_power_parameters toward the absolute threshold in ulam_growing_anticode.

Let n=d+t, t at least four. Assume the stated numerical budgets and UFinal.Meet for pairs of spread groups at the indicated sizes and losses. If an Ulam anticode has at least n!/t! rows, some cylinder on t labels is missing at most a fraction 1/B of its rows. All numerical hypotheses use t and the budgets alone.
-/

namespace USlice
open UBound Finset

lemma secondhitLocal {n t w k j J : ℕ} (A S : Pool n) (G : Fam n) (a b : Word n)
    (ag : a ∈ G) (uni : UGrow.Fixed G S) (sz : S.card = w+j) (ac : A.card ≤ t+J)
    (wh : t = w+2*k) (kp : 1 ≤ k) (cost : 2592*(J+2*k) ≤ k*k)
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
  have sq (x : ℕ) : x*x + 2 ≤ 2*2^x := by
    induction x with
    | zero => decide
    | succ x ih =>
      have aux : 2*x ≤ x*x+1 := by
        cases x with
        | zero => decide
        | succ y => nlinarith
      rw [pow_succ]
      nlinarith
  have low : R.card+1 ≤ 2^h := by have := sq h; omega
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

namespace ULoad
open Finset UBound USlice UFixed
open scoped Classical

lemma focusLocal {n t d r k J w : ℕ} (dn : n = d+t) (log : t ≤ 2^r)
    (width : 20*k ≤ t) (kp : 0 < k) (cost : 2592*(J+20*k) ≤ (10*k)*(10*k))
    (F C : Fam n) (big : n.descFactorial d ≤ 2*C.card)
    (W : Pool n) (wt : W.card = t) (ready : ∀ a ∈ C, Strong F W t J w a)
    (pair : ∀ (A B : Pool n) (H I : Fam n) (a c : Word n), a ∈ H → c ∈ I →
        H ⊆ F → I ⊆ F → A.card ≤ t+J → B.card ≤ t+J → t ≤ (A ∩ B).card →
        Uniform H A → Uniform I B → Spread H A w → Spread I B w →
        n.descFactorial (n-A.card) ≤ 2^J * H.card →
        n.descFactorial (n-B.card) ≤ 2^J * I.card →
        ∃ L ⊆ A ∩ B, t ≤ L.card + 10*k ∧ Same a c L) :
    ∃ V : Pool n, V.card = t ∧ ∃ z : Word n, ∀ b ∈ C, UBound.dist z b V ≤ 20*k+1+20*k*r := by
  have val : 0 < n.descFactorial d := Nat.descFactorial_pos.mpr (by omega)
  have cn : C.Nonempty := card_pos.mp (by omega)
  let l := t-20*k
  have tl : t = l+20*k := by unfold l; omega
  obtain ⟨G,gc,gn,S,j,sz,uni,stop,high⟩ := focus (show l ≤ n by omega) cn
  obtain ⟨z,zg⟩ := gn
  have cover : UCost.Hit C l S z := by
    intro b hb
    obtain ⟨H,hf,bh,A,wa,ac,same,sp,mf⟩ := ready b hb
    refine secondhitLocal (k := 10*k) A S G z b zg uni sz ac (by omega) (by omega)
      (by omega) stop ?_
    intro q hq
    obtain ⟨K,kf,qk,B,wb,bc,same',sp',mg⟩ := ready q (gc hq)
    have meet : t ≤ (A ∩ B).card := wt.symm.le.trans (card_le_card (subset_inter wa wb))
    obtain ⟨L, ls, large, agree⟩ := pair A B H K b q bh qk hf kf ac bc meet same same' sp sp' mf mg
    exact ⟨L, ls.trans inter_subset_left, large, agree⟩
  obtain ⟨V,vt,endbd⟩ := getorder dn log tl C C G (Subset.refl C)
    big S sz uni z cover high
  exact ⟨V,vt,z,endbd⟩

end ULoad

namespace UFinal
open UBound USlice UFixed Finset
open scoped Classical

lemma nearCore {n t d J w B : ℕ} (dn : n=d+t) (ht : 4 ≤ t)
    (stab : 2^54*(128*J^2)^6 < t)
    (exactPair : Meet n t J w d 0)
    (F : Fam n) (anti : Anti F d) (W : Pool n) (wt : W.card = t)
    (C : Fam n) (cf : C ⊆ F)
    (large : (2*t)*n.descFactorial d ≤ (2*t+1)*C.card)
    (tiny : B*(n.descFactorial d-C.card) ≤ n.descFactorial d)
    (ready : ∀ a ∈ C, Strong F W t J w a) :
    ∃ (V : Pool n) (v : Word n), V.card = t ∧
        B*(n.descFactorial d - (F ∩ cylinder v (univ \ V)).card) ≤ n.descFactorial d := by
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
    obtain ⟨S,sub,sz,same⟩ := exactPair F anti (A c) (A e) (G c) (G e) c e cg ek gf kf cc ec
      (wt.symm.le.trans (card_le_card (subset_inter wc we))) uf uk sf sk df dk
    refine ⟨S,?_,sz,same⟩
    intro x hx
    by_cases xw : x ∈ W
    · exact mem_union_left _ xw
    obtain ⟨xc,xe⟩ := mem_inter.mp (sub hx)
    exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨xc,xw⟩,mem_sdiff.mpr ⟨xe,xw⟩⟩)
  obtain ⟨V,v,vt,pure⟩ := ulam_support_stability dn C W R wt small stab ht meet large
  have sub : C ⊆ F ∩ cylinder v (univ \ V) := by
    intro b hb
    refine mem_inter.mpr ⟨cf hb, ?_⟩
    rw [mem_cylinder]
    simpa using pure b hb
  exact ⟨V,v,vt,(Nat.mul_le_mul_left B (Nat.sub_le_sub_left (card_le_card sub) _)).trans tiny⟩

end UFinal

open UBound USlice UFixed UFinal Finset
open scoped Classical

theorem ulam_local_concentration {n t d U w J r B : ℕ} (dn : n=d+t) (ht : 4 ≤ t)
    (tl : t ≤ 2^r) (high : 2*t+1 ≤ B) (wp : 0 < w) (wc : 2*w ≤ t)
    (base : (t+1)*B*(2*t*(t+1))^U ≤ 2^J) (stab : 2^54*(128*J^2)^6 < t)
    (exactPair : Meet n t J w d 0)
    (steps : ∀ l : ℕ, U < l → l ≤ t → ∃ j k : ℕ,
      (t+1)*B*(2*t*(t+1))^l ≤ 2^j ∧ 0 < k ∧ 20*k+1+20*k*r < l ∧
      2592*(j+20*k) ≤ (10*k)*(10*k) ∧ Meet n t j w d (10*k))
    (F : Fam n) (anti : Anti F d) (big : n.descFactorial d ≤ F.card) :
    ∃ (V : Pool n) (v : Word n), V.card = t ∧
        B*(n.descFactorial d - (F ∩ cylinder v (univ \ V)).card) ≤ n.descFactorial d := by
  classical
  let M := n.descFactorial d
  let Z := (t+1)*B
  have step (u : ℕ) (ut : u ≤ t) (P : Fam n) (pf : P ⊆ F)
      (cap : Z*M ≤ Z*P.card + (t-u)*M) (W : Pool n) (wt : W.card = t)
      (a : Word n) (near : ∀ b ∈ P, UBound.dist a b W ≤ u) :
      ∃ (V : Pool n) (v : Word n), V.card = t ∧
        B*(n.descFactorial d - (F ∩ cylinder v (univ \ V)).card) ≤ n.descFactorial d := by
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
        exact nearCore dn ht stab exactPair F anti W wt C (cp.trans pf)
          large tiny ready
      obtain ⟨j,q,bill,qp,drop,ct,pair⟩ := steps u (by omega) ut
      obtain ⟨C,cp,_,large,cont,ready⟩ := pick j bill
      have half : M ≤ 2*C.card := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*t by omega)
        rw [← mul_assoc]
        exact large.trans (Nat.mul_le_mul_right _ (by omega))
      have width : 20*q ≤ t := by omega
      obtain ⟨V,vt,z,nz⟩ := ULoad.focusLocal dn tl width qp ct F C half W wt ready (pair F anti)
      exact ih _ drop (by omega) C (cp.trans pf) (cont _ drop) V vt z nz
  obtain ⟨W,_,wt⟩ := exists_subset_card_eq (show t ≤ (univ : Pool n).card by
    rw [card_univ,Fintype.card_fin]; omega)
  refine step t le_rfl F (Subset.refl F) ?_ W wt 1 ?_
  · exact (Nat.mul_le_mul_left Z big).trans (Nat.le_add_right _ _)
  intro b _
  obtain ⟨D,sub,eq,_⟩ := deletion 1 b W
  exact eq.ge.trans ((card_le_card sub).trans wt.le)
