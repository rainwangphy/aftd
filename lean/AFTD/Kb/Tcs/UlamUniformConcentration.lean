import AFTD.Prelude
import AFTD.Kb.Tcs.UlamLocalSecondHit
import AFTD.Kb.Tcs.UlamPolylogAnticode
import AFTD.Kb.Tcs.UlamSliceContraction
import AFTD.Kb.Tcs.UlamPowerConcentration
import AFTD.Kb.Tcs.UlamPowerParameters
import AFTD.Kb.Tcs.UlamSupportStability
import AFTD.Kb.Tcs.UlamFixedRatioAnticode
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamSqrtConcentration

/-!
# ulam_uniform_concentration

Topic: combinatorics   Node: 7dfee5cf84c6

Provenance: helper lemma. IN-3879, OP-4544. Dimension-free priority comparison for ulam_long_rows_anticode, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2.

Assume both displayed uniform support comparison estimates, the positive loss test above radius 2^(6a) and the zero loss test at the final radius. Then for all sufficiently large t and all n=d+t, each anticode of size at least (2t+1)/(2t+2) times n descending d contains a subfamily in a common t-order omitting at most n descending d divided by 2 to the power ceil(log₂(t+2))^12 members of the original family.
-/

set_option maxHeartbeats 1200000
open UBound USlice Finset

namespace ULocalLength
open UFixed
open scoped Classical

-- The order from the second maximum pays a logarithm of t only.
private lemma focusOrder {n t d r k J w : ℕ} (dn : n = d+t) (log : t ≤ 2^r)
    (width : 20*k ≤ t) (kp : 0 < k) (cost : 2592*(J+20*k) ≤ (10*k)*(10*k))
    (cheapn : t+J+1 ≤ 2^(10*k)) (F C : Fam n) (big : n.descFactorial d ≤ 2*C.card)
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
    refine ulam_local_second_hit (k := 10*k) A S G z b zg uni sz ac (by omega) (by omega)
      (by omega) cheapn stop ?_
    intro q hq
    obtain ⟨K,kf,qk,B,wb,bc,same',sp',mg⟩ := ready q (gc hq)
    have meet : t ≤ (A ∩ B).card := wt.symm.le.trans (card_le_card (subset_inter wa wb))
    obtain ⟨L, ls, large, agree⟩ := pair A B H K b q bh qk hf kf ac bc meet same same' sp sp' mf mg
    exact ⟨L, ls.trans inter_subset_left, large, agree⟩
  obtain ⟨V,vt,endbd⟩ := getorder dn log tl C C G (Subset.refl C)
    big S sz uni z cover high
  exact ⟨V,vt,z,endbd⟩

private lemma close {n t d J w : ℕ} (dn : n=d+t) (ht : 4 ≤ t)
    (stab : 2^54*(128*J^2)^6 < t) (exactPair : UFinal.Meet n t J w d 0)
    (F : Fam n) (anti : Anti F d) (W : Pool n) (wt : W.card = t)
    (C : Fam n) (large : (2*t)*n.descFactorial d ≤ (2*t+1)*C.card)
    (ready : ∀ a ∈ C, Strong F W t J w a) :
    ∃ (V : Pool n) (v : Word n), V.card = t ∧ ∀ a ∈ C, Same a v V := by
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
  exact ulam_support_stability dn C W R wt small stab ht meet large

private lemma iteration {n t d U w J r B : ℕ} (dn : n=d+t) (ht : 4 ≤ t)
    (tl : t ≤ 2^r) (charge : 2^((Nat.clog 2 (t+2))^12) ≤ B)
    (high : (2*t+1)*(2*t+2) ≤ B) (wp : 0 < w) (wc : 2*w ≤ t)
    (base : (t+1)*B*(2*t*(t+1))^U ≤ 2^J) (stab : 2^54*(128*J^2)^6 < t)
    (exactPair : UFinal.Meet n t J w d 0)
    (steps : ∀ l : ℕ, U < l → l ≤ t → ∃ j k : ℕ,
      (t+1)*B*(2*t*(t+1))^l ≤ 2^j ∧ 0 < k ∧ 20*k+1+20*k*r < l ∧
      2592*(j+20*k) ≤ (10*k)*(10*k) ∧ t+j+1 ≤ 2^(10*k) ∧ UFinal.Meet n t j w d (10*k))
    (F : Fam n) (anti : Anti F d) (big : (2*t+1)*n.descFactorial d ≤ (2*t+2)*F.card) :
    ∃ (V : Pool n) (v : Word n), V.card = t ∧ ∃ G ⊆ F, (∀ a ∈ G, Same a v V) ∧
        2^((Nat.clog 2 (t+2))^12)*(F.card-G.card) ≤ n.descFactorial d := by
  classical
  let M := n.descFactorial d
  let Z := (t+1)*B
  have step (u : ℕ) (ut : u ≤ t) (P : Fam n) (pf : P ⊆ F)
      (cap : Z*F.card ≤ Z*P.card + (t-u)*M) (W : Pool n) (wt : W.card = t)
      (a : Word n) (near : ∀ b ∈ P, UBound.dist a b W ≤ u) :
      ∃ (V : Pool n) (v : Word n), V.card = t ∧ ∃ G ⊆ F, (∀ a ∈ G, Same a v V) ∧
        2^((Nat.clog 2 (t+2))^12)*(F.card-G.card) ≤ n.descFactorial d := by
    induction u using Nat.strong_induction_on generalizing P W a with
    | h u ih =>
      have pick (j : ℕ) (bill : Z*(2*t*(t+1))^u ≤ 2^j) :
          ∃ C ⊆ P, B*(F.card-C.card) ≤ M ∧ (2*t)*M ≤ (2*t+1)*C.card ∧
          (∀ v < u, Z*F.card ≤ Z*C.card+(t-v)*M) ∧ ∀ b ∈ C, Strong F W t j w b := by
        obtain ⟨C,cp,loss,ready⟩ := strongCert dn P W wt wp wc bill (local_split P W a wt ht near)
        rw [card_sdiff_of_subset cp] at loss
        have total : Z*F.card ≤ Z*C.card + ((t-u)+1)*M := by
          have up := Nat.mul_le_mul_left Z (show P.card ≤ C.card + (P.card-C.card) by omega)
          rw [mul_add] at up
          rw [add_mul,one_mul]
          omega
        have tiny : B*(F.card-C.card) ≤ M := by
          apply Nat.le_of_mul_le_mul_left _ (show 0 < t+1 by omega)
          rw [←mul_assoc, Nat.mul_sub]
          have g := Nat.mul_le_mul_right M (show t-u+1 ≤ t+1 by omega)
          change Z*F.card - Z*C.card ≤ _
          omega
        have large : (2*t)*M ≤ (2*t+1)*C.card := by
          have allowance := (Nat.mul_le_mul_right (F.card-C.card) high).trans tiny
          have cover := Nat.mul_le_mul_left ((2*t+1)*(2*t+2))
            (show F.card ≤ C.card + (F.card-C.card) by omega)
          have initial := Nat.mul_le_mul_left (2*t+1) big
          apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*t+2 by omega)
          change (2*t+1)*((2*t+1)*M) ≤ _ at initial
          linarith only [allowance,cover,initial]
        refine ⟨C,cp,tiny,large,fun v vu => total.trans
          (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (by omega))),?_⟩
        intro b hb
        obtain ⟨G,gp,rest⟩ := ready b hb
        exact ⟨G,gp.trans pf,rest⟩
      by_cases done : u ≤ U
      · have cheap : Z*(2*t*(t+1))^u ≤ 2^J :=
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) done)).trans base
        obtain ⟨C,cp,tiny,large,_,ready⟩ := pick J cheap
        obtain ⟨V,v,vt,pure⟩ := close dn ht stab exactPair F anti W wt C large ready
        exact ⟨V,v,vt,C,cp.trans pf,pure,(Nat.mul_le_mul_right _ charge).trans tiny⟩
      obtain ⟨j,q,bill,qp,drop,ct,cn,pair⟩ := steps u (by omega) ut
      obtain ⟨C,cp,_,large,cont,ready⟩ := pick j bill
      have half : M ≤ 2*C.card := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*t by omega)
        rw [← mul_assoc]
        exact large.trans (Nat.mul_le_mul_right _ (by omega))
      have width : 20*q ≤ t := by omega
      obtain ⟨V,vt,z,nz⟩ := focusOrder dn tl width qp ct cn F C half W wt ready (pair F anti)
      exact ih _ drop (by omega) C (cp.trans pf) (cont _ drop) V vt z nz
  obtain ⟨W,_,wt⟩ := exists_subset_card_eq (show t ≤ (univ : Pool n).card by
    rw [card_univ,Fintype.card_fin]; omega)
  refine step t le_rfl F (Subset.refl F) ?_ W wt 1 ?_
  · exact Nat.le_add_right _ _
  intro b _
  obtain ⟨D,sub,eq,_⟩ := deletion 1 b W
  exact eq.ge.trans ((card_le_card sub).trans wt.le)

private lemma score {t a v l : ℕ} (vp : 256 ≤ v) (av : 65536*v ≤ a) (tl : t+1 ≤ 2^(2^v))
    (large : 2^(6*a) ≤ l) :
    (t+1)*2^(2^(6*a))*(2*t*(t+1))^l ≤ 2^(16*a*(2^v*l)) := by
  let r := 2^v
  have rp : 0 < r := by unfold r; positivity
  have lr : r ≤ l := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : v ≤ 6*a)).trans large
  have row : 2*t*(t+1) ≤ 2^(1+r+r) := by
    rw [pow_add,pow_add,pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Nat.le_succ t).trans tl)) tl
  have e : 1+r+r ≤ 3*r := by omega
  have a1 : 1 ≤ a := by omega
  have p := Nat.mul_le_mul_right l e
  have q := Nat.le_mul_of_pos_left l rp
  have f := Nat.le_mul_of_pos_left (r*l) a1
  refine (Nat.mul_le_mul (Nat.mul_le_mul tl (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) large))
    (Nat.pow_le_pow_left row l)).trans ?_
  change (2:ℕ)^r * 2^l * (2^(1+r+r))^l ≤ 2^(16*a*(r*l))
  rw [← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
  nlinarith only [p,q,lr,f]

-- The only exponential cutoff for the second score is on t plus the support excess.
private lemma cutoff {t k j r : ℕ} (kp : 0 < k) (rk : r ≤ k)
    (th : t+1 ≤ 2^r) (ct : 2592*(j+20*k) ≤ (10*k)*(10*k)) :
    t+j+1 ≤ 2^(10*k) := by
  have jk : j ≤ k*k := by nlinarith only [ct, Nat.zero_le k, Nat.zero_le j]
  have kb : k ≤ 2^k := (Nat.lt_two_pow_self (n := k)).le
  have jl : j ≤ 2^(k+k) := by
    rw [pow_add]
    exact jk.trans (Nat.mul_le_mul kb kb)
  have tl : t+1 ≤ 2^(k+k) :=
    th.trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show k+k+1 ≤ 10*k by omega))
  rw [pow_succ]
  omega

private lemma middle {n t d a v : ℕ}
    (mid : ∀ {n t d a v : ℕ}, n=d+t → 4 ≤ t → 256 ≤ v → 65536*v ≤ a → a ≤ 2^v →
      t+2 ≤ 2^(2^v) → ∀ l : ℕ, 2^(6*a) < l → l ≤ t →
      UFinal.Meet n t (16*a*(2^v*l)) (t/2) d (10*(l/2^(2*v)+1)))
    (dn : n=d+t) (ht : 4 ≤ t) (vp : 256 ≤ v)
    (av : 65536*v ≤ a) (au : a ≤ 2^v)
    (tt : t+2 ≤ 2^(2^v))
    (l : ℕ) (high : 2^(6*a) < l) (lt : l ≤ t) :
    ∃ j k : ℕ,
      (t+1)*2^(2^(6*a))*(2*t*(t+1))^l ≤ 2^j ∧ 0 < k ∧ 20*k+1+20*k*2^v < l ∧
      2592*(j+20*k) ≤ (10*k)*(10*k) ∧ t+j+1 ≤ 2^(10*k) ∧ UFinal.Meet n t j (t/2) d (10*k) := by
  have ap : 64 ≤ a := by omega
  have room : 16384*1*(3*v) ≤ a := by omega
  have pv : 8 ≤ 3*v := by omega
  have va := au.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : v ≤ 3*v))
  obtain ⟨tk,_,drop,kl,_⟩ := UFinal.midprice vp av au high lt
  let k := l/2^(2*v)+1
  have kp : 0 < k := Nat.succ_pos _
  have small : 0+2 ≤ 2^(8*a*1) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ 8*a*1 by omega)
  obtain ⟨_,ct,_⟩ := ULoad.coreprice ap pv (show 0<1 by decide) va room tk kl small
  have vk : 2^v ≤ k := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : v ≤ 4*a)).trans kl
  have th : t+1 ≤ 2^(2^v) := by omega
  exact ⟨_, k, score vp av th high.le, kp, drop, ct,
    cutoff kp vk th ct, mid dn ht vp av au tt l high lt⟩

private lemma charge {t a v : ℕ} (vp : 256 ≤ v) (av : 65536*v ≤ a)
    (tt : t+2 ≤ 2^(2^v)) :
    2^((Nat.clog 2 (t+2))^12) ≤ 2^(2^(6*a)) ∧ (2*t+1)*(2*t+2) ≤ 2^(2^(6*a)) := by
  have small : 2^v+1 ≤ 2^(6*a) := by
    have h := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : v+1 ≤ 6*a)
    rw [pow_succ] at h
    have e : 0 < (2:ℕ)^v := by positivity
    omega
  constructor
  · apply Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    refine (Nat.pow_le_pow_left (Nat.clog_le_of_le_pow tt) 12).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have r : 2*t+2 ≤ 2^(2^v+1) := by rw [pow_succ]; omega
    refine (Nat.mul_le_mul ((show 2*t+1 ≤ 2*t+2 by omega).trans r) r).trans ?_
    rw [←pow_add]
    have u := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : v+2 ≤ 6*a)
    rw [pow_add] at u
    have vp' : 0 < (2:ℕ)^v := by positivity
    exact Nat.pow_le_pow_right (by decide) (by omega)

-- A fixed power of the bit length is eventually smaller than the argument.
private lemma threshold (p : ℕ) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → (Nat.log 2 (t+2)+2)^p ≤ t := by
  have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) p
    (show (1:ℝ) < 2 by norm_num)
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.1 (h.bound (show (0:ℝ) < 1/8 by norm_num))
  refine ⟨2^k+2,fun t ht => ?_⟩
  let m := Nat.log 2 (t+2) + 2
  have kl : k ≤ Nat.log 2 (t+2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have size := hk m (by unfold m; omega)
  change ‖(m:ℝ)^p‖ ≤ (1/8:ℝ) * ‖(2:ℝ)^m‖ at size
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)^p),
    abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^m)] at size
  have le : 8*m^p ≤ 2^m := by
    exact_mod_cast (show (8:ℝ)*(m:ℝ)^p ≤ (2:ℝ)^m by linarith only [size])
  have tw : 2^m ≤ (t+2)*4 := by
    unfold m
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ (by omega : t+2 ≠ 0))
  change m^p ≤ t
  have tt : 2 ≤ t := (Nat.le_add_left _ _).trans ht
  omega

end ULocalLength

open ULocalLength

theorem ulam_uniform_concentration (mid : ∀ {n t d a v : ℕ}, n=d+t → 4 ≤ t → 256 ≤ v → 65536*v ≤ a → a ≤ 2^v →
      t+2 ≤ 2^(2^v) → ∀ l : ℕ, 2^(6*a) < l → l ≤ t →
      UFinal.Meet n t (16*a*(2^v*l)) (t/2) d (10*(l/2^(2*v)+1)))
    (last : ∀ {n t d J u v a : ℕ}, n=d+t → 4 ≤ t → 64 ≤ u → 256 ≤ v → v ≤ u →
      64 ≤ a → 262144*a ≤ u → 2^(7*u) ≤ t → t ≤ 2^(8*u) → t+2 ≤ 2^(2^v) →
      J ≤ 2^(7*a) → UFinal.Meet n t J (t/2) d 0) :
    ∃ T : ℕ, ∀ n t d : ℕ, n=d+t → T ≤ t →
      ∀ F : Fam n, Anti F d → (2*t+1)*n.descFactorial d ≤ (2*t+2)*F.card →
        ∃ (V : Pool n) (v : Word n), V.card = t ∧ ∃ G ⊆ F, (∀ a ∈ G, Same a v V) ∧
        2^((Nat.clog 2 (t+2))^12)*(F.card-G.card) ≤ n.descFactorial d := by
  obtain ⟨T,growth⟩ := ULocalLength.threshold (2^50)
  refine ⟨T,fun n t d dn ht F anti big => ?_⟩
  obtain ⟨u,v,hu,vp,us,au,tl,tu,tt⟩ := UPoly.params (le_refl t) (growth t ht)
  let a := 65536*v
  have ap : 64 ≤ a := by unfold a; omega
  have av : 65536*v ≤ a := le_rfl
  have vu : v ≤ u := by omega
  have th : t+1 ≤ 2^(2^v) := by omega
  have four : 4 ≤ t :=
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 2 ≤ 7*u by omega)).trans tl
  obtain ⟨ju,stab⟩ := UFinal.finalSize vp av au us tl
  obtain ⟨amount,high⟩ := charge vp av tt
  exact iteration (U := 2^(6*a)) dn four (show t ≤ 2^(2^v) by omega)
    amount high (show 0 < t/2 by omega) (by omega)
    (score vp av th le_rfl) stab (last dn four hu vp vu ap us tl tu tt ju)
    (middle mid dn four vp av au tt) F anti big
