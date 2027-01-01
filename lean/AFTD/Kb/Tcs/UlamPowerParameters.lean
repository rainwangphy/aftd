import AFTD.Prelude
import AFTD.Kb.Tcs.UlamMaskedOrdersMeet
import AFTD.Kb.Tcs.UlamPowerConcentration
import AFTD.Kb.Tcs.UlamConditionedOrdersLoss
import AFTD.Kb.Tcs.UlamFrequentSuborder
import AFTD.Kb.Tcs.UlamSupportStability
import AFTD.Kb.Tcs.UlamSparseDeficit
import AFTD.Kb.Tcs.UlamFixedRatioAnticode
import AFTD.Kb.Tcs.UlamSliceContraction
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamLocalLinear
import AFTD.Kb.Tcs.UlamSpreadOrdersLoss

/-!
# ulam_power_parameters

Topic: combinatorics   Node: 52bd86e69950

Provenance: helper lemma. IN-3847, OP-4544. Sections 4–6 of state/campaigns/ulam_anticode_conjecture/coupling.md, for Conjecture 1 in arXiv:2403.02276 and Problem 2 in Section 6 of arXiv:2612.40620.

Under the stated five integer scale tests, let n=d+t. An anticode in the Ulam metric on permutations of n labels of diameter at most d with at least n descending d elements must consist of exactly the extensions of one fixed relative order on t labels.
-/

set_option maxHeartbeats 1200000

namespace UFinal
open UBound USlice UFixed Finset
open scoped Classical

def Meet (n t j w d k : ℕ) : Prop :=
  ∀ (F : Fam n), Anti F d →
  ∀ (A B : Pool n) (H I : Fam n) (a c : Word n), a ∈ H → c ∈ I →
    H ⊆ F → I ⊆ F → A.card ≤ t+j → B.card ≤ t+j → t ≤ (A ∩ B).card →
    Uniform H A → Uniform I B → Spread H A w → Spread I B w →
    n.descFactorial (n-A.card) ≤ 2^j*H.card →
    n.descFactorial (n-B.card) ≤ 2^j*I.card →
    ∃ L ⊆ A ∩ B, t ≤ L.card + k ∧ Same a c L

lemma close {n t d r J w B : ℕ} (dn : n=d+t) (dp : 0 < d) (ht : 4 ≤ t)
    (rp : 1 ≤ r) (nl : n+1 ≤ 2^r) (wide : 2^100*r^2 ≤ t)
    (charge : 2^(2^300*r^4) ≤ B) (stab : 2^54*(128*J^2)^6 < t)
    (exactPair : Meet n t J w d 0)
    (F : Fam n) (anti : Anti F d) (W : Pool n) (wt : W.card = t)
    (big : n.descFactorial d ≤ F.card) (C : Fam n) (cf : C ⊆ F)
    (large : (2*t)*n.descFactorial d ≤ (2*t+1)*C.card)
    (tiny : B*(n.descFactorial d-C.card) ≤ n.descFactorial d)
    (ready : ∀ a ∈ C, Strong F W t J w a) :
    ∃ (Q : Pool n) (v : Word n), Q.card = d ∧ F = cylinder v Q := by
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
  have dc : (univ \ V).card = d := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  let Y := cylinder v (univ \ V)
  have mem (a : Word n) : a ∈ Y ↔ Same a v V := by
    unfold Y
    rw [mem_cylinder]
    simp
  have yc : Y.card = n.descFactorial d := by unfold Y; rw [card_cylinder,dc]
  refine ⟨_,v,dc,eq_of_subset_of_card_le ?_ (yc.le.trans big)⟩
  intro b hb
  by_contra bad
  have small' : 2^(2^300*r^4)*(n.descFactorial d - (F ∩ Y).card) ≤ n.descFactorial d := by
    have l := card_le_card (subset_inter cf (show C ⊆ Y from fun a ha => (mem a).mpr (pure a ha)))
    exact (Nat.mul_le_mul charge (Nat.sub_le_sub_left l _)).trans tiny
  have z := ulam_sparse_deficit dn dp rp nl wide V vt v (F \ Y) (F ∩ Y)
    ⟨b,mem_sdiff.mpr ⟨hb,bad⟩⟩
    (fun x hx hs => (mem_sdiff.mp hx).2 ((mem x).mpr hs))
    (fun x hx => (mem x).mp (mem_inter.mp hx).2)
    (fun x hx y hy => by
      have := anti x (mem_sdiff.mp hx).1 y (mem_inter.mp hy).1
      omega) small'
  have one : (F \ Y).card ≤ 2^(2^120*r^3)*(F \ Y).card :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have e := card_sdiff_add_card_inter F Y
  omega


lemma iteration {n t d U w J r B : ℕ} (dn : n=d+t) (dp : 0 < d) (ht : 4 ≤ t)
    (rp : 1 ≤ r) (nl : n+1 ≤ 2^r) (wide : 2^100*r^2 ≤ t)
    (charge : 2^(2^300*r^4) ≤ B) (high : 2*t+1 ≤ B) (wp : 0 < w) (wc : 2*w ≤ t)
    (base : (t+1)*B*(2*t*(t+1))^U ≤ 2^J) (stab : 2^54*(128*J^2)^6 < t)
    (exactPair : Meet n t J w d 0)
    (steps : ∀ l : ℕ, U < l → l ≤ t → ∃ j k : ℕ,
      (t+1)*B*(2*t*(t+1))^l ≤ 2^j ∧ 0 < k ∧ 20*k+1+20*k*r < l ∧
      2592*(j+20*k) ≤ (10*k)*(10*k) ∧ n+1 ≤ 2^(10*k) ∧ Meet n t j w d (10*k))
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
        exact close dn dp ht rp nl wide charge stab exactPair F anti W wt big C (cp.trans pf)
          large tiny ready
      obtain ⟨j,q,bill,qp,drop,ct,cn,pair⟩ := steps u (by omega) ut
      obtain ⟨C,cp,_,large,cont,ready⟩ := pick j bill
      have half : M ≤ 2*C.card := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*t by omega)
        rw [← mul_assoc]
        exact large.trans (Nat.mul_le_mul_right _ (by omega))
      have tl : t ≤ 2^r := by omega
      have width : 20*q ≤ t := by omega
      obtain ⟨V,vt,z,nz⟩ := ULoad.focusOrder dn tl width qp ct cn F C half W wt ready (pair F anti)
      exact ih _ drop (by omega) C (cp.trans pf) (cont _ drop) V vt z nz
  obtain ⟨W,_,wt⟩ := exists_subset_card_eq (show t ≤ (univ : Pool n).card by
    rw [card_univ,Fintype.card_fin]; omega)
  refine step t le_rfl F (Subset.refl F) ?_ W wt 1 ?_
  · exact (Nat.mul_le_mul_left Z big).trans (Nat.le_add_right _ _)
  intro b _
  obtain ⟨D,sub,eq,_⟩ := deletion 1 b W
  exact eq.ge.trans ((card_le_card sub).trans wt.le)

end UFinal


namespace UFinal
open UBound USlice Finset
open scoped Classical

lemma score {t a v l : ℕ} (vp : 256 ≤ v) (av : 65536*v ≤ a) (tl : t+1 ≤ 2^(2^v))
    (large : 2^(6*a) ≤ l) :
    (t+1)*2^(2^300*(2^v)^4)*(2*t*(t+1))^l ≤ 2^(16*a*(2^v*l)) := by
  let r := 2^v
  have rp : 0 < r := by unfold r; positivity
  have lr : r ≤ l := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : v ≤ 6*a)).trans large
  have cap : 2^300*r^4 ≤ l := by
    unfold r
    rw [← pow_mul,← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans large
  have row : 2*t*(t+1) ≤ 2^(1+r+r) := by
    rw [pow_add,pow_add,pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Nat.le_succ t).trans tl)) tl
  have e : 1+r+r ≤ 3*r := by omega
  have a1 : 1 ≤ a := by omega
  have p := Nat.mul_le_mul_right l e
  have q := Nat.le_mul_of_pos_left l rp
  have f := Nat.le_mul_of_pos_left (r*l) a1
  refine (Nat.mul_le_mul (Nat.mul_le_mul tl (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) cap))
    (Nat.pow_le_pow_left row l)).trans ?_
  change (2:ℕ)^r * 2^l * (2^(1+r+r))^l ≤ 2^(16*a*(r*l))
  rw [← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
  nlinarith only [p,q,lr,f]

lemma finalSize {t u v a : ℕ} (vp : 256 ≤ v) (av : 65536*v ≤ a) (au : a ≤ 2^v)
    (us : 262144*a ≤ u) (tl : 2^(7*u) ≤ t) :
    let J := 16*a*(2^v*2^(6*a))
    J ≤ 2^(7*a) ∧ 2^54*(128*J^2)^6 < t := by
  intro J
  have j : J ≤ 2^(7*a) := by
    unfold J
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 au)).trans ?_
    rw [show 16 = (2:ℕ)^4 by norm_num,← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨j,lt_of_lt_of_le ?_ tl⟩
  have cost := Nat.pow_le_pow_left (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left j 2)) 6
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ cost) ?_
  rw [show 128 = (2:ℕ)^7 by norm_num,← pow_mul,← pow_add,← pow_mul,← pow_add]
  exact pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (by omega)

lemma tiny {t v : ℕ} (vp : 256 ≤ v) (tl : t+1 ≤ 2^(2^v)) :
    2*t+1 ≤ 2^(2^300*(2^v)^4) := by
  have rp : 0 < 2^v := by positivity
  have e := Nat.pow_le_pow_right (by positivity : 0 < (2:ℕ)^v) (by decide : 1 ≤ 4)
  rw [pow_one] at e
  have m : 2^v+1 ≤ 2^300*(2^v)^4 := by
    have f := Nat.mul_le_mul_right ((2:ℕ)^v) (by decide : 2 ≤ (2:ℕ)^300)
    exact le_trans (by omega) (f.trans (Nat.mul_le_mul_left _ e))
  have z := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) m
  rw [pow_succ] at z
  omega
end UFinal

set_option maxHeartbeats 1200000

namespace UFinal

private lemma choose_bound {a q v : ℕ} (qp : 0 < q) (cap : 3*a ≤ 2^(5*v)*q) :
    a.choose q ≤ 2^(5*v*q) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q^q by positivity)
  refine (UThick.quota_choose a q).trans ((Nat.pow_le_pow_left cap q).trans_eq ?_)
  rw [mul_pow, ← pow_mul]

private lemma capacities {t u v k : ℕ} (vp : 8 ≤ v) (kp : 0 < k)
    (uv : u ≤ 2^v) (tk : t ≤ 2^v*k) :
    3*(256*(16*u*t+1+1)) ≤ 2^(5*v)*k ∧
    3*(2*(t+16*u*t+1)+k) ≤ 2^(5*v)*k := by
  have small : k ≤ 2^v*k := Nat.le_mul_of_pos_left _ (by positivity)
  have big : 2^v*k ≤ 2^v*(2^v*k) := Nat.le_mul_of_pos_left _ (by positivity)
  have h := Nat.mul_le_mul uv tk
  have cap : 16384*(2^v*(2^v*k)) ≤ 2^(5*v)*k := by
    rw [show (16384:ℕ) = 2^14 by norm_num, ← mul_assoc (2^v) (2^v) k,
      ← mul_assoc _ _ k, ← pow_add, ← pow_add]
    exact Nat.mul_le_mul_right k (Nat.pow_le_pow_right (by decide) (by omega))
  rw [mul_assoc 16 u t]
  constructor <;> omega

private lemma factorial_lower {u k : ℕ} (hu : 64 ≤ u) (kl : 2^(4*u) ≤ k) :
    2^(u*k) ≤ k.factorial := by
  have power : k^k ≤ 3^k * k.factorial := by
    have e : Real.exp (k : ℝ) ≤ (3:ℝ)^k := by
      rw [← Real.exp_one_pow k]
      exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
    have ratio := (Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k).trans e
    have le := (div_le_iff₀ (show (0:ℝ) < k.factorial by positivity)).mp ratio
    exact_mod_cast le
  have base : 3*2^u ≤ k := by
    calc
      _ ≤ 2^2*2^u := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2^(2+u) := (pow_add _ _ _).symm
      _ ≤ _ := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 2+u ≤ 4*u)).trans kl
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^k by positivity)
  rw [pow_mul (2:ℕ) u k, ← mul_pow]
  exact (Nat.pow_le_pow_left base k).trans power

private lemma mid_scale {l a v : ℕ} (vp : 256 ≤ v) (av : 65536*v ≤ a)
    (high : 2^(6*a) < l) :
    let k := l/2^(2*v) + 1
    2^v*l ≤ 2^(3*v)*k ∧ 20*k+1+20*k*2^v < l ∧ 2^(4*a) ≤ k := by
  intro k
  have dp : 0 < (2:ℕ)^(2*v) := by positivity
  have lo : 2^(4*a) ≤ l/2^(2*v) := by
    rw [Nat.le_div_iff_mul_le dp, ← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (by omega : 4*a+2*v ≤ 6*a)).trans high.le
  have lp : 0 < l/2^(2*v) := lt_of_lt_of_le (by positivity) lo
  have kp : 0 < k := by unfold k; omega
  have big : l < k*2^(2*v) := (Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self _)
  have gap : 128*2^v ≤ 2^(2*v) := by
    rw [show (128:ℕ) = 2^7 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have room : 64*(k*2^v) ≤ l := by
    calc
      _ ≤ 64*((2*(l/2^(2*v)))*2^v) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (by unfold k; omega))
      _ = (l/2^(2*v))*(128*2^v) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ gap).trans (Nat.div_mul_le_self _ _)
  refine ⟨?_,?_,lo.trans (Nat.le_succ _)⟩
  · calc
      _ ≤ 2^v*(k*2^(2*v)) := Nat.mul_le_mul_left _ big.le
      _ = _ := by rw [mul_comm k, ← mul_assoc, ← pow_add, show v+2*v=3*v by omega]
  · have h : k ≤ k*2^v := Nat.le_mul_of_pos_right _ (by positivity)
    rw [mul_assoc 20 k]
    omega

private lemma mid_cap {t l a v k : ℕ} (vp : 256 ≤ v) (au : a ≤ 2^v)
    (lt : l ≤ t) (kp : 0 < k) (kt : k ≤ t) :
    3*(2*(t+16*a*(2^v*l)+1)+k) ≤ 2^(4*v)*t := by
  have small : t ≤ 2^v*t := Nat.le_mul_of_pos_left _ (by positivity)
  have big : 2^v*t ≤ 2^v*(2^v*t) := Nat.le_mul_of_pos_left _ (by positivity)
  have h := Nat.mul_le_mul au (Nat.mul_le_mul_left (2^v) lt)
  have cap : 128*(2^v*(2^v*t)) ≤ 2^(4*v)*t := by
    rw [show (128:ℕ) = 2^7 by norm_num, ← mul_assoc (2^v) (2^v) t,
      ← mul_assoc _ _ t, ← pow_add, ← pow_add]
    exact Nat.mul_le_mul_right t (Nat.pow_le_pow_right (by decide) (by omega))
  rw [mul_assoc 16 a]
  omega

-- Keep the factor t when bounding the number of insertion positions,
-- since t may be arbitrarily large relative to the current radius.
private lemma mid_choose {a v k t M : ℕ} (vp : 256 ≤ v) (av : 65536*v ≤ a)
    (kl : 2^(4*a) ≤ k) (kt : 20*k ≤ t) (cap : 3*M ≤ 2^(4*v)*t) :
    2^(a*k) * (2*M.choose k) ≤ (t/2)^k := by
  have kp : 0 < k := lt_of_lt_of_le (by positivity) kl
  have tp : t ≤ 4*(t/2) := by omega
  have base : (2^a*2)*(3*M) ≤ (t/2)*k := by
    calc
      _ ≤ (2^a*2)*(2^(4*v)*(4*(t/2))) :=
        Nat.mul_le_mul_left _ (cap.trans (Nat.mul_le_mul_left _ tp))
      _ = (t/2)*2^(a+1+4*v+2) := by
        rw [pow_add (2:ℕ) (a+1+4*v) 2, pow_add (2:ℕ) (a+1) (4*v), pow_add (2:ℕ) a 1]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
        (by omega : a+1+4*v+2 ≤ 4*a)).trans kl)
  have two : 2 ≤ 2^k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ k from kp)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < k^k by positivity)
  calc
    _ ≤ 2^(a*k)*(2^k*M.choose k)*k^k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ two))
    _ = (2^a*2)^k*(M.choose k*k^k) := by
      rw [mul_pow, ← pow_mul]
      ring
    _ ≤ (2^a*2)^k*(3*M)^k := Nat.mul_le_mul_left _ (UThick.quota_choose M k)
    _ = ((2^a*2)*(3*M))^k := (mul_pow _ _ _).symm
    _ ≤ ((t/2)*k)^k := Nat.pow_le_pow_left base _
    _ = _ := mul_pow _ _ _

lemma midprice {t l a v : ℕ} (vp : 256 ≤ v) (av : 65536*v ≤ a)
    (au : a ≤ 2^v) (high : 2^(6*a) < l) (lt : l ≤ t) :
    let k := l/2^(2*v) + 1
    let j := 16*a*(2^v*l)
    let p := ((2:ℝ)^(a*k))⁻¹
    2^v*l ≤ 2^(3*v)*k ∧ 20*k ≤ t ∧ 20*k+1+20*k*2^v < l ∧ 2^(4*a) ≤ k ∧
      1 ≤ p*k.factorial ∧
      2*(((2*(t+j+1)+k).choose k : ℕ):ℝ) ≤ p*(↑(t/2) : ℝ)^k ∧
      ((j.choose k:ℕ):ℝ)*p ≤ 1 := by
  intro k j p
  obtain ⟨scale,room,kl⟩ : 2^v*l ≤ 2^(3*v)*k ∧ 20*k+1+20*k*2^v < l ∧ 2^(4*a) ≤ k :=
    mid_scale vp av high
  have kp : 0 < k := lt_of_lt_of_le (by positivity) kl
  have kt : 20*k ≤ t := by omega
  have cost : 2^(a*k)*(2*(2*(t+j+1)+k).choose k) ≤ (t/2)^k :=
    mid_choose vp av kl kt (mid_cap vp au lt kp (by omega))
  have wide : a ≤ 2^(3*v) :=
    au.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have cap : 3*j ≤ 2^(5*(3*v))*k := by
    have h := (capacities (v:=3*v) (by omega) kp wide scale).1
    unfold j
    omega
  have tiny : j.choose k ≤ 2^(a*k) := by
    refine (choose_bound kp cap).trans ?_
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right k (by omega : 5*(3*v) ≤ a))
  have pos : 0 < (2:ℝ)^(a*k) := by positivity
  unfold p
  refine ⟨scale,kt,room,kl,?_,?_,?_⟩
  · rw [le_inv_mul_iff₀ pos, mul_one]
    exact_mod_cast factorial_lower (by omega : 64 ≤ a) kl
  · rw [le_inv_mul_iff₀ pos]
    exact_mod_cast cost
  · rw [← div_eq_mul_inv, div_le_iff₀ pos, one_mul]
    exact_mod_cast tiny

end UFinal

set_option maxHeartbeats 1200000

namespace UFinal

private lemma room_bounds {u R a J : ℕ} (rp : 1 ≤ R) (ap : 64 ≤ a)
    (large : 262144*R*a ≤ u) (ju : J ≤ 2^(7*a)) :
    R ≤ u ∧ 9*a ≤ u ∧ J ≤ 2^u ∧ 64*(256*(J+3+1)) ≤ 2^(9*a) := by
  rw [Nat.mul_assoc] at large
  have r : R ≤ R*a := Nat.le_mul_of_pos_right _ (by omega)
  have c : a ≤ R*a := Nat.le_mul_of_pos_left _ rp
  refine ⟨by omega,by omega,ju.trans (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
  have p : 0 < (2:ℕ)^(7*a) := by positivity
  calc
    _ ≤ 2^17 * 2^(7*a) := by
      rw [show (2:ℕ)^17 = 131072 by norm_num]
      omega
    _ = 2^(17+7*a) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

-- The incidence count is at most 2K, and the gain is at least 1/(512R).
private lemma incidence_price {u w a K : ℕ} (wp : 1 ≤ w)
    (room : 262144*w*a ≤ u) (cap : 64*K ≤ 2^(9*a)) :
    let p := ((2:ℝ)^u)⁻¹
    let s := 2 - 1/(256*(w:ℝ))
    16*((2*K:ℕ):ℝ)*p^(2/s-1) ≤ 1 := by
  intro p s
  let H := 512*w
  let E := 9*a
  let R := (2:ℝ)^E
  have count : 16*(2*K) ≤ 2^E := (by omega : 16*(2*K) ≤ 64*K).trans cap
  have billR : 16*((2*K:ℕ):ℝ) ≤ R := by
    unfold R
    exact_mod_cast count
  have hp : 0 < H := by unfold H; positivity
  have rp : 0 < R := by unfold R; positivity
  have pp : 0 < p := by unfold p; positivity
  have pu : p ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have ws : (0:ℝ) < w := by positivity
  have ww : (1:ℝ) ≤ w := by exact_mod_cast wp
  have sp : 0 < s := by
    have h1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (by linarith only [ww] : (1:ℝ) ≤ 256*w)
    unfold s
    linarith only [h1]
  have eta : (H:ℝ)⁻¹ ≤ 2/s-1 := by
    rw [le_sub_iff_add_le,le_div_iff₀ sp]
    unfold H s
    push_cast
    field_simp
    nlinarith
  have exp_le : E*H ≤ u := by
    rw [show E*H = 4608*w*a by unfold E H; ring]
    exact (Nat.mul_le_mul_right a (Nat.mul_le_mul_right w (by decide : 4608 ≤ 262144))).trans room
  have prior : p ≤ (R^H)⁻¹ := by
    unfold p R
    rw [← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) exp_le)
  have cost : p^((H:ℝ)⁻¹) ≤ R⁻¹ := by
    refine (Real.rpow_le_rpow pp.le prior (inv_nonneg.mpr (Nat.cast_nonneg H))).trans_eq ?_
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul (by positivity),
      mul_inv_cancel₀ (by positivity), Real.rpow_one]
  refine (mul_le_mul billR ((Real.rpow_le_rpow_of_exponent_ge pp pu eta).trans cost)
    (by positivity) rp.le).trans ?_
  exact (mul_inv_cancel₀ rp.ne').le

-- Rounding the desired cell width up by one still leaves room for
-- both the thin mask and the lower bound on the covered interval.
private lemma width {t h N J u : ℕ} (tp : 0 < t) (hp : 0 < h) (tn : t ≤ N)
    (jt : J ≤ t) (budget : 30*h*2^u ≤ t) :
    ∃ M : ℕ, 5*M*2^u ≤ N ∧ 0 < M ∧ M*(t+J) ≤ 16*h*N ∧ 5*h*N ≤ t*M := by
  let M := 5*h*N/t+1
  have low : 5*h*N ≤ t*M := by
    unfold M
    rw [mul_add,mul_one]
    have eq := Nat.div_add_mod (5*h*N) t
    have rem := Nat.mod_lt (5*h*N) tp
    omega
  have high : t*M ≤ 6*h*N := by
    unfold M
    rw [mul_add,mul_one]
    calc
      _ ≤ 5*h*N + h*N := Nat.add_le_add (Nat.mul_div_le _ _)
        (tn.trans (Nat.le_mul_of_pos_left _ hp))
      _ = _ := by ring
  refine ⟨M,?_,Nat.succ_pos _,?_,low⟩
  · apply Nat.le_of_mul_le_mul_left _ tp
    calc
      _ = (t*M)*(5*2^u) := by ring
      _ ≤ (6*h*N)*(5*2^u) := Nat.mul_le_mul_right _ high
      _ = (30*h*2^u)*N := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ budget
  calc
    _ ≤ M*(t+t) := Nat.mul_le_mul_left _ (Nat.add_le_add_left jt _)
    _ = t*M + t*M := by ring
    _ ≤ 6*h*N + 6*h*N := Nat.add_le_add high high
    _ = 12*h*N := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 12 ≤ 16))

private lemma endroom {J K D h e : ℕ} (j : J ≤ e) (kp : 64*K ≤ e) (ud : e ≤ D)
    (dh : 8*D ≤ h) : 3*J+2*D+2*K ≤ h := by omega

lemma finalprice {t n u R a J : ℕ} (hp : 64 ≤ u) (rp : 1 ≤ R) (ap : 64 ≤ a)
    (large : 262144*R*a ≤ u) (tl : 2^(7*u) ≤ t) (tu : t ≤ 2^(8*u)) (tn : t ≤ n)
    (nn : n+2 ≤ 2^(8*u*R)) (ju : J ≤ 2^(7*a)) :
    let K := 256*(J+3+1)
    let N : ℕ := (n+2)^6
    let D := 2^(4*u)
    let b := ((2:ℝ)^u)⁻¹
    let s := 2-1/(256*(R:ℝ))
    let p := b
    let h : ℕ := 2^(5*u)
    let g : ℕ := 16*h
    ∃ M : ℕ, 16*((2*K:ℕ):ℝ)*p^(2/s-1) ≤ 1 ∧ 40*K*b ≤ 1 ∧ 5*(M:ℝ) ≤ N*b ∧
      16*J*h ≤ t/2 ∧ 3*J+2*D+2*K ≤ h ∧ h ≤ t ∧ h ≤ g ∧ 0 < M ∧
      M*(t+J) ≤ g*N ∧ 5*h*N ≤ t*M ∧ 64*(g:ℝ) ≤ p*(↑(t/2):ℝ) := by
  intro K N D b s p h g
  obtain ⟨_,au,j,cap⟩ := room_bounds rp ap large ju
  have kp : 64*K ≤ 2^u := cap.trans (Nat.pow_le_pow_right (by decide) au)
  have tp : 0 < t := lt_of_lt_of_le (by positivity) tl
  have hn : 0 < h := by unfold h; positivity
  have nt : t ≤ N :=
    (tn.trans (by omega : n ≤ n+2)).trans (Nat.le_self_pow (by decide : 6 ≠ 0) (n+2))
  have ht : h ≤ t := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (by omega : 5*u ≤ 7*u)).trans tl
  have jt : J ≤ t := j.trans ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (by omega : u ≤ 7*u)).trans tl)
  have reserve : 2^u*(64*(16*h)) ≤ t/2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    calc
      _ = 2^(u+(10+5*u)+1) := by
        unfold h
        rw [pow_succ (2:ℕ) (u+(10+5*u)),pow_add (2:ℕ) u (10+5*u),
          pow_add (2:ℕ) 10 (5*u),show (2:ℕ)^10 = 1024 by norm_num]
        ring
      _ ≤ _ := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
        (by omega : u+(10+5*u)+1 ≤ 7*u)).trans tl
  have budget : 30*h*2^u ≤ t := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (by omega : 30*h ≤ 64*(16*h))).trans
      (reserve.trans (Nat.div_le_self _ _))
  obtain ⟨M,fit,mp,span,cover⟩ := width tp hn nt jt budget
  refine ⟨M,incidence_price rp large cap,?_,?_,?_,?_,ht,
    Nat.le_mul_of_pos_left _ (by decide : 0 < 16),mp,span,cover,?_⟩
  · unfold b
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (show 40*K ≤ 2^u by omega)
  · unfold b
    rw [le_mul_inv_iff₀ (by positivity)]
    exact_mod_cast fit
  · rw [show 16*J*h = J*(16*h) by ring]
    exact (Nat.mul_le_mul j (Nat.le_mul_of_pos_left _ (by decide : 0 < 64))).trans reserve
  · have ud : 2^u ≤ D := Nat.pow_le_pow_right (by decide) (by omega)
    have dh : 8*D ≤ h := by
      unfold D h
      rw [show (8:ℕ)=2^3 by norm_num,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact endroom j kp ud dh
  · unfold p b g
    rw [le_inv_mul_iff₀ (by positivity)]
    exact_mod_cast reserve

lemma dkwprice {t n u R a J l : ℕ} (hp : 64 ≤ u) (rp : 1 ≤ R) (ap : 64 ≤ a)
    (large : 262144*R*a ≤ u) (tl : 2^(7*u) ≤ t) (tu : t ≤ 2^(8*u)) (tn : t ≤ n)
    (nn : n+2 ≤ 2^(8*u*R)) (ju : J ≤ 2^(7*a)) (lt : t ≤ l) (lu : l ≤ t+J) :
    let N : ℕ := (n+2)^6
    let h : ℕ := 2^(5*u)
    4*(N:ℝ)*2^(J+2) ≤ Real.exp ((l:ℝ)*((h:ℝ)/l)^2/1024) := by
  intro N h
  obtain ⟨ru,_,j,_⟩ := room_bounds rp ap large ju
  let E := 48*u*R+J+4
  have size : N ≤ 2^(48*u*R) := by
    refine (Nat.pow_le_pow_left nn 6).trans_eq ?_
    rw [← pow_mul]
    congr 1
    ring
  have left : 4*N*2^(J+2) ≤ 2^E := by
    calc
      _ ≤ 4*2^(48*u*R)*2^(J+2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ size)
      _ = 2^E := by
        rw [show (4:ℕ)=2^2 by norm_num,← pow_add,← pow_add]
        congr 1
        unfold E
        omega
  have el : E ≤ 2^(u+2) := by
    have log : 48*u*R ≤ 2^u := by
      refine le_trans ?_ (UFrequent.power hp)
      rw [Nat.mul_assoc,sq]
      exact Nat.mul_le_mul (by decide) (Nat.mul_le_mul_left _ ru)
    have two : 2 ≤ 2^u := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ u by omega)
    unfold E
    rw [pow_add,show (2:ℕ)^2 = 4 by norm_num]
    omega
  have len : l ≤ 2^(8*u+1) := by
    have jt : J ≤ 2^(8*u) := j.trans (Nat.pow_le_pow_right (by decide) (by omega))
    rw [pow_succ]
    omega
  have bill : E*l*1024 ≤ h^2 := by
    calc
      _ ≤ 2^(u+2)*2^(8*u+1)*1024 := Nat.mul_le_mul_right _ (Nat.mul_le_mul el len)
      _ ≤ _ := by
        unfold h
        rw [show (1024:ℕ)=2^10 by norm_num,← pow_add,← pow_add,← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  have lp : (0:ℝ) < l := by
    have pos : 0 < l := lt_of_lt_of_le (by positivity) (tl.trans lt)
    exact_mod_cast pos
  have upper : (E:ℝ) ≤ (l:ℝ)*((h:ℝ)/l)^2/1024 := by
    rw [div_pow,← mul_div_assoc,sq (l:ℝ),mul_div_mul_left _ _ lp.ne',
      le_div_iff₀ (by norm_num : (0:ℝ) < 1024),le_div_iff₀ lp,mul_right_comm]
    exact_mod_cast bill
  calc
    _ ≤ (2:ℝ)^E := by exact_mod_cast left
    _ ≤ Real.exp (E:ℝ) := by
      rw [← Real.exp_one_pow E]
      exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _
    _ ≤ _ := Real.exp_le_exp.mpr upper

end UFinal

namespace UFinal
open Finset UBound USlice
lemma bsmall {u : ℕ} (hu : 64 ≤ u) : ((2:ℝ)^u)⁻¹ ≤ 1/20000 := by
  rw [← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  exact le_trans (by norm_num : (20000:ℝ) ≤ 2^64) (pow_le_pow_right₀ (by norm_num) hu)

lemma middle {n t d a v W : ℕ}
    (dn : n=d+t) (ht : 4 ≤ t) (vp : 256 ≤ v) (wp : 1 ≤ W)
    (cap : 65536*W*v ≤ a) (au : a ≤ 2^v)
    (nn : n+2 ≤ 2^(8*a*W)) (th : t+1 ≤ 2^(2^v))
    (l : ℕ) (high : 2^(6*a) < l) (lt : l ≤ t) :
    ∃ j k : ℕ,
      (t+1)*2^(2^300*(2^v)^4)*(2*t*(t+1))^l ≤ 2^j ∧ 0 < k ∧ 20*k+1+20*k*2^v < l ∧
      2592*(j+20*k) ≤ (10*k)*(10*k) ∧ n+1 ≤ 2^(10*k) ∧ Meet n t j (t/2) d (10*k) := by
  have av : 65536*v ≤ a := by nlinarith
  have wa : W ≤ a := by nlinarith
  have ap : 64 ≤ a := by omega
  have room : 16384*W*(3*v) ≤ a := by nlinarith
  have pv : 8 ≤ 3*v := by omega
  have va := au.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : v ≤ 3*v))
  obtain ⟨tk,width,drop,kl,price,rate,bill⟩ := midprice vp av au high lt
  let k := l/2^(2*v)+1
  have kp : 0 < k := Nat.succ_pos _
  obtain ⟨pay,cost,cn⟩ := ULoad.coreprice ap pv wp va room tk kl nn
  refine ⟨_,k, score vp av th high.le,kp,drop,cost,cn,?_⟩
  intro F anti A B H I a₀ c ha hc hf ig ac bc meet fa gb sf sg mf mg
  have bp : 0 < ((2:ℝ)^a)⁻¹ := by positivity
  have pp : 0 < ((2:ℝ)^(a*k))⁻¹ := by positivity
  have pu : ((2:ℝ)^(a*k))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  obtain ⟨lo,hi,gain⟩ := UFrequent.gain ap wp nn
  have small := ULoad.bill ap pv wp va room tk kl
  refine ulam_conditioned_orders_loss (by omega) rfl kp (by omega) pay bp (bsmall ap)
    (UFrequent.cost ap kl wa nn) lo hi gain pp pu small price rate bill A B H I a₀ c ha hc
    ac bc meet fa gb sf sg mf mg ?_
  intro x hx y hy
  have := anti x (hf hx) y (ig hy)
  omega
end UFinal
namespace UFinal
open Finset UBound USlice
lemma last {n t d J u R a : ℕ}
    (dn : n=d+t) (ht : 4 ≤ t) (hu : 64 ≤ u) (rp : 1 ≤ R) (ap : 64 ≤ a)
    (large : 262144*R*a ≤ u) (tl : 2^(7*u) ≤ t) (tu : t ≤ 2^(8*u))
    (nn : n+2 ≤ 2^(8*u*R)) (ju : J ≤ 2^(7*a)) :
    Meet n t J (t/2) d 0 := by
  have tn : t ≤ n := by omega
  have ru : R ≤ u := by nlinarith
  let N := (n+2)^6
  haveI : NeZero N := ⟨by unfold N; positivity⟩
  have le : n ≤ N := by
    have h := Nat.pow_le_pow_right (show 0 < n+2 by omega) (show 1 ≤ 6 by decide)
    rw [pow_one] at h
    omega
  have small : 4*n^2 ≤ N := by
    calc
      _ ≤ 4*(n+2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ (n+2)^4*(n+2)^2 := Nat.mul_le_mul_right _
        ((show 4 ≤ (2 : ℕ)^4 by decide).trans (Nat.pow_le_pow_left (by omega) _))
      _ = N := by rw [← pow_add]
  obtain ⟨M,inc,cheap,thin,ex,large',ht',hg,mp,room,pay,pp⟩ :=
    finalprice hu rp ap large tl tu tn nn ju
  have bp : 0 < ((2:ℝ)^u)⁻¹ := by positivity
  obtain ⟨lo,hi,gain⟩ := UFrequent.gain hu rp nn
  intro F anti A B H I a c ha hc hf ig ac bc meet fa gb sf sg mf mg
  have ea := dkwprice hu rp ap large tl tu tn nn ju (meet.trans (card_le_card inter_subset_left)) ac
  have eb := dkwprice hu rp ap large tl tu tn nn ju (meet.trans (card_le_card inter_subset_right)) bc
  refine ulam_masked_orders_meet le small (by positivity) bp (bsmall hu)
    (UFrequent.cost hu (le_refl (2^(4*u))) ru nn) lo hi gain rfl inc cheap thin
    (show 0 < (2:ℕ)^(5*u) by positivity) (by omega) ex large' ht' hg mp room pay pp A B H I a c ha hc ac bc meet
    fa gb sf sg mf mg ea eb ?_
  intro x hx y hy
  have := anti x (hf hx) y (ig hy)
  omega
end UFinal
open UBound Finset

theorem ulam_power_parameters {n t d u v a R W : ℕ} (dn : n=d+t)
    (hu : 64 ≤ u) (vp : 256 ≤ v) (ap : 64 ≤ a) (rp : 1 ≤ R) (wp : 1 ≤ W)
    (large : 262144*R*a ≤ u) (cap : 65536*W*v ≤ a) (tl : 2^(7*u) ≤ t)
    (tu : t ≤ 2^(8*u)) (nn : n+2 ≤ 2^(8*u*R)) (shift : 8*u*R ≤ 8*a*W)
    (logn : 8*a*W ≤ 2^v) (F : Fam n) (anti : Anti F d) (big : n.descFactorial d ≤ F.card) :
    ∃ (Q : Pool n) (z : Word n), Q.card=d ∧ F=cylinder z Q := by
  classical
  by_cases dp : 0 < d
  · have av : 65536*v ≤ a := by nlinarith
    have us : 262144*a ≤ u := by nlinarith
    have au : a ≤ 2^v := le_trans (by nlinarith : a ≤ 8*a*W) logn
    have bound := nn.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) shift)
    have final := bound.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) logn)
    have th : t+1 ≤ 2^(2^v) := by omega
    have ht : 4 ≤ t :=
      (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 2 ≤ 7*u by omega)).trans tl
    have wide : 2^100*(2^v)^2 ≤ t := by
      rw [← pow_mul, ← pow_add]
      exact (Nat.pow_le_pow_right (by decide) (by omega)).trans tl
    obtain ⟨ju,stab⟩ := UFinal.finalSize vp av au us tl
    refine UFinal.iteration (U := 2^(6*a)) dn dp ht (show 0 < (2:ℕ)^v by positivity) (by omega) wide
      (le_refl _) (UFinal.tiny vp th) (by omega) (by omega)
      (UFinal.score vp av th le_rfl) stab (UFinal.last dn ht hu rp ap large tl tu nn ju)
      (UFinal.middle dn ht vp wp cap au bound th) F anti big
  have zero : d = 0 := by omega
  subst d
  obtain ⟨z,hz⟩ := card_pos.mp ((show 0 < n.descFactorial 0 by simp).trans_le big)
  refine ⟨∅,z,card_empty, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨D,_,dc,agree⟩ := deletion x z univ
    have eq : D = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero
      (dc.le.trans (dist_of_lcs (anti x hx z hz))))
    exact mem_cylinder.mpr (eq ▸ agree)
  · simpa only [card_cylinder,card_empty] using big
