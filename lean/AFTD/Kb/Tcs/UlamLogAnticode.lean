import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFixedRatioAnticode
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLogConcentration
import AFTD.Kb.Tcs.UlamIntervalExclusion
import AFTD.Kb.Tcs.UlamBlockOrdersMeet
import AFTD.Kb.Tcs.UlamLinearAnticode
import AFTD.Kb.Tcs.UlamLocalLinear
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamSpreadOrdersLoss
import AFTD.Kb.Tcs.UlamRankTail

/-!
# ulam_log_anticode

Topic: combinatorics   Node: 4cf4aa9e6131

Provenance: original. Related work: IN-3823, OP-4544. arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. See state/campaigns/ulam_anticode_conjecture/powers.md. Unrestricted logarithmic-range size and equality. Extends the asymptotic range in ulam_fixed_ratio_anticode and ulam_power_anticode.

Let n=d+t with 2^48≤H and 2^H≤t≤2^l and 2^150 d l²≤t². Let F be a finite family of permutations mapping positions to labels such that any two agree on the relative order of at least t labels, equivalently the Ulam diameter is at most d. If F has at least n falling d members, then F is precisely a full cylinder, the set of all permutations extending one prescribed order on t labels. In particular the sharp maximum is n!/t! and every maximizer is such a cylinder.
-/

set_option maxHeartbeats 1200000
section
namespace UWide
open UBound Finset USlice UThick
open scoped Classical

lemma approach {n t d q : ℕ} (dn : n=d+t) (V : Pool n) (v z : Word n)
    (vt : V.card = t) (qp : 0 < q) (pay : 2^13*d ≤ t*q)
    (C : Fam n) (pure : ∀ c ∈ C, Same c v V) (half : n.descFactorial d ≤ 2*C.card)
    (cross : ∀ c ∈ C, t ≤ ulam_lcs n c z) : UBound.dist v z V ≤ q := by
  let G := cylinder v (univ \ V)
  have fixed (a) (ha : a ∈ G) : Same a v V := by simpa using mem_cylinder.mp ha
  have same : Uniform G V := fun a ha b hb => (fixed a ha).trans (fixed b hb).symm
  have sp : Spread G V t := by rw [← vt]; exact cylinder_spread v V
  have size : G.card = n.descFactorial d := by
    unfold G
    rw [card_cylinder,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      show n-V.card = d by omega]
  let B := G.filter fun a => Regular V V ∅ q a z
  have bc : 8*B.card ≤ G.card := regular_bound G V V ∅ z (Subset.refl V)
    (show n ≤ V.card + d by omega) qp pay same sp (by simp)
  have ns : ¬ C ⊆ B := by
    intro h
    have := card_le_card h
    have pos : 0 < n.descFactorial d := Nat.descFactorial_pos.mpr (by omega)
    omega
  obtain ⟨a,ha,avoid⟩ := not_subset.mp ns
  have av := pure a ha
  have ag : a ∈ G := mem_cylinder.mpr (by simpa using av)
  obtain ⟨J,sub,dc,agree⟩ := deletion a z univ
  let M := univ \ J
  have mc : t ≤ M.card := by
    have lim := dist_of_lcs (d := d) (a := a) (b := z) (by have := cross a ha; omega)
    unfold M
    rw [card_sdiff_of_subset sub,card_univ,Fintype.card_fin]
    omega
  let Y := M \ V
  have lose : (V \ M).card ≤ Y.card := by
    have a1 := card_sdiff_add_card_inter M V
    have a2 := card_sdiff_add_card_inter V M
    rw [inter_comm V M] at a2
    unfold Y
    omega
  have keep : V \ (V \ M) ⊆ M := by
    intro x hx
    by_contra h
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
  have few : Y.card < q := by
    by_contra! le
    apply avoid
    exact mem_filter.mpr ⟨ag, Y, disjoint_left.mpr (fun _ h hx => (mem_sdiff.mp hx).2 h),
      le, by simp, V \ M, sdiff_subset, by omega, agree.mono (union_subset keep sdiff_subset)⟩
  exact (dist_le ((av.symm.mono sdiff_subset).trans (agree.mono keep))).trans
    (lose.trans few.le)

lemma spread_part {n w : ℕ} (V : Pool n) (v : Word n) (C : Fam n)
    (wc : 2*w ≤ V.card) (pure : ∀ c ∈ C, Same c v V)
    (half : (cylinder v (univ \ V)).card ≤ 2*C.card) : Spread C V w := by
  intro H hc T dis same
  have cy : C ⊆ cylinder v (univ \ V) := fun c he => mem_cylinder.mpr (by simpa using pure c he)
  by_cases pos : 0 < T.card
  · have b := (cylinder_spread v V H (hc.trans cy) T dis same).trans half
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [← mul_assoc]
    refine le_trans (Nat.mul_le_mul_right _ ?_) b
    calc
      _ ≤ 2^T.card * w^T.card := Nat.mul_le_mul_right _
        (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) pos)
      _ = (2*w)^T.card := (mul_pow _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_left wc _
  rw [show T.card = 0 by omega, pow_zero, one_mul]
  exact card_le_card hc

lemma rigid {n t d q s u w P L m r k : ℕ} (dn : n=d+t)
    (ht : 4 ≤ t) (qp : 0 < q) (pay : 2^13*d ≤ t*q) (up : 0 < u)
    (bill : 3*d ≤ u*q) (fit : 2520*u ≤ t)
    (few : 4*q ≤ t) (cost : 168*d ≤ t*s)
    (room : 4*s+q < t)
    (excl : 2^(s+2*q+2)*(n+1)^(2*(s+2*q))*(2*t*(t+1))^q < 2^P)
    (wp : 0 < w) (wc : 2*w ≤ t) (space : P+q+2 ≤ L) (side : 2^14*P*3 ≤ w)
    (ml : 2*L ≤ m) (mroom : 12*d*L ≤ m*w) (log : 8*(t+1) ≤ 2^L)
    (sm : 6*L*(512*r) ≤ w) (lg : 12*m*(512*r)+2*P ≤ d)
    (width : n < 2^r) (kl : 6*k ≤ L) (price : 8*(t+1)*m.choose k*2^L ≤ k.factorial)
    (F : Fam n) (anti : Anti F d) (big : n.descFactorial d ≤ F.card)
    (V : Pool n) (v : Word n) (vt : V.card = t)
    (C : Fam n) (cf : C ⊆ F) (pure : ∀ c ∈ C, Same c v V)
    (half : n.descFactorial d ≤ 2*C.card) :
    ∃ (Q : Pool n) (b : Word n), Q.card = d ∧ F = cylinder b Q := by
  let Y := cylinder v (univ \ V)
  have dc : (univ \ V).card = d := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have yc : Y.card = n.descFactorial d := by unfold Y; rw [card_cylinder,dc]
  have cy : C ⊆ Y := fun a ha => mem_cylinder.mpr (by simpa using pure a ha)
  let D := F \ Y
  have near (a) (ha : a ∈ D) : UBound.dist v a V ≤ q :=
    approach dn V v a vt qp pay C pure half (fun c hc => by
      have := anti c (cf hc) a (mem_sdiff.mp ha).1
      omega)
  refine ⟨_,v,dc,eq_of_subset_of_card_le ?_ (yc.le.trans big)⟩
  by_contra ns
  obtain ⟨z,zf,zy⟩ := not_subset.mp ns
  have zd : z ∈ D := mem_sdiff.mpr ⟨zf,zy⟩
  have outside : ¬Same z v V := fun h => zy (mem_cylinder.mpr (by simpa using h))
  obtain ⟨J,jv,jc,co⟩ := deletion v z V
  have tc : t ≤ (V \ J).card + q := by
    have := near z zd
    rw [card_sdiff_of_subset jv]
    omega
  have loss := ulam_interval_exclusion dn V (V \ J) v z vt outside sdiff_subset tc co
    up bill fit few cost room
  have sub : (Y.filter fun c => ulam_lcs n c z < t) ⊆ Y \ F := by
    intro c hc
    obtain ⟨hy,miss⟩ := mem_filter.mp hc
    refine mem_sdiff.mpr ⟨hy,fun h => ?_⟩
    have := anti c h z zf
    omega
  have charge : (Y \ F).card ≤ D.card := by
    have a := card_sdiff_add_card_inter Y F
    have b := card_sdiff_add_card_inter F Y
    rw [inter_comm F Y] at b
    unfold D
    omega
  obtain ⟨U,ud,bound,uni⟩ := local_split D V v vt ht near D (Subset.refl D) ⟨z,zd⟩
  have good := loss.trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans (charge.trans bound)))
  rw [← mul_assoc] at good
  have mp : 0 < n.descFactorial d := Nat.descFactorial_pos.mpr (by omega)
  have pos := Nat.pos_of_mul_pos_left (mp.trans_le good)
  have score := good.trans_lt (Nat.mul_lt_mul_of_pos_right excl pos)
  obtain ⟨G,gu,⟨a,ha⟩,A,va,ac,fix,sp,dense⟩ := UFixed.strongMax dn U V vt wp wc uni score
  have ad := ud (gu ha)
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < C.card by omega)
  obtain ⟨E,ev,ec,ae⟩ := deletion v a V
  let Q := V \ E
  have qc : Q.card = t - E.card := by unfold Q; rw [card_sdiff_of_subset ev,vt]
  have eq : A ∩ V = V := inter_eq_right.mpr va
  have meet : (A ∩ V).card = t := by rw [eq,vt]
  have qi : Q ⊆ A ∩ V := by rw [eq]; exact sdiff_subset
  have agree : Same a c Q := ae.symm.trans ((pure c hc).symm.mono sdiff_subset)
  have en := near a ad
  have left : (A \ V).card ≤ P := by rw [card_sdiff_of_subset va]; omega
  have right : (V \ A).card = 0 := by rw [sdiff_eq_empty_iff_subset.mpr va,card_empty]
  let X := (univ : Pool n) \ (A ∪ V)
  have xc : X.card = n-A.card := by
    unfold X
    rw [union_eq_left.mpr va,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  have va' := card_le_card va
  have room' : 12*X.card*L ≤ m*w :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (show X.card ≤ d by omega))).trans mroom
  have price' : 8*(Q.card+1)*m.choose k*2^L ≤ k.factorial :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (show 8*(Q.card+1) ≤ 8*(t+1) by omega))).trans price
  have ce : Uniform C V := fun i hi j hj => (pure i hi).trans (pure j hj).symm
  have cs := spread_part V v C (show 2*w ≤ V.card by omega) pure (yc.le.trans half)
  have cd : n.descFactorial (n-V.card) ≤ 2^L * C.card := by
    rw [show n-V.card = d by omega]
    exact half.trans (Nat.mul_le_mul_right _ (by omega))
  have gd := dense.trans (Nat.mul_le_mul_right G.card (show 2^P ≤ 2^L from
    Nat.pow_le_pow_right (by decide) (by omega)))
  have cross (i) (hi : i ∈ G) (j) (hj : j ∈ C) : t ≤ ulam_lcs n i j := by
    have := anti i (mem_sdiff.mp (ud (gu hi))).1 j (cf hj)
    omega
  obtain ⟨M,ms,sz,ok⟩ := ulam_block_orders_meet (g := 0) (h := 2)
    (L := L) (w := w) (m := m) (r := r) (k := k) dn A V Q X G C a c ha hc
    meet.ge (by omega) rfl qi agree (by omega) (by omega)
    (by rw [right]; simp) (by rw [right]; norm_num; omega)
    (by omega) wp ml room' (by omega) sm (by omega) (by omega) kl price'
    fix sp gd ce cs cd cross
  rw [eq] at ms
  have mv : M = V := eq_of_subset_of_card_le ms (by omega)
  rw [mv] at ok
  exact (mem_sdiff.mp ad).2 (mem_cylinder.mpr (by simpa using ok.trans (pure c hc)))

end UWide

end

namespace UWide
open UBound Finset USlice

lemma fee {n t r b R P s q : ℕ} (br : b = r+1) (bl : 2^48 ≤ b)
    (rp : 1 ≤ R) (logn : n+1 ≤ 2^r) (tn : t ≤ n) (cap : 2^52*(R*b) ≤ P)
    (se : s = 512*R) (qe : q = 2^15*R) :
    2^(s+2*q+2)*(n+1)^(2*(s+2*q))*(2*t*(t+1))^q < 2^P := by
  have rb : R ≤ R*b := Nat.le_mul_of_pos_right _ (by omega)
  have twice : 2*(t+1) ≤ 2^b := by rw [br,pow_succ]; omega
  have pair : 2*t*(t+1) ≤ 2^(2*b) := by
    calc
      _ ≤ 2^b * 2^b := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by rw [← pow_add,two_mul]
  have step : r*(2*(s+2*q)) ≤ 132096*(R*b) := by
    calc
      _ ≤ b*(2*(s+2*q)) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [se,qe]; ring
  have bill : 2*b*q = 65536*(R*b) := by rw [qe]; ring
  calc
    _ ≤ 2^(s+2*q+2)*(2^r)^(2*(s+2*q))*(2^(2*b))^q :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left logn _))
        (Nat.pow_le_pow_left pair _)
    _ = 2^(s+2*q+2+r*(2*(s+2*q))+2*b*q) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

lemma pay_repair {n t r b R P d w : ℕ} (br : b = r+1) (bl : 2^48 ≤ b)
    (rp : 1 ≤ R) (logn : n+1 ≤ 2^r) (tn : t ≤ n) (dp : d ≤ R*t)
    (pe : 2^52*(R*b) ≤ P) (pb : 2^36*(P*b) ≤ t) (wl : t ≤ 3*w)
    (tp : 8192 ≤ t) :
    ∃ q s u : ℕ, 0 < q ∧ 2^13*d ≤ t*q ∧ 0 < u ∧
      3*d ≤ u*q ∧ 2520*u ≤ t ∧ 4*q ≤ t ∧ 168*d ≤ t*s ∧
      4*s+q < t ∧ 2^(s+2*q+2)*(n+1)^(2*(s+2*q))*(2*t*(t+1))^q < 2^P ∧
      P+q+2 ≤ 6*P ∧ 2^14*P*3 ≤ w := by
  have bp : 0 < b := by omega
  obtain ⟨q,qe⟩ : ∃ q : ℕ, q = 2^15*R := ⟨_,rfl⟩
  obtain ⟨s,se⟩ : ∃ s : ℕ, s = 512*R := ⟨_,rfl⟩
  have excl := fee br bl rp logn tn pe se qe
  have pay : 2^13*d ≤ t*q := by
    calc
      _ ≤ 2^15*(R*t) := Nat.mul_le_mul (by decide) dp
      _ = t*q := by rw [qe]; ring
  have cost : 168*d ≤ t*s := by
    calc
      _ ≤ 512*(R*t) := Nat.mul_le_mul (by decide) dp
      _ = t*s := by rw [se]; ring
  have bill : 3*d ≤ t/4096*q := by
    calc
      _ ≤ 3*(R*t) := Nat.mul_le_mul_left _ dp
      _ ≤ 3*(R*(8192*(t/4096))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = 24576*R*(t/4096) := by ring
      _ ≤ q*(t/4096) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := mul_comm _ _
  have rb := Nat.le_mul_of_pos_right R bp
  have psmall := Nat.le_mul_of_pos_right P bp
  exact ⟨q,s,t/4096,by omega,pay,by omega,bill,by omega,by omega,cost,by omega,excl,
    by omega,by omega⟩

lemma close {n t d r b R D : ℕ} (dn : n=d+t) (br : b = r+1) (bl : 2^48 ≤ b)
    (dp : d ≤ R*t) (rp : 1 ≤ R) (rl : 2^128*R*b^2 ≤ t) (dl : R*t ≤ 4097*d)
    (ht : b^100 ≤ t) (logn : n+1 ≤ 2^r) (ds : 2 ≤ D) (dh : D^2 ≤ 8*t)
    (F : Fam n) (anti : Anti F d) (size : n.descFactorial d ≤ F.card)
    (C : Fam n) (cf : C ⊆ F) (large : (2*t)*n.descFactorial d ≤ (2*t+1)*C.card)
    (V : Pool n) (v : Word n) (vt : V.card = t) (pure : ∀ c ∈ C, Same c v V) :
    ∃ (Q : Pool n) (a : Word n), Q.card = d ∧ F = cylinder a Q := by
  obtain ⟨P,pe⟩ : ∃ P : ℕ, P = b^8 + 2^52*(R*b+D*b^2) := ⟨_,rfl⟩
  obtain ⟨m,me⟩ : ∃ m : ℕ, m = 2^10*R*P := ⟨_,rfl⟩
  let w := t/2
  have bp : 0 < b := by omega
  have bt : b ≤ t := (Nat.le_self_pow (by decide : 100 ≠ 0) b).trans ht
  have tp : 8192 ≤ t := by omega
  have tn : t ≤ n := by omega
  have wl : t ≤ 3*w := by unfold w; omega
  have wc : 2*w ≤ t := by unfold w; omega
  have wp : 0 < w := by omega
  obtain ⟨stab,space,side,ml,mroom,logs,sm,lg,price,pb⟩ :=
    baseprice br bl dp rp rl dl ht wl logn tn pe me ds dh
  have half : n.descFactorial d ≤ 2*C.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*t by omega)
    rw [← mul_assoc]
    exact large.trans (Nat.mul_le_mul_right _ (by omega))
  have cap : 2^52*(R*b) ≤ P := by rw [pe,mul_add]; omega
  obtain ⟨q,s,u,qp,pay,up,bill,fit,few,cost,room,excl,spc,sid⟩ :=
    pay_repair br bl rp logn tn dp cap pb wl tp
  exact rigid dn (by omega) qp pay up bill fit few cost room excl wp wc spc sid ml mroom
    logs sm lg (show n < 2^r from logn) (le_refl _) price F anti size V v vt C cf pure half

end UWide

open UWide UBound Finset USlice

theorem ulam_log_anticode {n t d l H : ℕ} (dn : n=d+t) (hl : 2^48 ≤ H) (high : 2^H ≤ t)
    (tl : t ≤ 2^l) (wide : 2^150*d*l^2 ≤ t^2)
    (F : Fam n) (anti : Anti F d) (size : n.descFactorial d ≤ F.card) :
    ∃ (Q : Pool n) (a : Word n), Q.card = d ∧ F = cylinder a Q := by
  by_cases dt : 4096*d ≤ t
  · exact ulam_linear_anticode dn ((Nat.pow_le_pow_right (by decide)
      ((by decide : 2048 ≤ (2:ℕ)^48).trans hl)).trans high) dt F anti size
  obtain ⟨R,D,r,re,bl,dp,rp,rl,dl,ht,logn,ds,td,dh⟩ :=
    UWide.params dn hl high tl wide (by omega)
  have sufficient : (4*t+1)*n.descFactorial d ≤ (4*t+2)*F.card :=
    Nat.mul_le_mul (by omega) size
  obtain ⟨C,cf,_,large,V,v,vt,pure⟩ := ulam_log_concentration dn hl high tl wide
    (by omega) F anti sufficient
  exact UWide.close dn rfl bl dp rp rl dl ht logn ds dh F anti size C cf large V v vt pure
