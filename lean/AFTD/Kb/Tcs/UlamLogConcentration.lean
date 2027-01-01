import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFixedRatioAnticode
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamBoostedContraction
import AFTD.Kb.Tcs.UlamSliceContraction
import AFTD.Kb.Tcs.UlamBlockOrdersMeet
import AFTD.Kb.Tcs.UlamSupportStability
import AFTD.Kb.Tcs.UlamLocalLinear
import AFTD.Kb.Tcs.UlamSqrtConcentration
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamCommonOrderCore
import AFTD.Kb.Tcs.UlamTransitiveSqrt

/-!
# ulam_log_concentration

Topic: combinatorics   Node: a089f02047a3

Provenance: original. Related work: IN-3823, OP-4544. arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. See state/campaigns/ulam_anticode_conjecture/powers.md. Quantitative stability in the range of growing d/t. Compare arXiv:2612.40620, Theorems 1.2–1.4, where the exact nontrivial bound is subject to a larger threshold on n.

Let n=d+t, 2^48≤H and 2^H≤t≤2^l, 2^150 d l²≤t² and t≤4096d. Put M=n!/t! and b=1+ceil(log₂(n+1)). For a family F of permutations of Ulam diameter at most d with size at least (4t+1)M/(4t+2), there is a subfamily C agreeing on the relative order of one set of t labels, with size at least 2tM/(2t+1) and at most M/2^(b^3) rows of F outside C.
-/

set_option maxHeartbeats 1200000
section

namespace UWide
open Finset UBound USlice UFixed

lemma loss_pair {n t d u w J L m r k g : ℕ} (dn : n=d+t)
    (A B W : Pool n) (F G : Fam n) (a b z : Word n) (ha : a ∈ F) (hb : b ∈ G)
    (wa : W ⊆ A) (wb : W ⊆ B) (wt : W.card = t)
    (ac : A.card ≤ t+J) (bc : B.card ≤ t+J)
    (na : UBound.dist z a W ≤ u) (nb : UBound.dist z b W ≤ u)
    (space : 2*u+3*J+9*g+3 ≤ L) (side : 2^14*J*(3*J+9*g+3) ≤ w*(g+1)^2) (wp : 0<w)
    (ml : 2*L ≤ m) (room : 12*d*L ≤ m*w) (log : 8*(t+1) ≤ 2^L)
    (sm : 6*L*(512*r) ≤ w) (lg : 12*m*(512*r)+2*J ≤ d)
    (width : n < 2^r) (kl : 6*k ≤ L)
    (price : 8*(t+1)*m.choose k*2^L ≤ k.factorial)
    (fa : Uniform F A) (sf : Spread F A w) (fd : n.descFactorial (n-A.card) ≤ 2^J*F.card)
    (gb : Uniform G B) (sg : Spread G B w) (gd : n.descFactorial (n-B.card) ≤ 2^J*G.card)
    (cross : ∀ c ∈ F, ∀ e ∈ G, t ≤ ulam_lcs n c e) :
    ∃ M ⊆ A ∩ B, t ≤ M.card+4*g ∧ Same a b M := by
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
      2^14*p*(q+2*(J+4*g+1)+(g+1)) ≤ w*(g+1)^2 := by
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
  obtain ⟨M,ms,sz,ok⟩ := ulam_block_orders_meet (g := g) (h := 2*(J+4*g+1))
    (L := L) (w := w) (m := m) (r := r) (k := k) dn A B Q X F G a b ha hb
    meet (by omega) rfl qi co (by omega) (by omega)
    (charge _ _ right left) (charge _ _ left right)
    (by omega) wp ml room' (by omega) sm (by omega) (by omega) kl price'
    fa sf (fd.trans (Nat.mul_le_mul_right _ pw))
    gb sg (gd.trans (Nat.mul_le_mul_right _ pw)) cross
  exact ⟨M,ms,by omega,ok⟩

lemma midblock {n t d r q J w L m k u : ℕ} (dn : n = d+t) (log : n < 2^r)
    (width : 8*q ≤ t) (qp : 0 < q) (cost : 2592*(J+8*q) ≤ (4*q)*(4*q))
    (cheapn : n+1 ≤ 2^(4*q)) (wp : 0 < w)
    (space : 2*u+3*J+9*q+3 ≤ L) (side : 2^14*J*(3*J+9*q+3) ≤ w*(q+1)^2)
    (ml : 2*L ≤ m) (room : 12*d*L ≤ m*w) (logt : 8*(t+1) ≤ 2^L)
    (sm : 6*L*(512*r) ≤ w) (lg : 12*m*(512*r)+2*J ≤ d)
    (kl : 6*k ≤ L) (price : 8*(t+1)*m.choose k*2^L ≤ k.factorial)
    (F C : Fam n) (anti : Anti F d) (_cf : C ⊆ F) (big : n.descFactorial d ≤ 2*C.card)
    (W : Pool n) (wt : W.card = t) (p : Word n) (near : ∀ b ∈ C, UBound.dist p b W ≤ u)
    (ready : ∀ a ∈ C, Strong F W t J w a) :
    ∃ V : Pool n, V.card = t ∧ ∃ z : Word n, ∀ b ∈ C, UBound.dist z b V ≤ 8*q+1+8*q*r := by
  have val : 0 < n.descFactorial d := Nat.descFactorial_pos.mpr (by omega)
  have cn : C.Nonempty := card_pos.mp (by omega)
  let l := t-8*q
  have tl : t = l+8*q := by unfold l; omega
  -- Both rows in each comparison need an assigned support.
  obtain ⟨G,gc,gn,S,j,sz,uni,stop,high⟩ := focus (show l ≤ n by omega) cn
  obtain ⟨z,zg⟩ := gn
  have cover : UCost.Hit C l S z := by
    intro b hb
    obtain ⟨H,hf,bh,A,wa,ac,same,sp,dense⟩ := ready b hb
    refine secondhit (k := 4*q) A S G z b zg uni sz ac (by omega) (by omega)
      (by omega) cheapn stop ?_
    intro e he
    obtain ⟨K,kf,ek,B,wb,bc,same',sp',dense'⟩ := ready e (gc he)
    have cross (c : Word n) (hc : c ∈ H) (e : Word n) (he : e ∈ K) :
        t ≤ ulam_lcs n c e := by
      have := anti c (hf hc) e (kf he)
      omega
    obtain ⟨T,ts,large,agree⟩ := loss_pair (g := q) dn A B W H K b e p bh ek
      wa wb wt ac bc (near b hb) (near e (gc he)) space side wp ml room logt sm lg log kl
      price same sp dense same' sp' dense' cross
    exact ⟨T,ts.trans inter_subset_left,large,agree⟩
  obtain ⟨V,vt,endbd⟩ := getorder dn (show t ≤ 2^r by omega) tl C C G (Subset.refl C)
    big S sz uni z cover high
  exact ⟨V,vt,z,endbd⟩

lemma concentrate {n t d U w J L m r k : ℕ} (dn : n=d+t) (ht : 4 ≤ t)
    (space : 2*U+3*J+2 ≤ L) (side : 2^14*J*(3*J+3) ≤ w) (wp : 0<w)
    (ml : 2*L ≤ m) (room : 12*d*L ≤ m*w) (log : 8*(t+1) ≤ 2^L)
    (sm : 6*L*(512*r) ≤ w) (lg : 12*m*(512*r)+2*J ≤ d)
    (width : n < 2^r) (kl : 6*k ≤ L)
    (price : 8*(t+1)*m.choose k*2^L ≤ k.factorial)
    (stab : 2^54*(128*J^2)^6 < t)
    (F : Fam n) (anti : Anti F d) (W : Pool n) (wt : W.card = t)
    (C : Fam n)
    (large : (2*t)*n.descFactorial d ≤ (2*t+1)*C.card)
    (z : Word n) (near : ∀ b ∈ C, UBound.dist z b W ≤ U)
    (ready : ∀ a ∈ C, Strong F W t J w a) :
    ∃ (V : Pool n) (v : Word n), V.card = t ∧ ∀ c ∈ C, Same c v V := by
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
  exact ulam_support_stability dn C W R wt small stab ht meet large

lemma budget {M p c t u B N : ℕ} (high : 4*t+2 ≤ B)
    (Z : ℕ) (ze : Z = (t+1)*B) (ut : u ≤ t)
    (cap : Z*N ≤ Z*p + (t-u)*M) (loss : Z*(p-c) ≤ M)
    (near : (4*t+1)*M ≤ (4*t+2)*N) :
    B*(N-c) ≤ M ∧ (2*t)*M ≤ (2*t+1)*c ∧ ∀ v < u, Z*N ≤ Z*c+(t-v)*M := by
  have all : Z*N ≤ Z*c + ((t-u)+1)*M := by
    have up := Nat.mul_le_mul_left Z (show p ≤ c + (p-c) by omega)
    rw [mul_add] at up
    rw [add_mul,one_mul]
    omega
  have g := Nat.mul_le_mul_right M (show t-u+1 ≤ t+1 by omega)
  have lim : B*(N-c) ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < t+1 by omega)
    rw [← mul_assoc,← ze,Nat.mul_sub]
    omega
  refine ⟨lim,?_,?_⟩
  · have h := (Nat.mul_le_mul_right (N-c) high).trans lim
    rw [Nat.mul_sub] at h
    rw [show 4*t+1 = 2*(2*t)+1 by omega,add_mul,one_mul,mul_assoc 2 (2*t) M] at near
    rw [show 4*t+2 = 2*(2*t+1) by omega,mul_assoc 2 (2*t+1) c] at h
    rw [show 4*t+2 = 2*(2*t+1) by omega] at near
    omega
  intro v vu
  exact all.trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (by omega)))

lemma tests {n t d U w J L m r k B P : ℕ} (dn : n=d+t) (ht : 4 ≤ t)
    (D : ℕ) (ds : 2 ≤ D) (td : t ≤ D^4) (high : 4*t+2 ≤ B)
    (wp : 0<w) (wc : 2*w ≤ t) (width : n < 2^r)
    (base : (t+1)*B*(2*t*(t+1))^U ≤ 2^J)
    (stab : 2^54*(128*J^2)^6 < t)
    (space : 2*U+3*J+2 ≤ L) (side : 2^14*J*(3*J+3) ≤ w)
    (ml : 2*L ≤ m) (room : 12*d*L ≤ m*w) (log : 8*(t+1) ≤ 2^L)
    (sm : 6*L*(512*r) ≤ w) (lg : 12*m*(512*r)+2*P ≤ d) (jp : J ≤ P)
    (kl : 6*k ≤ L) (price : 8*(t+1)*m.choose k*2^L ≤ k.factorial)
    (steps : ∀ u : ℕ, U < u → u ≤ t → ∃ j q : ℕ,
      (t+1)*B*(2*t*(t+1))^u ≤ 2^j ∧ 0 < q ∧ n+1 ≤ 2^(4*q) ∧
      ((1+40*q < u ∧ 2592*D*(j+8*q) ≤ (4*q)*(4*q) ∧ 5184*D ≤ q ∧
        2^13*d ≤ w*q ∧ 2^12*(3*j+8*q+2)^2*(w+16*d) ≤ w^2*q^2) ∨
       (8*q+1+8*q*r < u ∧ 2592*(j+8*q) ≤ (4*q)*(4*q) ∧ j ≤ P ∧
        2*u+3*j+9*q+3 ≤ L ∧ 2^14*j*(3*j+9*q+3) ≤ w*(q+1)^2)))
    (F : Fam n) (anti : Anti F d) (big : (4*t+1)*n.descFactorial d ≤ (4*t+2)*F.card) :
    ∃ C ⊆ F, B*(F.card-C.card) ≤ n.descFactorial d ∧ (2*t)*n.descFactorial d ≤ (2*t+1)*C.card ∧
      ∃ (V : Pool n) (v : Word n), V.card = t ∧ ∀ c ∈ C, Same c v V := by
  classical
  let M := n.descFactorial d
  let Z := (t+1)*B
  have step (u : ℕ) (ut : u ≤ t) (D₀ : Fam n) (pf : D₀ ⊆ F)
      (cap : Z*F.card ≤ Z*D₀.card + (t-u)*M) (W : Pool n) (wt : W.card = t)
      (a : Word n) (near : ∀ b ∈ D₀, UBound.dist a b W ≤ u) :
      ∃ C ⊆ F, B*(F.card-C.card) ≤ n.descFactorial d ∧ (2*t)*n.descFactorial d ≤ (2*t+1)*C.card ∧
        ∃ (V : Pool n) (v : Word n), V.card = t ∧ ∀ c ∈ C, Same c v V := by
    induction u using Nat.strong_induction_on generalizing D₀ W a with
    | h u ih =>
      have pick (j : ℕ) (bill : Z*(2*t*(t+1))^u ≤ 2^j) :
          ∃ C ⊆ D₀, B*(F.card-C.card) ≤ M ∧ (2*t)*M ≤ (2*t+1)*C.card ∧
          (∀ v < u, Z*F.card ≤ Z*C.card+(t-v)*M) ∧ ∀ b ∈ C, Strong F W t j w b := by
        obtain ⟨C,cp,loss,ready⟩ := strongCert dn D₀ W wt wp wc bill (local_split D₀ W a wt ht near)
        rw [card_sdiff_of_subset cp] at loss
        obtain ⟨tiny,large,cont⟩ := budget high Z rfl ut cap loss big
        refine ⟨C,cp,tiny,large,cont,?_⟩
        intro b hb
        obtain ⟨G,gp,rest⟩ := ready b hb
        exact ⟨G,gp.trans pf,rest⟩
      by_cases done : u ≤ U
      · have cheap : Z*(2*t*(t+1))^u ≤ 2^J :=
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) done)).trans base
        obtain ⟨C,cp,tiny,large,_,ready⟩ := pick J cheap
        refine ⟨C,cp.trans pf,tiny,large,?_⟩
        exact concentrate dn ht space side wp ml room log sm (by omega) width kl
          price stab F anti W wt C large a (fun b hb => (near b (cp hb)).trans done) ready
      obtain ⟨j,q,bill,qp,cn,branch⟩ := steps u (by omega) ut
      obtain ⟨C,cp,_,large,cont,ready⟩ := pick j bill
      have half : M ≤ 2*C.card := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*t by omega)
        rw [← mul_assoc]
        exact large.trans (Nat.mul_le_mul_right _ (by omega))
      rcases branch with ⟨drop,ct,_,charge,good⟩ | ⟨drop,ct,short,slots,fee⟩
      · have rd (b) (hb : b ∈ C) : Ready F W t j w b := by
          obtain ⟨G,gf,bg,A,wa,sz,uni,sp,_⟩ := ready b hb
          exact ⟨G,gf,bg,A,wa,sz,uni,sp⟩
        obtain ⟨V,vt,z,nz⟩ := ulam_boosted_contraction dn D ds td (by omega) qp ct cn wp charge good
          F C anti (cp.trans pf) half W wt rd
        exact ih _ drop (by omega) C (cp.trans pf) (cont _ drop) V vt z nz
      obtain ⟨V,vt,z,nz⟩ := midblock dn width (by omega) qp ct cn wp slots fee ml room log sm
        (by omega) kl price F C anti (cp.trans pf) half W wt a (fun b hb => near b (cp hb)) ready
      exact ih _ drop (by omega) C (cp.trans pf) (cont _ drop) V vt z nz
  obtain ⟨W,_,wt⟩ := exists_subset_card_eq (show t ≤ (univ : Pool n).card by
    rw [card_univ,Fintype.card_fin]; omega)
  refine step t le_rfl F (Subset.refl F) ?_ W wt 1 ?_
  · exact Nat.le_add_right _ _
  intro b _
  obtain ⟨D,sub,eq,_⟩ := deletion 1 b W
  exact eq.ge.trans ((card_le_card sub).trans wt.le)

end UWide

end

section

namespace UWide

lemma root {n t r : ℕ} (bl : 2^48 ≤ r+1) (low : 2^(r-1) ≤ n)
    (high : n+1 ≤ 2^r) (tn : t ≤ n) (nt : n ≤ t^2) :
    ∃ D : ℕ, 2 ≤ D ∧ t ≤ D^4 ∧ D^2 ≤ 8*t := by
  let k := (r+3)/4
  have kp : 1 ≤ k := by unfold k; omega
  have lower : r ≤ k*4 := by unfold k; omega
  have upper : k*4 ≤ 6+(r-1) := by unfold k; omega
  refine ⟨2^k,?_,?_,?_⟩
  · exact (show (2:ℕ) ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide) kp)
  · calc
      t ≤ 2^r := by omega
      _ ≤ 2^(k*4) := Nat.pow_le_pow_right (by decide) lower
      _ = _ := pow_mul _ _ _
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = 2^(k*4) := by rw [pow_mul 2 k 4, ← pow_mul (2^k) 2 2]
      _ ≤ 2^(6+(r-1)) := Nat.pow_le_pow_right (by decide) upper
      _ = 64*2^(r-1) := by rw [pow_add, show (2:ℕ)^6 = 64 by decide]
      _ ≤ 64*t^2 := Nat.mul_le_mul_left _ (low.trans nt)
      _ = _ := by ring

/-- Pay for a block of length 6P, with occupancy proportional to R times P. -/
lemma baseprice {n t d w b r R P m D : ℕ} (br : b = r+1) (bl : 2^48 ≤ b)
    (dp : d ≤ R*t) (rp : 1 ≤ R) (rl : 2^128*R*b^2 ≤ t) (dl : R*t ≤ 4097*d)
    (ht : b^100 ≤ t) (wl : t ≤ 3*w) (logn : n+1 ≤ 2^r) (tn : t ≤ n)
    (pe : P = b^8 + 2^52*(R*b+D*b^2)) (me : m = 2^10*R*P)
    (_ds : 2 ≤ D) (dh : D^2 ≤ 8*t) :
    2^54*(128*(b^7)^2)^6 < t ∧
    2*(b^5)+3*(b^7)+2 ≤ 6*P ∧
    2^14*(b^7)*(3*(b^7)+3) ≤ w ∧
    2*(6*P) ≤ m ∧
    12*d*(6*P) ≤ m*w ∧
    8*(t+1) ≤ 2^(6*P) ∧
    6*(6*P)*(512*r) ≤ w ∧
    12*m*(512*r)+2*P ≤ d ∧
    8*(t+1)*m.choose P*2^(6*P) ≤ P.factorial ∧
    2^36*(P*b) ≤ t := by
  have bp : 0 < b := by omega
  have rb : r ≤ b := by omega
  have p8 : b^8 ≤ P := by omega
  -- The stability, side and logarithm tests in the earlier lemma do not depend on d.
  obtain ⟨stab,space,side,_,_,logs,_,_⟩ := UFixed.baseprice2 (d := t) br bl
    (Nat.le_mul_of_pos_left _ bp) (by omega) ht wl logn tn
  have pay : 2^36*(P*b) ≤ t := by
    have first : 2^38*b^9 ≤ t := by
      calc
        _ ≤ b*b^9 := Nat.mul_le_mul_right _ (by omega)
        _ = b^10 := by ring
        _ ≤ b^100 := Nat.pow_le_pow_right bp (by decide)
        _ ≤ t := ht
    have second : 2^90*(R*b^2) ≤ t := by
      calc
        _ ≤ 2^128*(R*b^2) := Nat.mul_le_mul_right _ (by decide)
        _ = 2^128*R*b^2 := (Nat.mul_assoc _ _ _).symm
        _ ≤ t := rl
    have third : 2^90*(D*b^3) ≤ t := by
      have coeff : 2^183 ≤ b^4 :=
        (show (2:ℕ)^183 ≤ (2^48)^4 by decide).trans (Nat.pow_le_pow_left bl _)
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      calc
        _ = (2^180*b^6)*D^2 := by ring
        _ ≤ (2^180*b^6)*(8*t) := Nat.mul_le_mul_left _ dh
        _ = (2^183*b^6)*t := by ring
        _ ≤ (b^4*b^6)*t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ coeff)
        _ = b^10*t := by ring
        _ ≤ t*t := Nat.mul_le_mul_right _
          ((Nat.pow_le_pow_right bp (by decide : 10 ≤ 100)).trans ht)
        _ = _ := (pow_two _).symm
    rw [pe, show 2^36*((b^8 + 2^52*(R*b+D*b^2))*b) =
      2^36*b^9 + 2^88*(R*b^2) + 2^88*(D*b^3) by ring]
    omega
  refine ⟨stab,space.trans (Nat.mul_le_mul_left _ p8),side,?_,?_,
    logs.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ p8)),?_,?_,?_,pay⟩
  · rw [me, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [me]
    calc
      _ ≤ 12*(R*(3*w))*(6*P) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (dp.trans (Nat.mul_le_mul_left _ wl)))
      _ = 216*(R*P*w) := by ring
      _ ≤ 2^10*(R*P*w) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 by decide)
    calc
      _ ≤ 3*(6*(6*P)*(512*b)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ rb))
      _ = (3*6*6*512)*(P*b) := by ring
      _ ≤ 2^36*(P*b) := Nat.mul_le_mul_right _ (by decide)
      _ ≤ _ := pay.trans wl
  · have small : P ≤ R*(P*b) :=
      (Nat.le_mul_of_pos_right _ bp).trans (Nat.le_mul_of_pos_left _ rp)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4097 by decide)
    rw [me]
    calc
      _ ≤ 4097*(12*(2^10*R*P)*(512*b)+2*(R*(P*b))) := Nat.mul_le_mul_left _
        (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ rb))
          (Nat.mul_le_mul_left _ small))
      _ = (4097*(12*2^10*512+2))*(R*(P*b)) := by ring
      _ ≤ 2^36*(R*(P*b)) := Nat.mul_le_mul_right _ (by decide)
      _ = R*(2^36*(P*b)) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left R pay).trans dl
  · have two : 4*b ≤ b^8 := by
      calc
        _ ≤ b*b := Nat.mul_le_mul_right _ (by omega)
        _ = b^2 := (pow_two b).symm
        _ ≤ _ := Nat.pow_le_pow_right bp (by decide)
    have allowance : 8*(t+1)*2^(6*P) ≤ 128^P := by
      calc
        _ ≤ 8*2^r*2^(6*P) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ((Nat.succ_le_succ tn).trans logn))
        _ = 2^(3+r+6*P) := by rw [pow_add, pow_add, show (2 : ℕ)^3 = 8 by decide]
        _ ≤ 2^(7*P) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = _ := by rw [pow_mul, show (2 : ℕ)^7 = 128 by decide]
    have cap : 9*m*128 ≤ P*P := by
      have pool : R*b ≤ P := by
        rw [pe]
        exact ((Nat.le_add_right _ (D*b^2)).trans
          (Nat.le_mul_of_pos_left _ (by decide : 0 < (2:ℕ)^52))).trans (Nat.le_add_left _ _)
      rw [me]
      calc
        _ = (9*2^10*128)*R*P := by ring
        _ ≤ b*R*P := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        _ = (R*b)*P := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ pool
    calc
      _ = m.choose P * (8*(t+1)*2^(6*P)) := by ring
      _ ≤ m.choose P * 128^P := Nat.mul_le_mul_left _ allowance
      _ ≤ _ := UGrow.price cap

end UWide

end

section

namespace UWide

-- Both contraction estimates use the same certificate size.
private lemma step_bill {t r b u : ℕ} (br : b = r+1) (bl : 2^48 ≤ b)
    (log : t+1 ≤ 2^r) (hu : b^5 < u) :
    (t+1)*2^(b^3)*(2*t*(t+1))^u ≤ 2^(4*b*u) := by
  have bp : 0 < b := by omega
  have tw : 2*t ≤ 2^b := by rw [br,pow_succ]; omega
  have one : t+1 ≤ 2^b := log.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have step : 2*t*(t+1) ≤ 2^(b+b) := by
    rw [pow_add]
    exact Nat.mul_le_mul tw one
  have cube : b^3 ≤ u := (Nat.pow_le_pow_right bp (by decide : 3 ≤ 5)).trans hu.le
  have low : b ≤ b^3 := by simpa using Nat.pow_le_pow_right bp (by decide : 1 ≤ 3)
  have exp : b+b^3+(b+b)*u ≤ 4*b*u := by
    calc
      _ ≤ 2*u+(b+b)*u := Nat.add_le_add (by omega) le_rfl
      _ = (2+(b+b))*u := (add_mul _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  calc
    _ ≤ 2^b*2^(b^3)*(2^(b+b))^u :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ one) (Nat.pow_le_pow_left step _)
    _ = 2^(b+b^3+(b+b)*u) := by rw [← pow_add,← pow_mul,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) exp

private lemma fast_cost {t d w b R j q : ℕ}
    (dp : d ≤ R*t) (rp : 1 ≤ R) (rl : 2^128*R*b^2 ≤ t) (wl : t ≤ 3*w)
    (bound : 3*j+8*q+2 ≤ 4096*b*q) :
    2^12*(3*j+8*q+2)^2*(w+16*d) ≤ w^2*q^2 := by
  have scale : 2^12*4096^2*51*R*b^2 ≤ w := by
    have small : 3*(2^12*4096^2*51*R*b^2) ≤ t := by
      calc
        _ = (3*2^12*4096^2*51)*R*b^2 := by ring
        _ ≤ 2^128*R*b^2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
        _ ≤ _ := rl
    omega
  have size : w+16*d ≤ 51*R*w := by
    have dw : d ≤ 3*(R*w) := by
      calc
        _ ≤ R*(3*w) := dp.trans (Nat.mul_le_mul_left _ wl)
        _ = _ := by ring
    have pos : w ≤ R*w := Nat.le_mul_of_pos_left _ rp
    rw [mul_assoc 51]
    omega
  calc
    _ ≤ 2^12*(4096*b*q)^2*(51*R*w) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)) size
    _ = (2^12*4096^2*51*R*b^2)*w*q^2 := by ring
    _ ≤ w*w*q^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ scale)
    _ = _ := by rw [pow_two w]

private lemma slow_cost {t w b j q : ℕ} (bl : 2^48 ≤ b) (ht : b^100 ≤ t)
    (wl : t ≤ 3*w) (bound : 3*j+9*q+3 ≤ 512*b^2*q) :
    2^14*j*(3*j+9*q+3) ≤ w*(q+1)^2 := by
  have bp : 0 < b := by omega
  have scale : 2^14*512^2*b^4 ≤ w := by
    have small : 3*(2^14*512^2*b^4) ≤ t := by
      calc
        _ = (3*2^14*512^2)*b^4 := by ring
        _ ≤ b*b^4 := Nat.mul_le_mul_right _ (by omega)
        _ = b^5 := by ring
        _ ≤ b^100 := Nat.pow_le_pow_right bp (by decide)
        _ ≤ _ := ht
    omega
  calc
    _ ≤ 2^14*(512*b^2*q)*(512*b^2*q) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) bound
    _ = (2^14*512^2*b^4)*q^2 := by ring
    _ ≤ _ := Nat.mul_le_mul scale (Nat.pow_le_pow_left (Nat.le_succ q) _)

set_option maxHeartbeats 600000 in
lemma midprice {n t d w b r R P D : ℕ} (br : b = r+1) (bl : 2^48 ≤ b)
    (dp : d ≤ R*t) (rp : 1 ≤ R) (rl : 2^128*R*b^2 ≤ t) (ht : b^100 ≤ t)
    (wl : t ≤ 3*w) (logn : n+1 ≤ 2^r) (tn : t ≤ n)
    (pe : P = b^8 + 2^52*(R*b+D*b^2)) (ds : 2 ≤ D) :
    ∀ u : ℕ, b^5 < u → u ≤ t → ∃ j q : ℕ,
      (t+1)*2^(b^3)*(2*t*(t+1))^u ≤ 2^j ∧ 0 < q ∧ n+1 ≤ 2^(4*q) ∧
      ((1+40*q < u ∧ 2592*D*(j+8*q) ≤ (4*q)*(4*q) ∧ 5184*D ≤ q ∧
        2^13*d ≤ w*q ∧ 2^12*(3*j+8*q+2)^2*(w+16*d) ≤ w^2*q^2) ∨
       (8*q+1+8*q*r < u ∧ 2592*(j+8*q) ≤ (4*q)*(4*q) ∧ j ≤ P ∧
        2*u+3*j+9*q+3 ≤ 6*P ∧ 2^14*j*(3*j+9*q+3) ≤ w*(q+1)^2)) := by
  intro u hu _
  have bp : 0 < b := by omega
  have bill := step_bill br bl ((Nat.succ_le_succ tn).trans logn) hu
  by_cases high : 2^48*(R+D*b) ≤ u
  · let q := u/128
    have low : 2^40*(R+D*b) ≤ q := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 128)).mpr
      omega
    have db : D ≤ D*b := Nat.le_mul_of_pos_right _ bp
    have bd : b ≤ D*b := Nat.le_mul_of_pos_left _ (by omega)
    have qp : 0 < q := by omega
    have up : u ≤ 256*q := by unfold q; omega
    have drop : 1+40*q < u := by unfold q; omega
    have jq : 4*b*u ≤ 1024*(b*q) := by
      calc
        _ ≤ 4*b*(256*q) := Nat.mul_le_mul_left _ up
        _ = _ := by ring
    have qsmall : q ≤ b*q := Nat.le_mul_of_pos_left _ bp
    refine ⟨4*b*u,q,bill,qp,logn.trans (Nat.pow_le_pow_right (by decide) (by omega)),
      Or.inl ⟨drop,?_,by omega,?_,?_⟩⟩
    · calc
        _ ≤ 2592*D*(2048*(b*q)) := Nat.mul_le_mul_left _ (by omega)
        _ = (5308416*(D*b))*q := by ring
        _ ≤ q*q := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := Nat.mul_le_mul (by omega) (by omega)
    · calc
        _ ≤ 2^13*(R*(3*w)) := Nat.mul_le_mul_left _ (dp.trans (Nat.mul_le_mul_left _ wl))
        _ = w*(24576*R) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    apply fast_cost dp rp rl wl
    rw [mul_assoc 4096 b q]
    omega
  -- At the smaller radii all certified supports fit in the block comparison.
  let q := u/(16*b)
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
  have jq : 4*b*u ≤ 128*(b^2*q) := by
    calc
      _ ≤ 4*b*(32*b*q) := Nat.mul_le_mul_left _ up
      _ = _ := by ring
  have square : b^2 ≤ b^3 := Nat.pow_le_pow_right bp (by decide)
  have qsmall : q ≤ b^2*q := Nat.le_mul_of_pos_left _ (Nat.pow_pos bp)
  have jcap : 4*b*u ≤ P := by
    calc
      _ ≤ 4*b*(2^48*(R+D*b)) := Nat.mul_le_mul_left _ (lt_of_not_ge high).le
      _ = 2^50*(R*b+D*b^2) := by ring
      _ ≤ 2^52*(R*b+D*b^2) := Nat.mul_le_mul_right _ (by decide)
      _ ≤ _ := by omega
  have uj : u ≤ 4*b*u := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨4*b*u,q,bill,qp,logn.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    Or.inr ⟨by omega,?_,jcap,by omega,?_⟩⟩
  · calc
      _ ≤ 2592*(256*(b^2*q)) := Nat.mul_le_mul_left _ (by omega)
      _ = (663552*b^2)*q := by ring
      _ ≤ q*q := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := Nat.mul_le_mul (by omega) (by omega)
  apply slow_cost bl ht wl
  rw [mul_assoc 512 (b^2) q]
  omega

end UWide

end

namespace UWide
open UBound Finset USlice
lemma expo (k : ℕ) (hk : 32 ≤ k) : 256*(k+1) ≤ 2^k := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

lemma scale {n t r l H : ℕ} (tn : t ≤ n) (nt : n ≤ t^2) (hl : 2^48 ≤ H) (high : 2^H ≤ t)
    (tl : t ≤ 2^l) (re : r = Nat.clog 2 (n+1)) :
    2^48 ≤ r+1 ∧ 2^(r-1) ≤ n ∧ n+1 ≤ 2^r ∧ (r+1)^100 ≤ t ∧ r+1 ≤ 4*l := by
  have logn : n+1 ≤ 2^r := by rw [re]; exact Nat.le_pow_clog (by decide) _
  have hr : 2^48 ≤ r := le_of_not_gt fun h =>
    (show 2^H ≤ 2^r from high.trans (by omega)).not_gt (Nat.pow_lt_pow_right (by decide) (h.trans_le hl))
  have low : 2^(r-1) ≤ n := Nat.le_of_lt_succ (Nat.pow_lt_of_lt_clog
    (show r-1 < Nat.clog 2 (n+1) from by rw [← re]; omega))
  have lg : 2^(r-1) ≤ 2^(l*2) := low.trans (nt.trans
    ((Nat.pow_le_pow_left tl 2).trans_eq (pow_mul _ _ _).symm))
  have cap : r-1 ≤ l*2 := le_of_not_gt fun h => lg.not_gt (Nat.pow_lt_pow_right (by decide) h)
  refine ⟨by omega,low,logn,?_,by omega⟩
  have width : r+1 ≤ 2^(r/256) :=
    le_trans (by omega : r+1 ≤ 256*(r/256+1)) (expo _ (by omega))
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = (r+1)^200 := (pow_mul _ 100 2).symm
    _ ≤ (2^(r/256))^200 := Nat.pow_le_pow_left width _
    _ = 2^(r/256*200) := (pow_mul _ _ _).symm
    _ ≤ 2^(r-1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ t^2 := low.trans nt

end UWide

open UBound Finset


lemma UWide.params {n t d l H : ℕ} (dn : n=d+t) (hl : 2^48 ≤ H) (high : 2^H ≤ t)
    (tl : t ≤ 2^l) (wide : 2^150*d*l^2 ≤ t^2) (dt : t ≤ 4096*d) :
    ∃ R D r : ℕ, r = Nat.clog 2 (n+1) ∧ 2^48 ≤ r+1 ∧ d ≤ R*t ∧ 1 ≤ R ∧
      2^128*R*(r+1)^2 ≤ t ∧ R*t ≤ 4097*d ∧ (r+1)^100 ≤ t ∧ n+1 ≤ 2^r ∧
      2 ≤ D ∧ t ≤ D^4 ∧ D^2 ≤ 8*t := by
  have tp : 1 < t := (show 1 < (2:ℕ)^H from
    one_lt_pow₀ (by decide) (by omega)).trans_le high
  have lp : 0 < l := by
    by_contra! h
    rw [show l = 0 by omega,pow_zero] at tl
    omega
  have nt : n ≤ t^2 := by
    have := (Nat.le_mul_of_pos_right (2^150*d) ((show 0 < l^2 from Nat.pow_pos lp))).trans wide
    omega
  let r := Nat.clog 2 (n+1)
  let b := r+1
  have tn : t ≤ n := by omega
  obtain ⟨bl,low,logn,ht,cap⟩ := UWide.scale tn nt hl high tl (show r = _ from rfl)
  obtain ⟨D,ds,td,dh⟩ := UWide.root bl low logn tn nt
  let R := d/t+1
  have rp : 1 ≤ R := Nat.succ_pos _
  have tp' : 0 < t := by omega
  have rt : d ≤ R*t ∧ R*t ≤ 4097*d := by
    have rem := Nat.mod_lt d tp'
    have eq := Nat.mod_add_div d t
    unfold R
    rw [add_mul,one_mul,mul_comm (d/t)]
    omega
  have rl : 2^128*R*b^2 ≤ t := by
    apply Nat.le_of_mul_le_mul_right _ tp'
    calc
      _ = 2^128*(R*t)*b^2 := by ring
      _ ≤ 2^128*(4097*d)*(4*l)^2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ rt.2) (Nat.pow_le_pow_left cap _)
      _ = (2^128*4097*16)*d*l^2 := by ring
      _ ≤ 2^150*d*l^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ ≤ t^2 := wide
      _ = t*t := pow_two _
  exact ⟨R,D,r,rfl,bl,rt.1,rp,rl,rt.2,ht,logn,ds,td,dh⟩

theorem ulam_log_concentration {n t d l H : ℕ} (dn : n=d+t) (hl : 2^48 ≤ H) (high : 2^H ≤ t)
    (tl : t ≤ 2^l) (wide : 2^150*d*l^2 ≤ t^2)
    (dt : t ≤ 4096*d) (F : Fam n) (anti : Anti F d)
    (sufficient : (4*t+1)*n.descFactorial d ≤ (4*t+2)*F.card) :
    ∃ C ⊆ F, 2^((Nat.clog 2 (n+1)+1)^3)*(F.card-C.card) ≤ n.descFactorial d ∧
      (2*t)*n.descFactorial d ≤ (2*t+1)*C.card ∧
      ∃ (V : Pool n) (v : Word n), V.card = t ∧ ∀ c ∈ C, Same c v V := by
  obtain ⟨R,D,r,re,bl,dp,rp,rl,dl,ht,logn,ds,td,dh⟩ :=
    UWide.params dn hl high tl wide (by omega)
  let b := r+1
  have br : b = r+1 := rfl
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
  obtain ⟨_,_,base,_⟩ := UFixed.bill2 br bl (Nat.zero_le _) logn tn
  obtain ⟨stab,space,side,ml,mroom,logs,sm,lg,price,pb⟩ :=
    UWide.baseprice br bl dp rp rl dl ht wl logn tn pe me ds dh
  have jp : b^7 ≤ P := (Nat.pow_le_pow_right bp (by decide : 7 ≤ 8)).trans (by omega)
  have steps := UWide.midprice br bl dp rp rl ht wl logn tn pe ds
  have hi : 4*t+2 ≤ 2^(b^3) := by
    have quad : 2*b ≤ b^3 := by
      calc
        _ ≤ b*b := Nat.mul_le_mul_right _ (by omega)
        _ = b^2 := (pow_two b).symm
        _ ≤ _ := Nat.pow_le_pow_right bp (by decide)
    calc
      _ ≤ 2^(r+2) := by rw [pow_add]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨C,cf,tiny,large,V,v,vt,pure⟩ := UWide.tests dn (by omega) D ds td hi wp wc
    (show n < 2^r from logn) base stab space side ml mroom logs sm lg jp (le_refl _)
    price steps F anti sufficient
  rw [← re]
  exact ⟨C,cf,tiny,large,V,v,vt,pure⟩
