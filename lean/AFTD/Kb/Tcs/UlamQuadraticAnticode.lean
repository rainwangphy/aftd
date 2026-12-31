import AFTD.Prelude
import AFTD.Kb.Tcs.UlamQuadraticConcentration
import AFTD.Kb.Tcs.UlamGapAlignment
import AFTD.Kb.Tcs.UlamGapEncoding
import AFTD.Kb.Tcs.UlamCubicStructure
import AFTD.Kb.Tcs.UlamCubicAnticode
import AFTD.Kb.Tcs.UlamExtendCenter
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamWeightedPairCharge
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamRarePositionCharge
import AFTD.Kb.Tcs.UlamPolynomialAnticode

/-!
# ulam_quadratic_anticode

Topic: combinatorics   Node: 4ccfa57c1fbe

Provenance: original. Related work: IN-3659, OP-4544. Conjecture 1 of arXiv:2403.02276. Theorems 1.1 and 1.2 and Section 6 of arXiv:2612.40620 give an exponential sufficient threshold and ask to improve it. Strengthens the sufficient growth rate in ulam_cubic_anticode. The literature threshold is 2^{d+O(d^{2/3})}.

There exists C ∈ ℕ with 0 < C such that for every n,d ∈ ℕ satisfying 1 ≤ n, d ≤ n and C*d^2 < n, the following two conclusions hold together. Write ok(F) for the assertion that every pair of members of the finite family F of permutations of Fin n has longest common subsequence length at least n−d. First, Nat.descFactorial n d is the greatest element (IsGreatest) of the set of natural numbers s such that there exists a family F with ok(F) and cardinality s. This asserts both attainment and the upper bound. Second, if d+2<n then for every F, if ok(F) and F has cardinality Nat.descFactorial n d, there exist a subset A of Fin n of cardinality n−d and a reference permutation τ of Fin n such that for every permutation π, membership of π in F is equivalent to agreement of the relative orders of π and τ on A. Agreement means that for all x,y in A, π⁻¹(x)<π⁻¹(y) if and only if τ⁻¹(x)<τ⁻¹(y). Only the forward implication from maximal cardinality to this description of F is asserted.
-/

namespace UBound

def gapCut (d : ℕ) := 2^800 * d^2
lemma bit_gap {d k h s l p w : ℕ} (hd : 0 < d)
    (slow : d ≤ 2^(4*s)) (shigh : 2^(4*s) ≤ 2^16*d)
    (cap : s*l ≤ s*k+k) (pl : 2*p ≤ l) (pk : p ≤ k)
    (width : w+4*(s*l) ≤ 4*(s*k)+12*k+4*h) :
    2^w * d^(2*(l-p)) ≤ 2^(28*k+4*h) * d^(2*(k-p)) := by
  by_cases e : l ≤ k
  · have m : w ≤ (12*k+4*h)+(4*s)*(k-l) := by
      rw [Nat.mul_sub,mul_assoc,mul_assoc]
      omega
    calc
      _ ≤ 2^((12*k+4*h)+(4*s)*(k-l)) * d^(2*(l-p)) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) m)
      _ = 2^(12*k+4*h) * (2^(4*s))^(k-l) * d^(2*(l-p)) := by rw [pow_add, pow_mul 2 (4*s)]
      _ ≤ 2^(12*k+4*h) * (2^16*d)^(k-l) * d^(2*(l-p)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left shigh _))
      _ = 2^(12*k+4*h+16*(k-l)) * d^(k-l+2*(l-p)) := by
        rw [mul_pow, pow_add 2 (12*k+4*h), pow_add d, pow_mul 2 16]
        ring
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.pow_le_pow_right hd (by omega))
  have we : w ≤ 12*k+4*h := by
    have := Nat.mul_le_mul_left s (Nat.le_of_not_ge e)
    omega
  have lmt : s*(l-k) ≤ k := by rw [Nat.mul_sub]; omega
  have exp : (4*s)*(2*(l-k)) ≤ 12*k := by
    rw [show (4*s)*(2*(l-k)) = 8*(s*(l-k)) by ring]
    omega
  calc
    _ = 2^w * (d^(2*(l-k)) * d^(2*(k-p))) := by rw [← pow_add, show 2*(l-k)+2*(k-p) = 2*(l-p) by omega]
    _ ≤ 2^w * ((2^(4*s))^(2*(l-k)) * d^(2*(k-p))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left slow _))
    _ = 2^(w+(4*s)*(2*(l-k))) * d^(2*(k-p)) := by rw [← pow_mul,← mul_assoc,← pow_add]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

lemma gapSmall {d n q h k s y v p w f L B G I J K : ℕ}
    (hd : 0 < d) (room : gapCut d ≤ n) (hk : 0 < k) (eq : q+2*h+k=d)
    (hs : s = scale3 d) (cap : s*(y+v) ≤ s*k+k) (pl : 2*p ≤ y+v) (py : p ≤ y)
    (width : w+4*(s*(y+v)) ≤ 4*(s*k)+12*k+4*h)
    (fl : f ≤ 4*L) (lb : L ≤ 2^(k+1)*B) (bg : B ≤ 2^(h+1)*G)
    (gi : G ≤ 2^(y+1)*I) (ij : I ≤ 2^(v+1)*J) (jk : J ≤ 2^(p+1)*K)
    (count : 2^(7*h) * K ≤ 2^256*n^h * (n^p * (2^(w+2*p) * (16384*d^2)^(y-p) *
      (4^(h+k) * ((262144*d^2)^v * n^(q+h)))))) :
    f ≤ gapCut d*n^(d-1) := by
  obtain ⟨low,sm,big⟩ := scale3_spec hd
  rw [← hs] at low sm big
  obtain ⟨up,kp⟩ := short_length low cap pl
  have pk : p ≤ k := by omega
  have bits := bit_gap hd sm big cap pl pk width
  have est : f ≤ 2^(7+k+h+y+v+p)*K := by
    calc
      _ ≤ 4*(2^(k+1)*(2^(h+1)*(2^(y+1)*(2^(v+1)*(2^(p+1)*K))))) :=
        fl.trans (Nat.mul_le_mul_left _ (lb.trans (Nat.mul_le_mul_left _ (bg.trans
          (Nat.mul_le_mul_left _ (gi.trans (Nat.mul_le_mul_left _ (ij.trans
          (Nat.mul_le_mul_left _ jk)))))))))
      _ = _ := by simp only [pow_add]; ring
  let j := k-p
  have jp : j > 0 := by unfold j; omega
  have jj : k ≤ 3*j := kp
  have step : 2^(7*h)*f ≤ 2^(7*h) * (gapCut d)^j * n^(q+2*h+p) := by
    calc
      _ ≤ 2^(7+k+h+y+v+p)*(2^(7*h)*K) := by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ est
      _ ≤ _ := Nat.mul_le_mul_left _ count
      _ = 2^(263+3*k+3*h+y+v+3*p+14*(y-p)+18*v) *
          (2^w*d^(2*(y-p)+2*v)) * n^(q+2*h+p) := by
        rw [show (263 : ℕ) = 7+256 from rfl, show (16384 : ℕ) = 2^14 by decide, show (262144 : ℕ) = 2^18 by decide,
          show (4 : ℕ) = 2^2 by decide]
        simp only [pow_add,mul_pow,← pow_mul]
        ring
      _ ≤ 2^(263+3*k+3*h+y+v+3*p+14*(y-p)+18*v) *
          (2^(28*k+4*h)*d^(2*j)) * n^(q+2*h+p) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left (2^w)
          (Nat.pow_le_pow_right hd (show 2*(y-p)+2*v ≤ 2*(y+v-p) by omega))) bits))
      _ ≤ _ := by
        unfold gapCut
        rw [← mul_assoc _ (2^(28*k+4*h)), ← pow_add, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc (2^(7*h)), ← pow_add]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have net := Nat.le_of_mul_le_mul_left (show 2^(7*h)*f ≤ 2^(7*h)*((gapCut d)^j*n^(q+2*h+p)) by
    rw [← mul_assoc]; exact step) (by positivity)
  calc
    _ ≤ (gapCut d)^j*n^(q+2*h+p) := net
    _ = gapCut d * (gapCut d)^(j-1) * n^(q+2*h+p) := by rw [← pow_succ',Nat.sub_add_cancel jp]
    _ ≤ gapCut d*n^(j-1)*n^(q+2*h+p) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left room _))
    _ = _ := by rw [mul_assoc,← pow_add,show j-1+(q+2*h+p)=d-1 by unfold j; omega]

end UBound

namespace UBound
open Finset
variable {n d : ℕ}

lemma gapBig {d : ℕ} : 512*d*d ≤ gapCut d := by
  calc
    _ = 512*d^2 := by ring
    _ ≤ 2^800*d^2 := Nat.mul_le_mul_right _ (show (2:ℕ)^9 ≤ 2^800 from Nat.pow_le_pow_right (by decide) (by decide))

lemma gapZero {U : Fam n} (F B : Fam n) (Q H : Word n → Pool n) (P : Pool n)
    (hd : 0 < d) (hn : 0 < n) (f : B ⊆ F) (anti : Anti U d) (fu : F ⊆ U) (sz : F.card ≤ 8*B.card)
    (big : gapCut d*n^(d-1) < F.card)
    (v : ∀ i ∈ B, valid Q H P d i)
    (he : ∀ i ∈ B, (Q i).card + 2*(H i).card = d)
    (le : ∀ i ∈ B, ∀ j ∈ B, cost Q H i j ≤ d) :
    ∃ R : Pool n, ∃ h : ℕ, ∃ b : Word n,
      R.card + 2*h = d ∧ ∀ a ∈ U, dist a b (univ \ R) ≤ h := by
  have size : 64*d*d*n^(d-1) < B.card := by
    have mul : 8*(64*d*d*n^(d-1)) ≤ gapCut d*n^(d-1) := by
      rw [← mul_assoc,show 8*(64*d*d) = 512*d*d by ring]
      exact Nat.mul_le_mul_right _ (gapBig)
    omega
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < B.card by omega)
  have e (i : Word n) (hi : i ∈ B) (j : Word n) (hj : j ∈ B) :
      Q i = Q j ∧ (H i).card = (H j).card ∧ Same i j (joint Q H i j) := by
    have bd := le i hi j hj
    unfold UBound.cost at bd
    have si : Q i ⊆ Q i ∪ Q j := subset_union_left
    have sj : Q j ⊆ Q i ∪ Q j := subset_union_right
    have := card_le_card si
    have := card_le_card sj
    have := he i hi
    have := he j hj
    exact ⟨(eq_of_subset_of_card_le si (by omega)).trans
      (eq_of_subset_of_card_le sj (by omega)).symm,by omega,same_zero (by omega)⟩
  have hc' (i : Word n) (hi : i ∈ B) : (H i).card = (H c).card ∧ Disjoint (H i) (Q c) :=
    ⟨(e i hi c hc).2.1, (v i hi).2.1.mono_right (v c hc).1⟩
  have hs (i : Word n) (hi : i ∈ B) (j : Word n) (hj : j ∈ B) :
      Same i j (univ \ (Q c ∪ H i ∪ H j)) := by
    apply (e i hi j hj).2.2.mono
    intro x hx
    simp [joint,rareSet,(e i hi c hc).1,(e j hj c hc).1] at hx ⊢
    tauto
  obtain ⟨b,hb⟩ := ulam_extend_center U B (Q c) H hd hn (he c hc) hc' hs size (f.trans fu) anti
  exact ⟨Q c,(H c).card,b,he c hc,hb⟩
end UBound

namespace UBound
open Finset
variable {n d : ℕ}

lemma gapFrom {U : Fam n} (F L : Fam n) (a b : Word n) (Q H A B : Word n → Pool n) (P J : Pool n)
    (options : Fin n → Finset ℕ) (s : ℕ)
    (hd : 0 < d) (hn : 0 < n) (hs : s = scale3 d)
    (room : gapCut d ≤ n) (anti : Anti U d) (fu : F ⊆ U) (big : gapCut d*n^(d-1) < F.card)
    (sub : L ⊆ F) (fl : F.card ≤ 4*L.card)
    (hp : P.card ≤ 1024*d^2) (hj : J.card ≤ 4*d)
    (aj : rareSet Q H a ⊆ J) (bj : rareSet Q H b ⊆ J) (ag : Same a b (univ \ J))
    (osl : ∀ i ∈ L, ∑ x ∈ A i, (options x).card ≤ 262144*d^2)
    (opt : ∀ c ∈ L, ∀ x ∉ Q c ∪ H c, rk c (univ \ (Q c ∪ H c)) x ∈ options x)
    (thin : ∀ x, 1024*d * (F.filter fun i => x ∈ H i).card ≤ F.card)
    (val : ∀ c ∈ L, valid Q H P d c)
    (ta : ∀ i ∈ L, Tight Q H a i (A i)) (tb : ∀ i ∈ L, Tight Q H b i (B i))
    (mx : ∀ i ∈ L, ∀ j ∈ L, priority3 Q H d s i j ≤ priority3 Q H d s a b)
    (hits : ∀ i ∈ L, jointCost Q H a b + ((Q i).card + 2*(H i).card) ≤ (A i).card + (B i).card)
    (charge : ∀ c ∈ L,
      let l := length3 (A c) (B c) J (H c) (rareSet Q H c)
      let w := width3 J (rareSet Q H a) (rareSet Q H b)
      let k := deficit Q H d c
      (A c).card ≤ d ∧ (B c).card ≤ d ∧ (Q c).card + 2*(H c).card ≤ d ∧
        s*l ≤ s*k+k ∧ w+4*(s*l) ≤ 4*(s*k)+12*k+4*(H c).card) :
    ∃ R : Pool n, ∃ h : ℕ, ∃ t : Word n,
      R.card + 2*h = d ∧ ∀ i ∈ U, dist i t (univ \ R) ≤ h := by
  classical
  have sg : 4 ≤ s := (scale3_spec hd).1.trans hs.ge
  have ln := card_pos.mp (show 0 < L.card by omega)
  obtain ⟨k,D,dl,dn,ld,dk⟩ := pinNat L ln (deficit Q H d)
  have eq (i : Word n) (hi : i ∈ D) : (Q i).card + 2*(H i).card + k = d := by
    have := (charge i (dl hi)).2.2.1
    have e := dk i hi
    unfold UBound.deficit at e
    omega
  by_cases hk : k = 0
  · subst k
    norm_num at ld
    obtain ⟨c,hc⟩ := id dn
    have e := eq c hc
    have t : jointCost Q H a b ≤ d := by
      have := hits c (dl hc)
      have := (charge c (dl hc)).1
      have := (charge c (dl hc)).2.1
      omega
    have z (i : Word n) (hi : i ∈ D) (j : Word n) (hj : j ∈ D) : jointCost Q H i j ≤ d := by
      have m := mx i (dl hi) j (dl hj)
      unfold priority3 at m
      rw [dk i hi,dk j hj] at m
      have le : s*jointCost Q H i j ≤ s*jointCost Q H a b := by omega
      exact (Nat.le_of_mul_le_mul_left le (by omega)).trans t
    have val' := fun i (hi : i ∈ D) => val i (dl hi)
    have sz : F.card ≤ 8*D.card := by omega
    have eq' : ∀ i ∈ D, (Q i).card + 2*(H i).card = d := fun i hi => by simpa using eq i hi
    have bd := bridge F D Q H P hd dn (dl.trans sub) sz val' eq' z thin
    exact gapZero F D Q H P hd hn (dl.trans sub) anti fu sz big val' eq' bd
  obtain ⟨h,G,gd,gn,dg,gh⟩ := pinNat D dn (fun i => (H i).card)
  obtain ⟨y,I,ig,ine,gi,iy⟩ := pinNat G gn (fun i => (extras3 (A i) (B i) J (H i)).card)
  obtain ⟨v,M,mi,mn,im,mv⟩ := pinNat I ine (fun i => (visible (A i) (B i) (rareSet Q H i)).card)
  obtain ⟨p,K,km,kn,mk,kp⟩ := pinNat M mn
    (fun i => (smaller (A i) (B i) J (rareSet Q H i)).card)
  have ki := km.trans mi
  have kg := ki.trans ig
  have kd := kg.trans gd
  have kl := kd.trans dl
  let q := d - (2*h+k)
  obtain ⟨c,hc⟩ := id kn
  have qeq : q+2*h+k=d := by
    have := eq c (kd hc)
    have := gh c (kg hc)
    unfold q
    omega
  have vg (i : Word n) (hi : i ∈ K) : valid Q H P d i ∧ (Q i).card = q ∧ (H i).card = h := by
    have := eq i (kd hi)
    have := gh i (kg hi)
    exact ⟨val i (kl hi),by omega,gh i (kg hi)⟩
  have c1 := charge c (kl hc)
  dsimp only at c1
  unfold length3 at c1
  rw [dk c (kd hc),iy c (ki hc),mv c (km hc),gh c (kg hc)] at c1
  have c2 := c1.2.2.2
  have pl := small_half (A c) (B c) J (H c) (rareSet Q H c) subset_union_right
  unfold length3 at pl
  rw [iy c (ki hc),mv c (km hc),kp c hc] at pl
  have py : p ≤ y := by
    rw [← kp c hc,← iy c (ki hc)]
    exact card_le_card (smaller_sub subset_union_right)
  have up := (short_length sg c2.1 pl).1
  have count := ulam_gap_encoding K a b A B Q H J P options hd hn kn qeq (p := p) (by omega) hj hp aj bj ag
    (fun i hi => ta i (kl hi)) (fun i hi => tb i (kl hi))
    (fun i hi => ⟨(charge i (kl hi)).1,(charge i (kl hi)).2.1⟩) vg
    (y := y) (v := v) (fun i hi => ⟨iy i (ki hi),mv i (km hi),kp i hi⟩)
    (fun i hi => osl i (kl hi)) (fun i hi => opt i (kl hi))
  exact (big.not_ge (gapSmall hd room (by omega) qeq hs c2.1 pl py c2.2 fl ld dg gi im mk count)).elim

end UBound

namespace UBound
open Finset
variable {n d s : ℕ} {Q H : Word n → Pool n} {a b c : Word n} {W A B P : Pool n}

lemma gapRow (hs : 4 ≤ s)
    (va : valid Q H P d a) (vb : valid Q H P d b) (vc : valid Q H P d c)
    (ha : Tight Q H a c A) (hb : Tight Q H b c B)
    (sub : W ⊆ joint Q H a b) (eq : dist a b W = dist a b (joint Q H a b))
    (lim : W.card ≤ 2*dist a b (joint Q H a b))
    (au : jointCost Q H a c ≤ d) (bu : jointCost Q H b c ≤ d)
    (dis : Disjoint (H c) (coverSet Q H a b ∪ W))
    (ma : priority3 Q H d s a c ≤ priority3 Q H d s a b)
    (mb : priority3 Q H d s b c ≤ priority3 Q H d s a b) :
    let J := coverSet Q H a b ∪ W
    let l := length3 A B J (H c) (rareSet Q H c)
    let w := width3 J (rareSet Q H a) (rareSet Q H b)
    let k := deficit Q H d c
    jointCost Q H a b + ((Q c).card+2*(H c).card) ≤ A.card+B.card ∧
    A.card ≤ d ∧ B.card ≤ d ∧ (Q c).card + 2*(H c).card ≤ d ∧
      s*l ≤ s*k+k ∧ w+4*(s*l) ≤ 4*(s*k)+12*k+4*(H c).card := by
  intro J l w k
  have spanH (i : Word n) (ac : rareSet Q H i ⊆ J) (vi : valid Q H P d i)
      (D : Pool n) (te : Tight Q H i c D) :
      (H i).card + ((Q c).card+(H c).card) ≤ D.card := by
    have si : H i ⊆ J := Subset.trans subset_union_right ac
    have sep : Disjoint (H i) (rareSet Q H c) := disjoint_union_right.mpr
      ⟨vi.2.1.mono_right vc.1,dis.symm.mono_left si⟩
    have inc : H i ∪ rareSet Q H c ⊆ D :=
      Subset.trans (union_subset_union subset_union_right Subset.rfl) te.1
    have sz := card_le_card inc
    rw [card_union_of_disjoint sep,vc.size] at sz
    exact sz
  have al := spanH a (Subset.trans subset_union_left subset_union_left) va A ha
  have bl := spanH b (Subset.trans subset_union_right subset_union_left) vb B hb
  rw [← ha.2.2] at au
  rw [← hb.2.2] at bu
  have inc : rareSet Q H c ⊆ A ∩ B :=
    subset_inter (Subset.trans subset_union_right ha.1) (Subset.trans subset_union_right hb.1)
  change Disjoint (H c) J at dis
  have sz := size_hit dis (show H c ⊆ rareSet Q H c from subset_union_right) inc
  rw [vc.size] at sz
  have hit : jointCost Q H a b ≤ ((A ∪ B) ∩ J).card := hit_joint sub eq ha hb
  have hits : jointCost Q H a b + ((Q c).card + 2*(H c).card) + l ≤ A.card+B.card := by
    unfold l
    omega
  have span : w + 2*(rareSet Q H a).card + 2*(rareSet Q H b).card ≤ 4*jointCost Q H a b := by
    have one : rareSet Q H a ⊆ coverSet Q H a b := subset_union_left
    have two : rareSet Q H b ⊆ coverSet Q H a b := subset_union_right
    have := card_le_card one
    have := card_le_card two
    have := card_union_le (coverSet Q H a b) W
    unfold w width3 jointCost J
    rw [card_sdiff_of_subset (one.trans subset_union_left),
      card_sdiff_of_subset (two.trans subset_union_left)]
    omega
  have first (i : Word n) (vi : valid Q H P d i) :
      d ≤ (rareSet Q H i).card + deficit Q H d i + (H i).card := by
    rw [vi.size]
    unfold UBound.deficit
    omega
  unfold priority3 at ma mb
  rw [← ha.2.2] at ma
  rw [← hb.2.2] at mb
  refine ⟨by omega,au,bu,?_⟩
  exact weighted_budget (i := deficit Q H d a) (j := deficit Q H d b)
    hs au bu (Nat.sub_le _ _) (Nat.sub_le _ _) ma mb hits (first a va) (first b vb) al bl span

end UBound

namespace UBound
open Finset
variable {n d t : ℕ}

lemma gapContext (U G : Fam n) (R : Pool n) (z : Word n)
    (ht : t^6 ≤ d) (hd : 2^128 ≤ d)
    (room : 2^1024*d^2 < n) (nh : n ≤ 2^601*d^3) (big : n^d ≤ 4*G.card)
    (sz : R.card ≤ d) (lo : d ≤ R.card+t)
    (close : ∀ i ∈ G, dist i z (univ \ R) ≤ t) (anti : Anti U d) (gu : G ⊆ U) :
    ∃ D : Pool n, ∃ h : ℕ, ∃ r : Word n,
      D.card + 2*h = d ∧ ∀ i ∈ U, dist i r (univ \ D) ≤ h := by
  classical
  have dn : 128 ≤ d := (Nat.lt_two_pow_self (n := 128)).le.trans hd
  have dp : 0 < d := by omega
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) room
  have lg : 4*gapCut d < n := by
    apply lt_of_le_of_lt _ room
    unfold gapCut
    rw [← mul_assoc,show 4*2^800 = (2:ℕ)^802 by rw [show (4:ℕ) = 2^2 by decide,← pow_add]]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by decide))
  have lower : gapCut d*n^(d-1) < G.card := by
    have h : 4*(gapCut d*n^(d-1)) < 4*G.card := by
      calc
        _ = (4*gapCut d)*n^(d-1) := (mul_assoc _ _ _).symm
        _ < n*n^(d-1) := Nat.mul_lt_mul_of_pos_right lg (by positivity)
        _ = n^d := by rw [← pow_succ', Nat.sub_add_cancel dp]
        _ ≤ _ := big
    omega
  let m := Nat.sqrt d
  let s := scale3 d
  have sg : 4 ≤ s := (scale3_spec dp).1
  have mp : 0 < m := Nat.sqrt_pos.mpr dp
  have tm : t ≤ m := by
    apply Nat.le_sqrt'.mpr
    by_cases hz : t = 0
    · simp [hz]
    exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hz) (by decide : 2 ≤ 6)).trans ht
  have hf := card_pos.mp (show 0 < G.card by omega)
  have ig : Anti G d := fun i hi j hj => anti i (gu hi) j (gu hj)
  have good := ulam_gap_alignment G R z (m := m) ht rfl hd room nh big sz lo close ig
  obtain ⟨Q,H,P,O,hp,val,thin,opt,freq,nice⟩ := gapChoice G R hf dp mp good
  have cap (x : Fin n) : (O x).card ≤ 32768*d*m := by
    apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr hf)
    rw [mul_comm G.card (32768*d*m)]
    exact (freq x).trans (Nat.mul_le_mul_left _ (card_filter_le _ _))
  let B := G.filter fun i => m ≤ (R.filter fun x => rk i (univ \ R) x ∈ O x).card
  let M := G \ B
  have few : d*B.card ≤ G.card := gapCount G R z O ht rfl hd room nh big sz lo close cap
  have mg : M ⊆ G := sdiff_subset
  have gm : 2*G.card ≤ 3*M.card := by
    have := (Nat.mul_le_mul_right B.card dn).trans few
    have eq : M.card + B.card = G.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    omega
  have mn := card_pos.mp (show 0 < M.card by omega)
  have small (i : Word n) (hi : i ∈ M) : (R \ rareSet Q H i).card ≤ m := by
    have sub : R \ rareSet Q H i ⊆ R.filter fun x => rk i (univ \ R) x ∈ O x := by
      intro x hx
      obtain ⟨xr,xh⟩ := mem_sdiff.mp hx
      exact mem_filter.mpr ⟨xr,opt i (mg hi) x xh _ (by simp [Nat.dist])⟩
    exact (card_le_card sub).trans (lt_of_not_ge fun h =>
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mg hi,h⟩)).le
  have rank (i : Word n) (hi : i ∈ M) (x : Fin n) (hx : x ∉ rareSet Q H i) :
      rk i (univ \ rareSet Q H i) x ∈ O x :=
    opt i (mg hi) x hx _ (gapShift i _ R x
      (gapMissing _ R _ Subset.rfl (val i (mg hi)).2.2 (by omega) (small i hi))
      ((small i hi).trans (by omega)))
  obtain ⟨⟨a,b⟩,hab,mx⟩ := (M ×ˢ M).exists_max_image
    (fun p => priority3 Q H d s p.1 p.2) (mn.product mn)
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  have max2 (i : Word n) (hi : i ∈ M) (j : Word n) (hj : j ∈ M) :
      priority3 Q H d s i j ≤ priority3 Q H d s a b := mx (i,j) (mem_product.mpr ⟨hi,hj⟩)
  obtain ⟨W,ws,wl,we,ag⟩ := ulam_distance_witness (le_refl (dist a b (joint Q H a b)))
  let J := coverSet Q H a b ∪ W
  have hj : J.card ≤ 4*d := by
    have := (dist_mono a b (subset_univ (joint Q H a b))).trans (dist_of_lcs (ig a (mg ha) b (mg hb)))
    have ax : (rareSet Q H a).card ≤ d := (val a (mg ha)).2.2
    have bx : (rareSet Q H b).card ≤ d := (val b (mg hb)).2.2
    have := card_union_le (rareSet Q H a) (rareSet Q H b)
    have := card_union_le (rareSet Q H a ∪ rareSet Q H b) W
    unfold J coverSet
    omega
  have aj : rareSet Q H a ⊆ J := Subset.trans subset_union_left subset_union_left
  have bj : rareSet Q H b ⊆ J := Subset.trans subset_union_right subset_union_left
  have same : Same a b (univ \ J) := ag.mono (by
    intro x hx
    obtain ⟨xu,out⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨xu,fun h => out (mem_union_left _ h)⟩,
      fun h => out (mem_union_right _ h)⟩)
  obtain ⟨L,lm,gl,ok⟩ := gapSelect G M a b Q H J dp gm hj (nice a (mg ha)) (nice b (mg hb)) thin mg
  have lf := lm.trans mg
  choose A ta using fun c : Word n => tight_exists Q H a c
  choose C tc using fun c : Word n => tight_exists Q H b c
  have osl (i : Word n) (hi : i ∈ L) : ∑ x ∈ A i, (O x).card ≤ 262144*d^2 := by
    have al : (A i).card ≤ d := (ta i).2.2.le.trans (ok i hi).2.1
    have sub : rareSet Q H i ⊆ A i := Subset.trans subset_union_right (ta i).1
    have sr := gapMissing (A i) R _ sub al (show d ≤ R.card+m by omega) (small i (lm hi))
    exact gapSum G B R (A i) O Q H hf mp (Nat.sqrt_le d) al sr few small freq
  have charge := fun (i : Word n) (hi : i ∈ L) =>
    gapRow sg (val a (mg ha)) (val b (mg hb)) (val i (lf hi)) (ta i) (tc i) ws we wl
      (ok i hi).2.1 (ok i hi).2.2 (ok i hi).1 (max2 a ha i (lm hi)) (max2 b hb i (lm hi))
  exact gapFrom G L a b Q H A C P J O s dp hn rfl (by omega) anti gu lower lf gl hp hj aj bj
    same osl (fun i hi => rank i (lm hi)) thin (fun i hi => val i (lf hi))
    (fun i _ => ta i) (fun i _ => tc i) (fun i hi j hj => max2 i (lm hi) j (lm hj))
    (fun i hi => (charge i hi).1) (fun i hi => (charge i hi).2)

end UBound

namespace UBound
open Finset
variable {n d : ℕ}

lemma gapTarget (F : Fam n) (anti : Anti F d) (big : n.descFactorial d ≤ F.card)
    (room : 2^1024*d^2 < n)
    (conc : 0 < d → ∃ (Q : Pool n) (b : Word n) (t : ℕ) (G : Fam n),
        t^6 ≤ d ∧ Q.card ≤ d ∧ d ≤ Q.card+t ∧ G ⊆ F ∧ F.card ≤ 2*G.card ∧
        ∀ a ∈ G, dist a b (univ \ Q) ≤ t) :
    ∃ Q : Pool n, ∃ b : Word n, Q.card = d ∧ F = cylinder b Q := by
  by_cases high : 2^601*d^3 < n
  · apply at_target3 F anti big
    rw [cubeCut,← mul_assoc,← pow_succ']
    exact high
  have nh := le_of_not_gt high
  have hd : 2^128 ≤ d := by
    have e : 2^601 * 2^128 * d^2 < 2^601 * d * d^2 := by
      rw [← pow_add,mul_assoc (2^601) d,← pow_succ' d 2]
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (show 601+128 ≤ 1024 by decide))).trans_lt
        (room.trans_le nh)
    exact (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right e)).le
  have dp : 0 < d := (pow_pos (by decide : 0 < (2:ℕ)) 128).trans_le hd
  have small : 4*d^2 < n :=
    (Nat.mul_le_mul_right _ (show 4 ≤ (2:ℕ)^1024 from Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (show 2 ≤ 1024 by decide))).trans_lt room
  obtain ⟨R,z,t,G,ht,sz,lo,gf,gs,close⟩ := conc dp
  have gg : n^d ≤ 4*G.card := by
    have := desc_lower small
    omega
  obtain ⟨Q,h,b,eq,hf⟩ := gapContext F G R z ht hd room nh gg sz lo close anti gf
  have hz : h = 0 := by
    by_contra bad
    exact (not_lt_of_ge big) (ulam_lifted_ball_strict F b Q (h := h) (by omega) eq small hf)
  have hq : Q.card = d := by omega
  refine ⟨Q,b,hq,eq_of_subset_of_card_le ?_ ?_⟩
  · intro a ha
    exact mem_cylinder.mpr (same_zero (Nat.eq_zero_of_le_zero (hz ▸ hf a ha)))
  · rw [card_cylinder,hq]
    exact big

end UBound

open Finset UBound

theorem ulam_quadratic_anticode :
    ∃ C : ℕ, 0 < C ∧ ∀ (n d : ℕ), 1 ≤ n → d ≤ n → C*d^2 < n →
    let ok := fun F : Finset (Equiv.Perm (Fin n)) =>
      ∀ π ∈ F, ∀ σ ∈ F, n - d ≤ ulam_lcs n π σ
    IsGreatest {s : ℕ | ∃ F : Finset (Equiv.Perm (Fin n)), ok F ∧ F.card = s}
      (n.descFactorial d) ∧
    (d + 2 < n → ∀ F : Finset (Equiv.Perm (Fin n)), ok F →
      F.card = n.descFactorial d →
      ∃ (A : Finset (Fin n)) (τ : Equiv.Perm (Fin n)), A.card = n - d ∧
        ∀ π : Equiv.Perm (Fin n), π ∈ F ↔
          ∀ x ∈ A, ∀ y ∈ A, (π.symm x < π.symm y ↔ τ.symm x < τ.symm y)) := by
  classical
  obtain ⟨C,hc,conc⟩ := ulam_quadratic_concentration
  refine ⟨max C (2^1024),hc.trans_le (le_max_left _ _),?_⟩
  intro n d hn hd room
  have rn := (Nat.mul_le_mul_right (d^2) (le_max_right _ _)).trans_lt room
  have cn := (Nat.mul_le_mul_right (d^2) (le_max_left _ _)).trans_lt room
  have target (F : Fam n) (hf : Anti F d) (big : n.descFactorial d ≤ F.card) :=
    gapTarget F hf big rn (fun dp => conc n d F dp hd cn hf big)
  obtain ⟨Q,_,hq⟩ := Finset.exists_subset_card_eq
    (show d ≤ (univ : Pool n).card by simpa using hd)
  let b : Word n := Equiv.refl _
  have size : (cylinder b Q).card = n.descFactorial d := by rw [card_cylinder,hq]
  refine ⟨⟨⟨cylinder b Q,anti_cylinder b Q hq,size⟩,?_⟩,?_⟩
  · rintro s ⟨F,hf,rfl⟩
    by_contra! bad
    obtain ⟨D,a,e,r⟩ := target F hf bad.le
    rw [r, card_cylinder, e] at bad
    exact (lt_irrefl _) bad
  · intro _ F hf eq
    obtain ⟨D,a,e,r⟩ := target F hf eq.ge
    refine ⟨univ \ D,a,?_,?_⟩
    · rw [card_sdiff_of_subset (subset_univ D), card_univ, Fintype.card_fin, e]
    intro π
    rw [r]
    exact mem_cylinder
