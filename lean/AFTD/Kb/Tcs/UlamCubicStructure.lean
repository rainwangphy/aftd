import AFTD.Prelude
import AFTD.Kb.Tcs.UlamWeightedPairCharge
import AFTD.Kb.Tcs.UlamSmallDeletionEncoding
import AFTD.Kb.Tcs.UlamExtendCenter
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamRarePositionCharge
import AFTD.Kb.Tcs.UlamMergeOrders

/-!
# ulam_cubic_structure

Topic: combinatorics   Node: a7788be66ed9

Provenance: helper lemma. IN-3659, OP-4544. Conjecture 1 of arXiv:2403.02276. Theorems 1.1 and 1.2 and §6 of arXiv:2612.40620 give an exponential sufficient threshold and ask to improve it. Containment lemma for ulam_cubic_anticode. Compare ulam_polynomial_structure. The two thresholds are complementary, with a lower exponent but higher constant here.

For d≥1, n≥2^600 d³ and F a family of permutations on n labels of pairwise longest common subsequence length at least n−d, if |F|>2^600 d³ n^(d−1), there are a free set R, a natural h and a reference permutation b with |R|+2h=d such that every member of F has distance at most h from b on the complement of R.
-/

namespace UBound

def cubeCut (d : ℕ) := 2^600 * d^3
def scale3 (d : ℕ) := Nat.log 2 d / 4 + 4
lemma scale3_spec {d : ℕ} (hd : 0 < d) :
    4 ≤ scale3 d ∧ d ≤ 2^(4*scale3 d) ∧ 2^(4*scale3 d) ≤ 2^16*d := by
  unfold scale3
  refine ⟨by omega,(Nat.lt_pow_of_log_lt (by decide : 1 < 2) (by omega)).le,?_⟩
  calc
    _ ≤ 2^(16+Nat.log 2 d) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hd.ne')

lemma bit_comparison {d k h s l p w : ℕ} (hd : 0 < d)
    (slow : d ≤ 2^(4*s)) (shigh : 2^(4*s) ≤ 2^16*d)
    (cap : s*l ≤ s*k+k) (pl : 2*p ≤ l) (pk : p ≤ k)
    (width : w+4*(s*l) ≤ 4*(s*k)+12*k+4*h) :
    2^w * d^(3*(l-p)) ≤ 2^(28*k+4*h) * d^(3*(k-p)) := by
  by_cases e : l ≤ k
  · have m : w ≤ (12*k+4*h)+(4*s)*(k-l) := by
      rw [Nat.mul_sub,mul_assoc,mul_assoc]
      omega
    calc
      _ ≤ 2^((12*k+4*h)+(4*s)*(k-l)) * d^(3*(l-p)) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) m)
      _ = 2^(12*k+4*h) * (2^(4*s))^(k-l) * d^(3*(l-p)) := by rw [pow_add, pow_mul 2 (4*s)]
      _ ≤ 2^(12*k+4*h) * (2^16*d)^(k-l) * d^(3*(l-p)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left shigh _))
      _ = 2^(12*k+4*h+16*(k-l)) * d^(k-l+3*(l-p)) := by
        rw [mul_pow, pow_add 2 (12*k+4*h), pow_add d, pow_mul 2 16]
        ring
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.pow_le_pow_right hd (by omega))
  have we : w ≤ 12*k+4*h := by
    have := Nat.mul_le_mul_left s (Nat.le_of_not_ge e)
    omega
  have lmt : s*(l-k) ≤ k := by rw [Nat.mul_sub]; omega
  have exp : (4*s)*(3*(l-k)) ≤ 12*k := by
    rw [show (4*s)*(3*(l-k)) = 12*(s*(l-k)) by ring]
    omega
  calc
    _ = 2^w * (d^(3*(l-k)) * d^(3*(k-p))) := by rw [← pow_add, show 3*(l-k)+3*(k-p) = 3*(l-p) by omega]
    _ ≤ 2^w * ((2^(4*s))^(3*(l-k)) * d^(3*(k-p))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left slow _))
    _ = 2^(w+(4*s)*(3*(l-k))) * d^(3*(k-p)) := by rw [← pow_mul,← mul_assoc,← pow_add]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

lemma small3 {d n q h k s y v p w f L B G I J K : ℕ}
    (hd : 0 < d) (room : cubeCut d ≤ n) (hk : 0 < k) (eq : q+2*h+k=d)
    (hs : s = scale3 d) (cap : s*(y+v) ≤ s*k+k) (pl : 2*p ≤ y+v) (py : p ≤ y)
    (width : w+4*(s*(y+v)) ≤ 4*(s*k)+12*k+4*h)
    (fl : f ≤ 4*L) (lb : L ≤ 2^(k+1)*B) (bg : B ≤ 2^(h+1)*G)
    (gi : G ≤ 2^(y+1)*I) (ij : I ≤ 2^(v+1)*J) (jk : J ≤ 2^(p+1)*K)
    (count : 2^(7*h) * K ≤ 2^256*n^h * (n^p * (2^(w+2*p) * (16384*d^2)^(y-p) *
      (4^(h+k) * ((16384*d^3)^v * n^(q+h)))))) :
    f ≤ cubeCut d*n^(d-1) := by
  obtain ⟨low,sm,big⟩ := scale3_spec hd
  rw [← hs] at low sm big
  obtain ⟨up,kp⟩ := short_length low cap pl
  have pk : p ≤ k := by omega
  have bits := bit_comparison hd sm big cap pl pk width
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
  have step : 2^(7*h)*f ≤ 2^(7*h) * (cubeCut d)^j * n^(q+2*h+p) := by
    calc
      _ ≤ 2^(7+k+h+y+v+p)*(2^(7*h)*K) := by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ est
      _ ≤ _ := Nat.mul_le_mul_left _ count
      _ = 2^(263+3*k+3*h+y+v+3*p+14*(y-p)+14*v) *
          (2^w*d^(2*(y-p)+3*v)) * n^(q+2*h+p) := by
        rw [show (263 : ℕ) = 7+256 from rfl, show (16384 : ℕ) = 2^14 by decide,
          show (4 : ℕ) = 2^2 by decide]
        simp only [pow_add,mul_pow,← pow_mul]
        ring
      _ ≤ 2^(263+3*k+3*h+y+v+3*p+14*(y-p)+14*v) *
          (2^(28*k+4*h)*d^(3*j)) * n^(q+2*h+p) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left (2^w)
          (Nat.pow_le_pow_right hd (show 2*(y-p)+3*v ≤ 3*(y+v-p) by omega))) bits))
      _ ≤ _ := by
        unfold cubeCut
        rw [← mul_assoc _ (2^(28*k+4*h)), ← pow_add, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc (2^(7*h)), ← pow_add]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have net := Nat.le_of_mul_le_mul_left (show 2^(7*h)*f ≤ 2^(7*h)*((cubeCut d)^j*n^(q+2*h+p)) by
    rw [← mul_assoc]; exact step) (by positivity)
  calc
    _ ≤ (cubeCut d)^j*n^(q+2*h+p) := net
    _ = cubeCut d * (cubeCut d)^(j-1) * n^(q+2*h+p) := by rw [← pow_succ',Nat.sub_add_cancel jp]
    _ ≤ cubeCut d*n^(j-1)*n^(q+2*h+p) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left room _))
    _ = _ := by rw [mul_assoc,← pow_add,show j-1+(q+2*h+p)=d-1 by unfold j; omega]

end UBound

namespace UBound
open Finset
variable {n d : ℕ}

lemma cubeBig {d : ℕ} (hd : 0 < d) : 512*d*d ≤ cubeCut d := by
  calc
    _ = 512*d^2 := by ring
    _ ≤ 2^600*d^3 := Nat.mul_le_mul (show (2:ℕ)^9 ≤ 2^600 from Nat.pow_le_pow_right (by decide) (by decide)) (Nat.pow_le_pow_right hd (by decide))

lemma zero3 (F B : Fam n) (Q H : Word n → Pool n) (P : Pool n)
    (hd : 0 < d) (hn : 0 < n) (f : B ⊆ F) (anti : Anti F d) (sz : F.card ≤ 8*B.card)
    (big : cubeCut d*n^(d-1) < F.card)
    (v : ∀ i ∈ B, valid Q H P d i)
    (he : ∀ i ∈ B, (Q i).card + 2*(H i).card = d)
    (le : ∀ i ∈ B, ∀ j ∈ B, cost Q H i j ≤ d) :
    ∃ R : Pool n, ∃ h : ℕ, ∃ b : Word n,
      R.card + 2*h = d ∧ ∀ a ∈ F, dist a b (univ \ R) ≤ h := by
  have size : 64*d*d*n^(d-1) < B.card := by
    have mul : 8*(64*d*d*n^(d-1)) ≤ cubeCut d*n^(d-1) := by
      rw [← mul_assoc,show 8*(64*d*d) = 512*d*d by ring]
      exact Nat.mul_le_mul_right _ (cubeBig hd)
    omega
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < B.card by omega)
  have e (i : Word n) (hi : i ∈ B) (j : Word n) (hj : j ∈ B) :
      Q i = Q j ∧ (H i).card = (H j).card ∧ Same i j (joint Q H i j) := by
    have bd := le i hi j hj
    unfold cost at bd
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
  obtain ⟨b,hb⟩ := ulam_extend_center F B (Q c) H hd hn (he c hc) hc' hs size f anti
  exact ⟨Q c,(H c).card,b,he c hc,hb⟩
end UBound

namespace UBound
open Finset
variable {n d : ℕ}

lemma from3 (F L : Fam n) (a b : Word n) (Q H A B : Word n → Pool n) (P J : Pool n)
    (options : Fin n → Finset ℕ) (s : ℕ)
    (hd : 0 < d) (hn : 0 < n) (hs : s = scale3 d)
    (room : cubeCut d ≤ n) (anti : Anti F d) (big : cubeCut d*n^(d-1) < F.card)
    (sub : L ⊆ F) (fl : F.card ≤ 4*L.card)
    (hp : P.card ≤ 1024*d^2) (hj : J.card ≤ 4*d)
    (aj : rareSet Q H a ⊆ J) (bj : rareSet Q H b ⊆ J) (ag : Same a b (univ \ J))
    (osl : ∀ x, (options x).card ≤ 4096*d^2)
    (opt : ∀ c ∈ L, ∀ x ∉ Q c ∪ H c, pos c x ∈ options x)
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
      R.card + 2*h = d ∧ ∀ i ∈ F, dist i t (univ \ R) ≤ h := by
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
    exact zero3 F D Q H P hd hn (dl.trans sub) anti sz big val' eq' bd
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
  have count := ulam_small_deletion_encoding K a b A B Q H J P options hd hn kn qeq (p := p) (by omega) hj hp aj bj ag
    (fun i hi => ta i (kl hi)) (fun i hi => tb i (kl hi))
    (fun i hi => ⟨(charge i (kl hi)).1,(charge i (kl hi)).2.1⟩) vg
    (y := y) (v := v) (fun i hi => ⟨iy i (ki hi),mv i (km hi),kp i hi⟩)
    osl (fun i hi => opt i (kl hi))
  exact (big.not_ge (small3 hd room (by omega) qeq hs c2.1 pl py c2.2 fl ld dg gi im mk count)).elim

end UBound

namespace UBound
open Finset
variable {n d : ℕ}

end UBound

open Finset UBound

theorem ulam_cubic_structure {n d : ℕ} (F : Fam n) (hd : 0 < d) (room : 2^600*d^3 ≤ n) (anti : Anti F d)
    (big : 2^600*d^3 * n^(d-1) < F.card) :
    ∃ R : Pool n, ∃ h : ℕ, ∃ t : Word n,
      R.card + 2*h = d ∧ ∀ i ∈ F, UBound.dist i t (univ \ R) ≤ h := by
  classical
  change cubeCut d ≤ n at room
  change cubeCut d * n^(d-1) < F.card at big
  let s := scale3 d
  have sg : 4 ≤ s := (scale3_spec hd).1
  have hn : 0 < n := lt_of_lt_of_le (by unfold cubeCut; positivity) room
  have hf := card_pos.mp (show 0 < F.card by omega)
  obtain ⟨Q,H,P,options,G,ml,val,osl,opt,sub,ne,thin,select⟩ := popular_thin F hd hf anti
  obtain ⟨⟨a,b⟩,hab,mx⟩ := (G ×ˢ G).exists_max_image
    (fun z => priority3 Q H d s z.1 z.2) (ne.product ne)
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  have max2 (i : Word n) (hi : i ∈ G) (j : Word n) (hj : j ∈ G) :
      priority3 Q H d s i j ≤ priority3 Q H d s a b := mx (i,j) (mem_product.mpr ⟨hi,hj⟩)
  have le (i : Word n) (hi : i ∈ G) (j : Word n) (hj : j ∈ G) : UBound.dist i j univ ≤ d :=
    dist_of_lcs (anti i (sub hi) j (sub hj))
  have basele := (dist_mono a b (subset_univ (joint Q H a b))).trans (le a ha b hb)
  obtain ⟨W,ws,wl,we,ag⟩ := ulam_distance_witness (le_refl (UBound.dist a b (joint Q H a b)))
  have small := wl.trans (Nat.mul_le_mul_left _ basele)
  obtain ⟨L,lg,fl,good⟩ := select a ha b hb W small
  let J := coverSet Q H a b ∪ W
  have hj : J.card ≤ 4*d := by
    have ax : (rareSet Q H a).card ≤ d := (val a ha).2.2
    have bx : (rareSet Q H b).card ≤ d := (val b hb).2.2
    have := card_union_le (rareSet Q H a) (rareSet Q H b)
    have := card_union_le (rareSet Q H a ∪ rareSet Q H b) W
    unfold J coverSet
    omega
  have aj : rareSet Q H a ⊆ J := Subset.trans subset_union_left subset_union_left
  have bj : rareSet Q H b ⊆ J := Subset.trans subset_union_right subset_union_left
  have same : Same a b (univ \ J) := ag.mono (by
    intro x hx
    simp [J,joint,coverSet] at hx ⊢
    tauto)
  choose A ta using fun c : Word n => tight_exists Q H a c
  choose B tb using fun c : Word n => tight_exists Q H b c
  have hit (i : Word n) (hi : i ∈ L) :
      jointCost Q H a b + ((Q i).card + 2*(H i).card) ≤ (A i).card+(B i).card := by
    obtain ⟨miss,ac,bc⟩ := good i hi
    have vi : valid Q H P d i := val i (lg hi)
    have da : Disjoint (H i) (rareSet Q H a) :=
      disjoint_union_right.mpr ⟨vi.2.1.mono_right (val a ha).1,ac.1.symm⟩
    have db : Disjoint (H i) (rareSet Q H b) :=
      disjoint_union_right.mpr ⟨vi.2.1.mono_right (val b hb).1,bc.1.symm⟩
    have dis : Disjoint (H i) J := disjoint_union_right.mpr
      ⟨disjoint_union_right.mpr ⟨da,db⟩,miss⟩
    have inc : rareSet Q H i ⊆ A i ∩ B i :=
      subset_inter (Subset.trans subset_union_right (ta i).1) (Subset.trans subset_union_right (tb i).1)
    have size := size_hit dis (show H i ⊆ rareSet Q H i from subset_union_right) inc
    rw [vi.size] at size
    have low : jointCost Q H a b ≤ ((A i ∪ B i) ∩ J).card := hit_joint ws we (ta i) (tb i)
    omega
  refine from3 F L a b Q H A B P J options s hd hn rfl room anti big (lg.trans sub) fl ml hj aj bj
    same osl (fun i hi => opt i (lg hi)) thin (fun i hi => val i (lg hi))
    (fun i _ => ta i) (fun i _ => tb i)
    (fun i hi j hj => max2 i (lg hi) j (lg hj)) hit ?_
  intro c hc
  obtain ⟨miss,ac,bc⟩ := good c hc
  exact ulam_weighted_pair_charge (Q := Q) (H := H) (P := P) sg (val a ha) (val b hb) (val c (lg hc))
    (ta c) (tb c) (le a ha c (lg hc)) (le b hb c (lg hc)) ws we wl ac bc miss
    (max2 a ha c (lg hc)) (max2 b hb c (lg hc))
