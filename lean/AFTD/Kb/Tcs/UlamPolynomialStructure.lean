import AFTD.Prelude
import AFTD.Kb.Tcs.UlamPositiveDeficitBound
import AFTD.Kb.Tcs.UlamExtendCenter
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamRarePositionCharge
import AFTD.Kb.Tcs.UlamPartialWordCount
import AFTD.Kb.Tcs.UlamMergeOrders

/-!
# ulam_polynomial_structure

Topic: combinatorics   Node: 03cda6169713

Provenance: helper lemma. IN-3659, OP-4544. Conjecture 1 in arXiv:2403.02276. Theorems 1.1 and 1.2 and §6 of arXiv:2612.40620 give an exponential sufficient threshold and ask to lower it. Helper for ulam_polynomial_anticode. Structural containment step in the polynomial threshold proof. The exponential bound of arXiv:2612.40620 Theorem 1.1 also treats uniqueness of the maximal extension. Here only containment is asserted.

Let d≥1 and n≥2^49 d^6. If F is a family of permutations on n symbols of pairwise longest common subsequence length at least n−d, and |F|>2^49 d^6 n^(d−1), there exist a set R of free labels, a natural h and a permutation b with |R|+2h=d such that every member of F has distance at most h from b after restriction to the complement of R.
-/

namespace UBound
open Finset

def threshold (d : ℕ) := 2^49*d^6

lemma threshold_eq (d : ℕ) : threshold d = 32 * (4*(base d)^2) := by
  unfold threshold base
  ring

lemma threshold_big {d : ℕ} (hd : 0 < d) : 512*d*d ≤ threshold d := by
  calc
    _ = 512*d^2 := by ring
    _ ≤ 2^49*d^6 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hd (by decide))

lemma positive_small {d n q h k p t f l b g : ℕ} (hd : 0 < d) (hn : threshold d ≤ n)
    (hk : 0 < k) (eq : q + 2*h + k = d) (ht : t + 2*p ≤ 2*k) (ph : 2*p ≤ t)
    (fl : f ≤ 4*l) (lb : l ≤ 2^(k+1)*b) (bg : b ≤ 2^(h+1)*g)
    (gs : 2^h*g ≤ 2*(base d)^t*n^(q+2*h+p)) :
    f ≤ threshold d*n^(d-1) := by
  let m := k-p
  have m1 : 0 < m := by unfold m; omega
  have km : k ≤ 2*m := by unfold m; omega
  have tm : t ≤ 2*m := by unfold m; omega
  have pb : 0 < base d := by unfold base; positivity
  have rough : f ≤ 32 * (2^k * (base d)^t) * n^(q+2*h+p) := by
    calc
      _ ≤ 4 * (2^(k+1) * (2^(h+1)*g)) :=
        fl.trans (Nat.mul_le_mul_left _ (lb.trans (Nat.mul_le_mul_left _ bg)))
      _ = 16*2^k*(2^h*g) := by rw [pow_succ 2 k,pow_succ 2 h]; ring
      _ ≤ 16*2^k*(2*(base d)^t*n^(q+2*h+p)) := Nat.mul_le_mul_left _ gs
      _ = _ := by ring
  have fac : 2^k * (base d)^t ≤ (4*(base d)^2)^m := by
    calc
      _ ≤ 2^(2*m) * (base d)^(2*m) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) km) (Nat.pow_le_pow_right pb tm)
      _ = _ := by rw [pow_mul,pow_mul,mul_pow]; norm_num
  have lim : 4*(base d)^2 ≤ n := by rw [threshold_eq] at hn; omega
  calc
    _ ≤ 32 * (4*(base d)^2)^m * n^(q+2*h+p) :=
      rough.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ fac))
    _ = threshold d * (4*(base d)^2)^(m-1) * n^(q+2*h+p) := by
      rw [threshold_eq,mul_assoc 32 (4*(base d)^2), ← pow_succ', Nat.sub_add_cancel m1]
    _ ≤ threshold d * n^(m-1) * n^(q+2*h+p) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lim _))
    _ = _ := by
      rw [mul_assoc, ← pow_add, show m-1+(q+2*h+p) = d-1 by unfold m; omega]

end UBound

namespace UBound
open Finset
variable {n d : ℕ}

lemma zero_extend (F B : Fam n) (Q H : Word n → Pool n) (P : Pool n)
    (hd : 0 < d) (hn : 0 < n) (f : B ⊆ F) (anti : Anti F d) (sz : F.card ≤ 8*B.card)
    (big : threshold d*n^(d-1) < F.card)
    (v : ∀ i ∈ B, valid Q H P d i)
    (he : ∀ i ∈ B, (Q i).card + 2*(H i).card = d)
    (le : ∀ i ∈ B, ∀ j ∈ B, cost Q H i j ≤ d) :
    ∃ R : Pool n, ∃ h : ℕ, ∃ b : Word n,
      R.card + 2*h = d ∧ ∀ a ∈ F, dist a b (univ \ R) ≤ h := by
  have size : 64*d*d*n^(d-1) < B.card := by
    have mul : 8*(64*d*d*n^(d-1)) ≤ threshold d*n^(d-1) := by
      rw [← mul_assoc,show 8*(64*d*d) = 512*d*d by ring]
      exact Nat.mul_le_mul_right _ (threshold_big hd)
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

lemma from_charge (F L : Fam n) (Q H : Word n → Pool n) (P J : Pool n)
    (options : Fin n → Finset ℕ) (a : Word n) (T : ℕ)
    (hd : 0 < d) (hn : d ≤ n) (room : threshold d ≤ n) (anti : Anti F d)
    (big : threshold d*n^(d-1) < F.card)
    (sub : L ⊆ F) (fl : F.card ≤ 4*L.card)
    (ml : P.card ≤ 1024*d^2) (hj : J.card ≤ 4*d)
    (osl : ∀ x, (options x).card ≤ 4096*d^2)
    (opt : ∀ c ∈ L, ∀ x ∉ Q c ∪ H c, pos c x ∈ options x)
    (val : ∀ c ∈ L, valid Q H P d c)
    (le : ∀ i ∈ L, ∀ j ∈ L, cost Q H i j ≤ T)
    (charge : ∀ c ∈ L, T + ((Q c).card + 2*(H c).card) +
      2*dist a c ((univ \ rareSet Q H c) \ J) ≤ 2*min T d) :
    ∃ R : Pool n, ∃ h : ℕ, ∃ b : Word n,
      R.card + 2*h = d ∧ ∀ a ∈ F, dist a b (univ \ R) ≤ h := by
  classical
  have ln := card_pos.mp (show 0 < L.card by omega)
  obtain ⟨k,B,bl,bn,lb,bk⟩ := pinNat L ln (fun c => d-((Q c).card + 2*(H c).card))
  have eq (i : Word n) (hi : i ∈ B) : (Q i).card + 2*(H i).card + k = d := by
    have := charge i (bl hi)
    have := bk i hi
    omega
  obtain ⟨b,hb⟩ := id bn
  have eb := eq b hb
  have ch := charge b (bl hb)
  by_cases hk : k = 0
  · subst k
    norm_num at lb
    exact zero_extend F B Q H P hd (hd.trans_le hn) (bl.trans sub) anti (by omega) big
      (fun i hi => val i (bl hi)) (fun i hi => by simpa using eq i hi)
      (fun i hi j hj => (le i (bl hi) j (bl hj)).trans (by omega))
  obtain ⟨h,G,gb,gn,bg,gh⟩ := pinNat B bn (fun c => (H c).card)
  let q := d-(2*h+k)
  let t := T-(d-k)
  let p := (2*min T d - (T+(d-k)))/2
  obtain ⟨g,hg⟩ := id gn
  have ge := eq g (gb hg)
  have gc := gh g hg
  have qeq : q+2*h+k = d := by unfold q; omega
  have tilt : t + 2*p ≤ 2*k := by unfold t p; omega
  have pt : 2*p ≤ t := by unfold p t; omega
  have gl := gb.trans bl
  have prop (i : Word n) (hi : i ∈ G) : Q i ⊆ P ∧ (Q i).card = q ∧ (H i).card = h := by
    have := eq i (gb hi)
    have := gh i hi
    exact ⟨(val i (gl hi)).1,by omega,gh i hi⟩
  have bd (i : Word n) (hi : i ∈ G) (j : Word n) (hj : j ∈ G) :
      cost Q H i j ≤ q + 2*h + t := (le i (gl hi) j (gl hj)).trans (by unfold t; omega)
  have co (i : Word n) (hi : i ∈ G) : dist a i ((univ \ rareSet Q H i) \ J) ≤ p := by
    have := charge i (gl hi)
    have := eq i (gb hi)
    unfold p
    omega
  have small := ulam_positive_deficit_bound G Q H J P options a hd hn gn
    (t := t) (q := q) (h := h) (p := p) (by omega) (by omega) (by omega) (by omega)
    hj ml prop bd co osl (fun i hi => opt i (gl hi))
  exact (big.not_ge (positive_small hd room (by omega) qeq tilt pt fl lb bg small)).elim

end UBound

namespace UBound
open Finset
variable {n d : ℕ}

end UBound

open Finset UBound

theorem ulam_polynomial_structure {n d : ℕ} (F : Fam n) (hd : 0 < d) (room : 2^49*d^6 ≤ n) (anti : Anti F d)
    (big : 2^49*d^6 * n^(d-1) < F.card) :
    ∃ R : Pool n, ∃ h : ℕ, ∃ b : Word n,
      R.card + 2*h = d ∧ ∀ a ∈ F, UBound.dist a b (univ \ R) ≤ h := by
  classical
  change threshold d ≤ n at room
  change threshold d * n^(d-1) < F.card at big
  have hn : d ≤ n := by
    have := threshold_big hd
    have prod : d ≤ d*d := by simpa using Nat.mul_le_mul_left d hd
    rw [mul_assoc] at this
    omega
  have hf := card_pos.mp (show 0 < F.card by omega)
  obtain ⟨Q,H,P,options,G,ml,val,osl,opt,sub,ne,select⟩ := popular2 F hd hf anti
  obtain ⟨⟨a,b⟩,hab,mx⟩ := (G ×ˢ G).exists_max_image (fun z => cost Q H z.1 z.2) (ne.product ne)
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  have max2 (i : Word n) (hi : i ∈ G) (j : Word n) (hj : j ∈ G) :
      cost Q H i j ≤ cost Q H a b := mx (i,j) (mem_product.mpr ⟨hi,hj⟩)
  have le (i : Word n) (hi : i ∈ G) (j : Word n) (hj : j ∈ G) : UBound.dist i j univ ≤ d :=
    dist_of_lcs (anti i (sub hi) j (sub hj))
  have basele := (dist_mono a b (subset_univ (joint Q H a b))).trans (le a ha b hb)
  obtain ⟨W,ws,wl,we,ag⟩ := ulam_distance_witness basele
  obtain ⟨L,lg,fl,good⟩ := select a ha b hb W wl
  let J := rareSet Q H a ∪ rareSet Q H b ∪ W
  have hj : J.card ≤ 4*d := by
    have ax : (rareSet Q H a).card ≤ d := (val a ha).2.2
    have bx : (rareSet Q H b).card ≤ d := (val b hb).2.2
    have := card_union_le (rareSet Q H a) (rareSet Q H b)
    have := card_union_le (rareSet Q H a ∪ rareSet Q H b) W
    unfold J
    omega
  refine from_charge F L Q H P J options a (cost Q H a b) hd hn room anti big
    (lg.trans sub) fl ml hj osl (fun c hc => opt c (lg hc)) (fun c hc => val c (lg hc))
    (fun i hi j hj => max2 i (lg hi) j (lg hj)) ?_
  intro c hc
  obtain ⟨miss,ac,bc⟩ := good c hc
  have ca := cost_le (Q := Q) (H := H) (P := P) (val a ha) (val c (lg hc)) (le a ha c (lg hc)) ac
  have cb := cost_le (Q := Q) (H := H) (P := P) (val b hb) (val c (lg hc)) (le b hb c (lg hc)) bc
  have ma := max2 a ha c (lg hc)
  have mb := max2 b hb c (lg hc)
  have e : (univ \ rareSet Q H c) \ J = (joint Q H a b \ W) \ rareSet Q H c := by
    ext x
    simp [J,joint]
    tauto
  rw [e]
  exact (ulam_rare_position_charge ws we ag miss).trans (by omega)
