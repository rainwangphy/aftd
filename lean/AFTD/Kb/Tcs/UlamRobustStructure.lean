import AFTD.Prelude
import AFTD.Kb.Tcs.UlamRobustPopular
import AFTD.Kb.Tcs.UlamPolynomialStructure
import AFTD.Kb.Tcs.UlamExtendCenter
import AFTD.Kb.Tcs.UlamPositiveDeficitBound
import AFTD.Kb.Tcs.UlamRarePositionCharge
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamPartialWordCount

/-!
# ulam_robust_structure

Topic: combinatorics   Node: 6b43172f7719

Provenance: helper lemma. IN-3772. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. The robust projection step proposed in the OP-4544 campaign. Extends ulam_polynomial_structure to a dense compatibility relation and capped weights. The antecedent in arXiv:2612.40620 Theorem 1.1 requires full compatibility.

Let F be a finite indexed collection of permutations of n labels with multiplicity at most M. Each index is farther than d in Ulam distance from at most a 128th of all indices. If d is positive, n is at least 2^49 d^6 and there are more than M times 2^50 d^6 n^(d−1) indices, all rows lie in one lifted ball with q free symbols and radius h, q+2h=d.
-/

namespace ULocal
open UBound Finset
variable {n d M : ℕ} {ι : Type} [DecidableEq ι]

omit [DecidableEq ι] in
private lemma zero_image_large (u : ι → Word n) (F S : Finset ι)
    (hd : 0 < d) (cap : Cap u F M) (sf : S ⊆ F) (sz : F.card ≤ 16*S.card)
    (big : M * (2^50*d^6 * n^(d-1)) < F.card) :
    64*d*d*n^(d-1) < (S.image u).card := by
  have scale : 16*(64*d*d*n^(d-1)) ≤ 2^50*d^6 * n^(d-1) := by
    rw [← mul_assoc, show 16*(64*d*d) = 1024*d^2 by ring]
    exact Nat.mul_le_mul_right _
      (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hd (by decide)))
  by_contra! small
  apply big.not_ge
  calc
    F.card ≤ 16*(M*(S.image u).card) := sz.trans (Nat.mul_le_mul_left _ (cap S sf))
    _ = M*(16*(S.image u).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ small).trans scale)

private lemma zero_center {h : ℕ} (B : Fam n) (R : Pool n) (H : Word n → Pool n)
    (hd : 0 < d) (hn : 0 < n) (eq : R.card + 2*h = d)
    (hc : ∀ a ∈ B, (H a).card = h ∧ Disjoint (H a) R)
    (hs : ∀ a ∈ B, ∀ b ∈ B, Same a b (univ \ (R ∪ H a ∪ H b)))
    (big : 64*d*d*n^(d-1) < B.card) :
    ∃ b : Word n, ∀ a ∈ B, Same a b (univ \ (R ∪ H a)) := by
  obtain ⟨f,_⟩ := card_pos.mp ((Nat.zero_le _).trans_lt big)
  apply UBound.glue B H R hs
  intro x _ y _ z _
  have lim : ({x,y,z} : Pool n).card ≤ 8*d*d := by
    have short : ({x,y,z} : Pool n).card ≤ 3 := by
      have first := card_insert_le x ({y,z} : Pool n)
      have second := card_insert_le y ({z} : Pool n)
      rw [card_singleton] at second
      omega
    have sq : 0 < d*d := Nat.mul_pos hd hd
    rw [mul_assoc]
    omega
  obtain ⟨a,ha,dis,_⟩ := UBound.spread B R H hd hn eq hc hs big {x,y,z} lim f
  exact ⟨a,ha,disjoint_left.mp dis.symm (by simp),
    disjoint_left.mp dis.symm (by simp),disjoint_left.mp dis.symm (by simp)⟩

private lemma zero_transfer {h : ℕ} (B : Fam n) (R : Pool n) (H : Word n → Pool n)
    (a b : Word n) (hd : 0 < d) (hn : 0 < n) (eq : R.card + 2*h = d)
    (hc : ∀ x ∈ B, (H x).card = h ∧ Disjoint (H x) R)
    (hs : ∀ x ∈ B, ∀ y ∈ B, Same x y (univ \ (R ∪ H x ∪ H y)))
    (big : 64*d*d*n^(d-1) < B.card)
    (center : ∀ x ∈ B, Same x b (univ \ (R ∪ H x)))
    (near : ∀ x ∈ B, UBound.dist a x univ ≤ d) :
    UBound.dist a b (univ \ R) ≤ h := by
  obtain ⟨f,hf⟩ := card_pos.mp ((Nat.zero_le _).trans_lt big)
  have fb : UBound.dist f b (univ \ R) ≤ h := by
    have same : Same f b ((univ \ R) \ H f) :=
      (center f hf).mono (by intro i hi; simp at hi ⊢; tauto)
    exact (UBound.dist_le same).trans (hc f hf).1.le
  have ab : UBound.dist a b (univ \ R) ≤ 2*d := by
    have af : UBound.dist a f (univ \ R) ≤ d :=
      (UBound.dist_mono a f (subset_univ _)).trans (near f hf)
    exact (UBound.dist_triangle a f b _).trans (by omega)
  obtain ⟨W,ws,bound,exactW,_⟩ := ulam_distance_witness ab
  have lim : W.card ≤ 8*d*d := by
    have dd : d ≤ d*d := by simpa using Nat.mul_le_mul_left d hd
    rw [mul_assoc]
    omega
  obtain ⟨c,hc',dis,far⟩ := UBound.spread B R H hd hn eq hc hs big W lim a
  have ca : UBound.dist c a univ ≤ d := by
    rw [UBound.dist_symm c a]
    exact near c hc'
  have budget := UBound.off_bound ca far
  rw [card_union_of_disjoint (hc c hc').2.symm, (hc c hc').1] at budget
  have incl : W ⊆ univ \ (R ∪ H c) := by
    intro x hx
    have nq := (mem_sdiff.mp (ws hx)).2
    have nh := disjoint_left.mp dis.symm hx
    exact mem_sdiff.mpr ⟨mem_univ _,fun hmem => (mem_union.mp hmem).elim nq nh⟩
  have tri := UBound.dist_triangle a c b W
  rw [UBound.dist_symm a c,UBound.dist_zero ((center c hc').mono incl),add_zero] at tri
  have le := tri.trans (UBound.dist_mono c a incl)
  omega

omit [DecidableEq ι] in
lemma zero (u : ι → Word n) (F B : Finset ι) (Q H : Word n → Pool n) (P : Pool n)
    (hd : 0 < d) (hn : 0 < n) (f : B ⊆ F) (anti : Dense u F d) (cap : Cap u F M)
    (sz : F.card ≤ 8*B.card) (big : M * (2^50*d^6 * n^(d-1)) < F.card)
    (v : ∀ i ∈ B, valid Q H P d (u i))
    (he : ∀ i ∈ B, (Q (u i)).card + 2*(H (u i)).card = d)
    (le : ∀ i ∈ B, ∀ j ∈ B, cost Q H (u i) (u j) ≤ d) :
    ∃ R : Pool n, ∃ h : ℕ, ∃ b : Word n,
      R.card + 2*h = d ∧ ∀ i ∈ F, UBound.dist (u i) b (univ \ R) ≤ h := by
  classical
  let D := B.image u
  have size : 64*d*d*n^(d-1) < D.card :=
    zero_image_large u F B hd cap f (by omega) big
  have val (a) (ha : a ∈ D) : valid Q H P d a := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact v i hi
  have eq (a) (ha : a ∈ D) : (Q a).card + 2*(H a).card = d := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact he i hi
  have e (a) (ha : a ∈ D) (b) (hb : b ∈ D) :
      Q a = Q b ∧ (H a).card = (H b).card ∧ Same a b (joint Q H a b) := by
    have bd : cost Q H a b ≤ d := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
      exact le i hi j hj
    unfold cost at bd
    have si : Q a ⊆ Q a ∪ Q b := subset_union_left
    have sj : Q b ⊆ Q a ∪ Q b := subset_union_right
    have := card_le_card si
    have := card_le_card sj
    have := eq a ha
    have := eq b hb
    exact ⟨(eq_of_subset_of_card_le si (by omega)).trans
      (eq_of_subset_of_card_le sj (by omega)).symm,by omega,UBound.same_zero (by omega)⟩
  obtain ⟨c,hc⟩ := card_pos.mp ((Nat.zero_le _).trans_lt size)
  have hc' (a) (ha : a ∈ D) : (H a).card = (H c).card ∧ Disjoint (H a) (Q c) :=
    ⟨(e a ha c hc).2.1, (val a ha).2.1.mono_right (val c hc).1⟩
  have hs (a) (ha : a ∈ D) (b) (hb : b ∈ D) :
      Same a b (univ \ (Q c ∪ H a ∪ H b)) := by
    apply (e a ha b hb).2.2.mono
    intro x hx
    simp [joint,rareSet,(e a ha c hc).1,(e b hb c hc).1] at hx ⊢
    tauto
  obtain ⟨b,center⟩ := zero_center D (Q c) H hd hn (eq c hc) hc' hs size
  refine ⟨Q c,(H c).card,b,eq c hc,?_⟩
  intro i hi
  let p (j : ι) := d < UBound.dist (u i) (u j) univ
  let S := B.filter fun j => ¬ p j
  have sf : S ⊆ F := fun _ hj => f (mem_filter.mp hj).1
  have sl : F.card ≤ 16*S.card := by
    have split : (B.filter p).card + S.card = B.card :=
      card_filter_add_card_filter_not (s := B) p
    have sub : B.filter p ⊆ F.filter p := by
      intro j hj
      obtain ⟨hj,hp⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨f hj,hp⟩
    have := card_le_card sub
    have bad : 128*(F.filter p).card ≤ F.card := anti i hi
    omega
  have short := zero_image_large u F S hd cap sf sl big
  have inc : S.image u ⊆ D := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨j,(mem_filter.mp hj).1,rfl⟩
  refine zero_transfer (S.image u) (Q c) H (u i) b hd hn (eq c hc)
    (fun x hx => hc' x (inc hx)) (fun x hx y hy => hs x (inc hx) y (inc hy))
    short (fun x hx => center x (inc hx)) ?_
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact le_of_not_gt (mem_filter.mp hj).2

end ULocal

namespace ULocal
open Finset UBound
variable {n d M : ℕ} {ι : Type} [DecidableEq ι]

omit [DecidableEq ι] in
lemma from_charge (u : ι → Word n) (F L : Finset ι) (Q H : Word n → Pool n) (P J : Pool n)
    (options : Fin n → Finset ℕ) (a : Word n) (T : ℕ)
    (hd : 0 < d) (hn : d ≤ n) (room : threshold d ≤ n) (anti : Dense u F d) (cap : Cap u F M)
    (big : M * (2^50*d^6*n^(d-1)) < F.card)
    (sub : L ⊆ F) (fl : F.card ≤ 4*L.card)
    (ml : P.card ≤ 1024*d^2) (hj : J.card ≤ 4*d)
    (osl : ∀ x, (options x).card ≤ 4096*d^2)
    (opt : ∀ c ∈ L, ∀ x ∉ Q (u c) ∪ H (u c), pos (u c) x ∈ options x)
    (val : ∀ c ∈ L, valid Q H P d (u c))
    (le : ∀ i ∈ L, ∀ j ∈ L, cost Q H (u i) (u j) ≤ T)
    (charge : ∀ c ∈ L, T + ((Q (u c)).card + 2*(H (u c)).card) +
      2*dist a (u c) ((univ \ rareSet Q H (u c)) \ J) ≤ 2*min T d) :
    ∃ R : Pool n, ∃ h : ℕ, ∃ b : Word n,
      R.card + 2*h = d ∧ ∀ i ∈ F, dist (u i) b (univ \ R) ≤ h := by
  classical
  have ln := card_pos.mp (show 0 < L.card by omega)
  obtain ⟨k,B,bl,bn,lb,bk⟩ := pinNat L ln (fun c => d-((Q (u c)).card + 2*(H (u c)).card))
  have eq (i : ι) (hi : i ∈ B) : (Q (u i)).card + 2*(H (u i)).card + k = d := by
    have := charge i (bl hi)
    have := bk i hi
    omega
  obtain ⟨b,hb⟩ := id bn
  have eb := eq b hb
  have ch := charge b (bl hb)
  by_cases hk : k = 0
  · subst k
    norm_num at lb
    exact zero u F B Q H P hd (hd.trans_le hn) (bl.trans sub) anti cap (by omega) big
      (fun i hi => val i (bl hi)) (fun i hi => by simpa using eq i hi)
      (fun i hi j hj => (le i (bl hi) j (bl hj)).trans (by omega))
  obtain ⟨h,G,gb,gn,bg,gh⟩ := pinNat B bn (fun c => (H (u c)).card)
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
  have prop (i : ι) (hi : i ∈ G) : Q (u i) ⊆ P ∧ (Q (u i)).card = q ∧ (H (u i)).card = h := by
    have := eq i (gb hi)
    have := gh i hi
    exact ⟨(val i (gl hi)).1,by omega,gh i hi⟩
  have bd (i : ι) (hi : i ∈ G) (j : ι) (hj : j ∈ G) :
      cost Q H (u i) (u j) ≤ q + 2*h + t := (le i (gl hi) j (gl hj)).trans (by unfold t; omega)
  have co (i : ι) (hi : i ∈ G) : dist a (u i) ((univ \ rareSet Q H (u i)) \ J) ≤ p := by
    have := charge i (gl hi)
    have := eq i (gb hi)
    unfold p
    omega
  have small := ulam_positive_deficit_bound (G.image u) Q H J P options a hd hn (gn.image u)
    (t := t) (q := q) (h := h) (p := p) (by omega) (by omega) (by omega) (by omega)
    hj ml (by rintro x hx; obtain ⟨i,hi,rfl⟩ := mem_image.mp hx; exact prop i hi)
    (by
      intro x hx y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact bd i hi j hj)
    (by rintro x hx; obtain ⟨i,hi,rfl⟩ := mem_image.mp hx; exact co i hi)
    osl (by rintro x hx; obtain ⟨i,hi,rfl⟩ := mem_image.mp hx; exact opt i (gl hi))
  have bound := positive_small hd room (show 0 < k by omega) qeq tilt pt
    le_rfl le_rfl le_rfl small
  apply False.elim
  apply big.not_ge
  calc
    _ ≤ 4*(2^(k+1)*(2^(h+1)*G.card)) :=
      fl.trans (Nat.mul_le_mul_left _ (lb.trans (Nat.mul_le_mul_left _ bg)))
    _ ≤ 4*(2^(k+1)*(2^(h+1)*(M*(G.image u).card))) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (cap G (gl.trans sub))))
    _ = M*(4*(2^(k+1)*(2^(h+1)*(G.image u).card))) := by ring
    _ ≤ M*(2^50*d^6*n^(d-1)) := by
      apply Nat.mul_le_mul_left
      refine bound.trans (Nat.mul_le_mul_right _ ?_)
      unfold threshold
      exact Nat.mul_le_mul_right _ (by norm_num)
end ULocal

open ULocal UBound Finset

set_option maxHeartbeats 900000

theorem ulam_robust_structure {n d M : ℕ} {ι : Type} [DecidableEq ι] (u : ι → Word n)
    (F : Finset ι) (hd : 0 < d) (room : 2^49*d^6 ≤ n)
    (anti : ULocal.Dense u F d) (cap : ULocal.Cap u F M)
    (big : M * (2^50*d^6 * n^(d-1)) < F.card) :
    ∃ R : Pool n, ∃ h : ℕ, ∃ b : Word n,
      R.card + 2*h = d ∧ ∀ i ∈ F, UBound.dist (u i) b (univ \ R) ≤ h := by
  classical
  change threshold d ≤ n at room
  have hn : d ≤ n := by
    have := threshold_big hd
    have prod : d ≤ d*d := by simpa using Nat.mul_le_mul_left d hd
    rw [mul_assoc] at this
    omega
  have hf := card_pos.mp (show 0 < F.card by omega)
  obtain ⟨Q,H,P,options,G,ml,val,osl,opt,sub,ne,select⟩ := ulam_robust_popular u F hd hf anti
  obtain ⟨⟨a,b⟩,hab,mx⟩ := (G ×ˢ G).exists_max_image
    (fun z => cost Q H (u z.1) (u z.2)) (ne.product ne)
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  have max2 (i : ι) (hi : i ∈ G) (j : ι) (hj : j ∈ G) :
      cost Q H (u i) (u j) ≤ cost Q H (u a) (u b) := mx (i,j) (mem_product.mpr ⟨hi,hj⟩)
  obtain ⟨L₀,_,ll₀,comp₀⟩ := select a ha b hb ∅ (by simp)
  obtain ⟨c₀,hc₀⟩ := card_pos.mp (show 0 < L₀.card by omega)
  obtain ⟨_,_,_,left,right⟩ := comp₀ c₀ hc₀
  have basele : UBound.dist (u a) (u b) (joint Q H (u a) (u b)) ≤ 2*d := by
    rw [dist_symm] at right
    exact (dist_mono _ _ (subset_univ _)).trans
      ((dist_triangle (u a) (u c₀) (u b) _).trans (by omega))
  obtain ⟨W,ws,wl,we,ag⟩ := ulam_distance_witness (le_refl (UBound.dist (u a) (u b) (joint Q H (u a) (u b))))
  obtain ⟨L,lg,fl,good⟩ := select a ha b hb W (by omega)
  let J := rareSet Q H (u a) ∪ rareSet Q H (u b) ∪ W
  have estimate (c) (hc : c ∈ L) :
      cost Q H (u a) (u b) + ((Q (u c)).card + 2*(H (u c)).card) +
      2*UBound.dist (u a) (u c) ((univ \ rareSet Q H (u c)) \ J) ≤ 2*min (cost Q H (u a) (u b)) d := by
    obtain ⟨miss,ac,bc,da,db⟩ := good c hc
    have ca := cost_le (Q := Q) (H := H) (P := P) (val a ha) (val c (lg hc)) da ac
    have cb := cost_le (Q := Q) (H := H) (P := P) (val b hb) (val c (lg hc)) db bc
    have ma := max2 a ha c (lg hc)
    have mb := max2 b hb c (lg hc)
    have e : (univ \ rareSet Q H (u c)) \ J =
        (joint Q H (u a) (u b) \ W) \ rareSet Q H (u c) := by
      ext x
      simp [J,joint]
      tauto
    rw [e]
    exact (ulam_rare_position_charge ws we ag miss).trans (by omega)
  have hj : J.card ≤ 4*d := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < L.card by omega)
    have lim := estimate z hz
    have un : (rareSet Q H (u a) ∪ rareSet Q H (u b)).card ≤
        (Q (u a) ∪ Q (u b)).card + (H (u a)).card + (H (u b)).card := by
      have eq : rareSet Q H (u a) ∪ rareSet Q H (u b) =
          Q (u a) ∪ Q (u b) ∪ H (u a) ∪ H (u b) := by
        simp only [rareSet,union_comm,union_left_comm]
      rw [eq]
      exact (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl)
    have := card_union_le (rareSet Q H (u a) ∪ rareSet Q H (u b)) W
    unfold cost at lim
    unfold J
    omega
  exact ULocal.from_charge u F L Q H P J options (u a) (cost Q H (u a) (u b))
    hd hn room anti cap big (lg.trans sub) fl ml hj osl (fun c hc => opt c (lg hc))
    (fun c hc => val c (lg hc)) (fun i hi j hj => max2 i (lg hi) j (lg hj)) estimate
