import AFTD.Prelude
import AFTD.Kb.Tcs.UlamStoppedTransport
import AFTD.Kb.Tcs.UlamShortExterior
import AFTD.Kb.Tcs.UlamAmbientFibre
import AFTD.Kb.Tcs.UlamTransitiveSqrt
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamMarkedCoupling
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_exterior_expansion

Topic: combinatorics   Node: f37be990c64b

Provenance: original. Related work: IN-3879, OP-4544. Partial progress on arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. The latter bounds anticodes when n is exponentially large in n−t. Here X and Y may differ, the LCS hypothesis holds on all cross pairs and the expansion bound is uniform in n.

Let n, J and k be natural numbers with 2^36 times (J+1) at most k squared. Let X and Y be finite sets of permutations of Fin n interpreted as maps from positions to labels. Assume the longest common subsequence of x and y has length at least k for every x in X and every y in Y. Then min(n!, 2^J times |X|) is at most 4 times (n! minus |Y|).
-/

namespace ULong
open Finset UBound

private lemma lift_ratio {N n c : ℕ} [NeZero N] (le : n ≤ N)
    (small : (c+1)*n^2 ≤ N) :
    c*N^n ≤ (c+1)*N.descFactorial n := by
  have np : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have nr : (n : ℝ) ≤ N := by exact_mod_cast le
  have sm : ((c : ℝ)+1)*(n : ℝ)^2 ≤ N := by exact_mod_cast small
  have low : -2 ≤ -(n : ℝ)/N := by
    rw [le_div_iff₀ np]
    linarith only [nr, np]
  have cp : 0 < (c : ℝ)+1 := by positivity
  have frac : (c : ℝ)/(c+1) ≤ 1 + (n : ℝ)*(-(n : ℝ)/N) := by
    have neg : -(1 : ℝ)/(c+1) ≤ (n : ℝ)*(-(n : ℝ)/N) := by
      rw [← mul_div_assoc, div_le_div_iff₀ cp np]
      linarith only [sm]
    have eq : (c : ℝ)/(c+1) = 1 + -(1 : ℝ)/(c+1) := by
      field_simp
      <;> ring
    rw [eq]
    exact add_le_add le_rfl neg
  have iden : (1 + -(n : ℝ)/N) * N = (N : ℝ) - n := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ np.ne', sub_eq_add_neg]
  have mult := mul_le_mul_of_nonneg_right (frac.trans (one_add_mul_le_pow low n))
    (pow_nonneg np.le n)
  rw [← mul_pow, iden] at mult
  have weak : (N-n)^n ≤ N.descFactorial n :=
    (Nat.pow_le_pow_left (Nat.sub_le_sub_right (Nat.le_succ N) n) n).trans
      (Nat.pow_sub_le_descFactorial N n)
  have wr : (((N-n : ℕ) : ℝ)^n) ≤ (N.descFactorial n : ℝ) := by exact_mod_cast weak
  rw [Nat.cast_sub le] at wr
  have res := mult.trans wr
  rw [div_mul_eq_mul_div₀, div_le_iff₀ cp, mul_comm (N.descFactorial n : ℝ)] at res
  exact_mod_cast res

private lemma lift_collisions {N n : ℕ} [NeZero N] (le : n ≤ N)
    (small : (4*n.factorial+1)*n^2 ≤ N) :
    4*(N^n - N.descFactorial n) ≤ N.choose n := by
  have h := lift_ratio le small
  rw [add_mul, one_mul] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos n)
  calc
    _ = (4*n.factorial)*(N^n - N.descFactorial n) := by ring
    _ ≤ N.descFactorial n := by
      rw [Nat.mul_sub]
      omega
    _ = _ := Nat.descFactorial_eq_factorial_mul_choose N n

private lemma lift_family {N n : ℕ} [NeZero N] (le : n ≤ N)
    (F : Fam n) (fn : F.Nonempty) :
    ∃ (E : Finset (Fin n → ZMod N)) (a : (Fin n → ZMod N) → Word n),
      F.card * N.choose n ≤ E.card ∧
      ∀ x ∈ E, a x ∈ F ∧ ∀ i j, pos (a x) i < pos (a x) j →
        (x i).val < (x j).val := by
  have common : ∀ a ∈ F, Same a (Equiv.refl _) (∅ : Pool n) := by
    intro a _ i hi
    exact (notMem_empty i hi).elim
  obtain ⟨_, E, a, size, good⟩ := UFibre.strict (N := N) (n := n) (t := 0) (d := n)
    (by omega) le ∅ rfl (fun i => i)
    (fun j => ⟨j, notMem_empty _, rfl⟩) (fun _ _ _ _ eq => eq) (Equiv.refl _) F fn common
  rw [Nat.choose_zero_right, one_mul] at size
  refine ⟨E, a, size, ?_⟩
  intro x hx
  obtain ⟨mem, _, ord⟩ := good x hx
  exact ⟨mem, fun i j => ord i (notMem_empty _) j (notMem_empty _)⟩

lemma lift {n J : ℕ} (X Y : Fam n)
    (bad : 4 * (n.factorial - Y.card) < min n.factorial (2^J * X.card)) (D : ℕ) :
    ∃ N : ℕ, N.Prime ∧ 2*D ≤ N ∧
      ∃ (A C : Finset (Fin n → ZMod N)) (a c : (Fin n → ZMod N) → Word n),
      A.Nonempty ∧ 2*(N^n-C.card) < min (N^n) (2^J*A.card) ∧
      (∀ x ∈ A, a x ∈ X ∧ ∀ i j, pos (a x) i < pos (a x) j →
        (x i).val < (x j).val) ∧
      (∀ y ∈ C, c y ∈ Y ∧ ∀ i j, pos (c y) i < pos (c y) j →
        (y i).val < (y j).val) := by
  obtain ⟨N,large,prime⟩ :=
    Nat.exists_infinite_primes (2*D+n+(4*n.factorial+1)*n^2)
  haveI : NeZero N := ⟨prime.ne_zero⟩
  have le : n ≤ N := by omega
  have small : (4*n.factorial+1)*n^2 ≤ N := by omega
  have err := lift_collisions le small
  have cp : 0 < N.choose n := Nat.choose_pos le
  obtain ⟨left,right⟩ := lt_min_iff.mp bad
  have xn : X.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left
    (show 0 < 2^J * X.card by omega))
  have yn : Y.Nonempty := card_pos.mp (by omega)
  obtain ⟨A, a, ax, goodA⟩ := lift_family le X xn
  obtain ⟨C, c, cy, goodC⟩ := lift_family le Y yn
  have ap := (Nat.mul_pos (card_pos.mpr xn) cp).trans_le ax
  refine ⟨N,prime,by omega,A,C,a,c,card_pos.mp ap,?_,goodA,goodC⟩
  have missing : N.descFactorial n ≤ (n.factorial-Y.card)*N.choose n+C.card := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    calc
      _ ≤ (n.factorial-Y.card+Y.card)*N.choose n :=
        Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by
        rw [add_mul]
        exact Nat.add_le_add le_rfl cy
  have gain : 2*(N^n-C.card) < (4*(n.factorial-Y.card)+1)*N.choose n := by
    rw [add_mul, one_mul, mul_assoc]
    omega
  refine gain.trans_le (le_min ?_ ?_)
  · calc
      _ ≤ n.factorial * N.choose n := Nat.mul_le_mul_right _ left
      _ = N.descFactorial n := (Nat.descFactorial_eq_factorial_mul_choose N n).symm
      _ ≤ _ := Nat.descFactorial_le_pow _ _
  · calc
      _ ≤ 2^J * X.card * N.choose n := Nat.mul_le_mul_right _ right
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ ax

end ULong

namespace ULong
open Finset UBound
open scoped UFibre

-- For a prescribed chain, store the bins in position order and all off-chain draws.
private lemma chain_fibre {n D : ℕ} (a : Word n) (T : Pool n) (td : T.card = D)
    (b : Fin n → Fin D → Fin (2*D)) (inj : ∀ i, Function.Injective (b i))
    (X : Finset (Fin n → Fin D))
    (ordered : ∀ y ∈ X, ∀ i ∈ T, ∀ j ∈ T,
      pos a i < pos a j → b i (y i) ≤ b j (y j)) :
    X.card ≤ (3*D).choose D * D^(n-D) := by
  classical
  let slots := T.image (pos a)
  have size : slots.card = D :=
    (card_image_of_injective T (show Function.Injective (pos a) from
      fun _ _ h => pos_inj a h)).trans td
  let o : Fin D ≃o ↥slots := slots.orderIsoOfFin size
  have represented (j : Fin D) : ∃ x ∈ T, pos a x = (o j).val :=
    mem_image.mp (o j).property
  choose e inside slot using represented
  have all (i : Fin n) (hi : i ∈ T) : ∃ j, e j = i := by
    obtain ⟨j,hj⟩ := o.surjective ⟨pos a i, mem_image_of_mem (pos a) hi⟩
    exact ⟨j, pos_inj a ((slot j).trans (congrArg Subtype.val hj))⟩
  let bins (x : ↥X) (j : Fin D) := b (e j) (x.val (e j))
  have mono (x : ↥X) : Monotone (bins x) := by
    intro i j ij
    rcases ij.eq_or_lt with rfl | lt
    · exact le_rfl
    apply ordered x.val x.property _ (inside i) _ (inside j)
    rw [slot, slot]
    exact o.strictMono lt
  let code (x : ↥X) : Fin D →o Fin (2*D+1) :=
    ⟨fun j => (bins x j).castSucc, fun _ _ h => mono x h⟩
  let B : Pool n := univ \ T
  let pack : ↥X → (Fin D →o Fin (2*D+1)) × (↥B → Fin D) :=
    fun x => (code x, fun i => x.val i.val)
  have one : Function.Injective pack := by
    intro x y eq
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ T
    · obtain ⟨j,rfl⟩ := all i hi
      have he : code x = code y := congrArg Prod.fst eq
      have hv : (bins x j).val = (bins y j).val :=
        congrArg (@Fin.val (2*D+1)) (DFunLike.congr_fun he j)
      exact inj (e j) (Fin.ext hv)
    exact congrFun (congrArg Prod.snd eq) ⟨i,mem_sdiff.mpr ⟨mem_univ _, hi⟩⟩
  have cnt := Fintype.card_le_of_injective pack one
  rw [Fintype.card_coe, Fintype.card_prod, UFibre.mono_card, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_coe] at cnt
  have bc : B.card = n-D := by
    unfold B
    rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin, td]
  rw [bc, show D+2*D = 3*D by omega] at cnt
  rw [Nat.choose_symm_of_eq_add (show 3*D = 2*D+D by omega)] at cnt
  exact cnt

private lemma chain_price {m D : ℕ} (dp : 0 < D) (small : 4096*m ≤ D^2) :
    8 * m.choose D * (3*D).choose D ≤ D^D := by
  have eight : 8 ≤ (8:ℕ)^D := by
    simpa using Nat.pow_le_pow_right (show 0 < (8:ℕ) by decide) (show 1 ≤ D from dp)
  have cost : 9*m*24 ≤ D*D := by rw [sq] at small; omega
  have price : 3^D * (8 * m.choose D) ≤ D.factorial := by
    calc
      _ ≤ 3^D * (8^D * m.choose D) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ eight)
      _ = m.choose D * 24^D := by
        rw [show (24:ℕ) = 3*8 by decide, mul_pow]
        ring
      _ ≤ _ := UGrow.price cost
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (3:ℕ)^D by positivity)
  calc
    _ = (3^D * (8 * m.choose D)) * (3*D).choose D := by ring
    _ ≤ D.factorial * (3*D).choose D := Nat.mul_le_mul_right _ price
    _ ≤ (3*D)^D := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow _ _
    _ = _ := by rw [mul_pow]

lemma chains {n D : ℕ} (dp : 0 < D) (a : Word n) (S : Pool n)
    (small : 4096*S.card ≤ D^2) (b : Fin n → Fin D → Fin (2*D))
    (inj : ∀ i, Function.Injective (b i)) (Y : Finset (Fin n → Fin D))
    (bad : ∀ y ∈ Y, ∃ T ⊆ S, T.card = D ∧
      ∀ i ∈ T, ∀ j ∈ T, pos a i < pos a j → b i (y i) ≤ b j (y j)) :
    8*Y.card ≤ D^n := by
  classical
  by_cases ne : Y.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp ne]
  have pick (y : Fin n → Fin D) :
      ∃ T : Pool n, y ∈ Y → T ⊆ S ∧ T.card = D ∧
        ∀ i ∈ T, ∀ j ∈ T, pos a i < pos a j → b i (y i) ≤ b j (y j) := by
    by_cases hy : y ∈ Y
    · obtain ⟨T,ts,td,h⟩ := bad y hy
      exact ⟨T,fun _ => ⟨ts,td,h⟩⟩
    exact ⟨∅,fun h => (hy h).elim⟩
  choose tag good using pick
  have into (y) (hy : y ∈ Y) : tag y ∈ S.powersetCard D :=
    mem_powersetCard.mpr ⟨(good y hy).1, (good y hy).2.1⟩
  obtain ⟨T,tm,X,xy,_,bd,eq⟩ := UBound.pin Y ne tag _ into
    (show (S.powersetCard D).card ≤ S.card.choose D by rw [card_powersetCard])
  have td := (mem_powersetCard.mp tm).2
  have dn : D ≤ n := by simpa [td] using card_le_univ T
  have fibre := chain_fibre a T td b inj X (by
    intro y hy
    rw [← eq y hy]
    exact (good y (xy hy)).2.2)
  calc
    _ ≤ 8 * (S.card.choose D * ((3*D).choose D * D^(n-D))) :=
      Nat.mul_le_mul_left _ (bd.trans (Nat.mul_le_mul_left _ fibre))
    _ = (8 * S.card.choose D * (3*D).choose D) * D^(n-D) := by ring
    _ ≤ D^D * D^(n-D) := Nat.mul_le_mul_right _ (chain_price dp small)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le dn]

end ULong

namespace ULong
open Finset UBound

def ref {N D : ℕ} (u : ZMod N) (c : Fin D) : ZMod N :=
  ((c.val * (N / D) : ℕ) : ZMod N) - u

def bin {N D : ℕ} (dn : 2*D ≤ N) (dp : 0 < D) (u : ZMod N) (c : Fin D) :
    Fin (2*D) :=
  ⟨(ref u c).val / (N/D), by
    haveI : NeZero N := ⟨by omega⟩
    have lp : 0 < N/D := Nat.div_pos (by omega) dp
    apply (Nat.div_lt_iff_lt_mul lp).mpr
    refine (ref u c).val_lt.trans_le ?_
    calc
      N = D*(N/D) + N%D := (Nat.div_add_mod N D).symm
      _ ≤ D*(N/D) + D*(N/D) :=
        Nat.add_le_add_left ((Nat.mod_lt N dp).le.trans (Nat.le_mul_of_pos_right _ lp)) _
      _ = 2*D*(N/D) := by rw [mul_assoc, two_mul]⟩

lemma bin_inj {N D : ℕ} [NeZero N] (dn : 2*D ≤ N) (dp : 0 < D) (u : ZMod N) :
    Function.Injective (bin dn dp u) := by
  let l := N / D
  have lp : 0 < l := Nat.div_pos (by omega) dp
  have top (c : Fin D) : c.val*l + l ≤ N := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right l c.isLt).trans (Nat.mul_div_le _ _)
  have wrap (c : Fin D) :
      (ref u c).val + u.val = c.val*l ∨ (ref u c).val + u.val = c.val*l + N := by
    have lt : c.val*l < N := lt_of_lt_of_le (Nat.lt_add_of_pos_right lp) (top c)
    have recover : (ref u c + u).val = c.val*l := by
      unfold ref
      rw [sub_add_cancel]
      exact ZMod.val_natCast_of_lt lt
    rcases lt_or_ge ((ref u c).val + u.val) N with h|h
    · exact Or.inl ((ZMod.val_add_of_lt h).symm.trans recover)
    · exact Or.inr ((ZMod.val_add_val_of_le h).trans (congrArg (· + N) recover))
  have apart (c e : Fin D) (lt : c.val < e.val)
      (same : (ref u c).val / l = (ref u e).val / l) : False := by
    have gap : c.val*l + l ≤ e.val*l := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right l lt
    have limit := top e
    have a := Nat.div_add_mod (ref u c).val l
    have b := Nat.div_add_mod (ref u e).val l
    rw [same] at a
    have ma := Nat.mod_lt (ref u c).val lp
    have mb := Nat.mod_lt (ref u e).val lp
    rcases wrap c with hc|hc <;> rcases wrap e with he|he <;> omega
  intro c e eq
  have same : (ref u c).val / l = (ref u e).val / l := congrArg Fin.val eq
  rcases lt_trichotomy c.val e.val with lt|he|gt
  · exact (apart c e lt same).elim
  · exact Fin.ext he
  · exact (apart e c gt same.symm).elim

lemma bin_le {N D : ℕ} [NeZero N] (dn : 2*D ≤ N) (dp : 0 < D)
    (u v : ZMod N) (c e : Fin D) (h : (ref u c).val < (ref v e).val) :
    bin dn dp u c ≤ bin dn dp v e := by
  apply Nat.div_le_div_right
  exact h.le

lemma lines {n N D : ℕ} [NeZero N] (s : ZMod N × ZMod N) (x u : Fin n → ZMod N)
    (c : Fin n → Fin D) (S : Pool n)
    (h : ∀ i ∉ S, u i=x i ∨ u i=x i+1 ∨ u i=x i+s.1 ∨ u i=x i+s.2) :
    ∃ z : Fin (4*D) → ZMod N, ∀ i ∉ S, ∃ j, z j = x i + ref (u i) (c i) := by
  let k : Fin 4 → ZMod N := ![0, 1, s.1, s.2]
  let z := fun j : Fin 4 × Fin D => ref (k j.1) j.2
  refine ⟨fun j => z (finProdFinEquiv.symm j), ?_⟩
  intro i hi
  have pick : ∃ a : Fin 4, u i = x i + k a := by
    rcases h i hi with h0|h1|h2|h3
    · refine ⟨0, ?_⟩
      change u i = x i + 0
      rw [add_zero, h0]
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
  obtain ⟨a, ha⟩ := pick
  refine ⟨finProdFinEquiv (a, c i), ?_⟩
  change z (finProdFinEquiv.symm (finProdFinEquiv (a,c i))) = _
  rw [Equiv.symm_apply_apply, ha]
  change ref (k a) (c i) = x i + ref (x i + k a) (c i)
  unfold ref
  abel

end ULong

namespace ULong
open Finset UBound UPath UStop
open scoped Classical
variable {n N D : ℕ} [Fact N.Prime]

def turn (c : Fin n → Fin D) (u : Row n N) : Row n N := fun i => ref (u i) (c i)
def exceptions (s : Pair N) (x u : Row n N) :=
  univ.filter fun i => ¬(u i=x i ∨ u i=x i+1 ∨ u i=x i+s.1 ∨ u i=x i+s.2)

lemma turn_sum (c : Fin n → Fin D) (g : Row n N → ℝ) :
    (∑ u, g (turn c u)) = ∑ u, g u := by
  exact Equiv.sum_comp (Equiv.subLeft (fun i => (((c i).val*(N/D) : ℕ) : ZMod N))) g

lemma match_bound (dp : 0 < D) (dn : 2*D ≤ N)
    (A C : Finset (Row n N)) (a b : Row n N → Word n)
    (fwd : ∀ x ∈ A, ∀ i j, pos (a x) i < pos (a x) j → (x i).val < (x j).val)
    (bwd : ∀ y ∈ C, ∀ i j, pos (b y) i < pos (b y) j → (y i).val < (y j).val)
    (cross : ∀ x ∈ A, ∀ y ∈ C, 9*D < ulam_lcs n (a x) (b y))
    (s : Pair N) (x u : Row n N) (xa : x ∈ A)
    (small : 4096*(exceptions s x u).card ≤ D^2) :
    8*(univ.filter (fun c : Fin n → Fin D => turn c u ∈ C)).card ≤ D^n := by
  refine chains dp (a x) _ small (fun i => bin dn dp (u i)) (fun i => bin_inj dn dp _) _ ?_
  intro c hc
  have cy := (mem_filter.mp hc).2
  obtain ⟨z,hz⟩ := lines s x u c (exceptions s x u) (by
    intro i hi
    by_contra bad
    exact hi (mem_filter.mpr ⟨mem_univ _,bad⟩))
  obtain ⟨T,sub,eq,h⟩ := USeq.outer (q:=D) _ _ _ _ _ z (fwd x xa) (bwd _ cy) hz
    (by have := cross _ xa _ cy; omega)
  exact ⟨T,sub,eq,fun i hi j hj e => bin_le dn dp _ _ _ _ (h i hi j hj e)⟩

lemma misses (s : Pair N) (x u : Row n N) :
    (∑ i, miss s (x i) (u i)) = ((exceptions s x u).card:ℝ) := by
  unfold exceptions
  rw [←sum_boole]
  refine sum_congr rfl fun i _ => ?_
  unfold miss
  split_ifs <;> simp_all

noncomputable def absent (C : Finset (Row n N)) (v : Row n N) : ℝ :=
  if v ∈ C then 0 else 1
lemma missing (C : Finset (Row n N)) (u : Row n N) (dp : 0 < D)
    (q : ℝ) (qn : 0 ≤ q) (cheap : q < 1 →
      8*(univ.filter (fun c : Fin n → Fin D => turn c u ∈ C)).card ≤ D^n) :
    (D:ℝ)^n * (3/4-q) ≤ ∑ c : Fin n → Fin D, absent C (turn c u) := by
  have recover (c : Fin n → Fin D) :
      absent C (turn c u) = 1 - (if turn c u ∈ C then 1 else 0) := by
    unfold absent
    split <;> norm_num
  simp_rw [recover]
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,mul_one,sum_boole]
  by_cases h : q < 1
  · have le : 8*((univ.filter (fun c : Fin n → Fin D => turn c u ∈ C)).card:ℝ) ≤ (D:ℝ)^n := by
      exact_mod_cast cheap h
    nlinarith only [le, mul_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) D) n) qn,
      pow_nonneg (Nat.cast_nonneg (α:=ℝ) D) n]
  have le : ((univ.filter (fun c : Fin n → Fin D => turn c u ∈ C)).card:ℝ) ≤ (D:ℝ)^n := by
    exact_mod_cast (show (univ.filter (fun c : Fin n → Fin D => turn c u ∈ C)).card ≤ D^n
      by simpa [Fintype.card_fun] using card_filter_le univ (fun c : Fin n → Fin D => turn c u ∈ C))
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [h])).trans
    (sub_nonneg.mpr le)

lemma distribution (dp : 0 < D) (dn : 2*D ≤ N)
    (A C : Finset (Row n N)) (a b : Row n N → Word n) (an : A.Nonempty)
    (fwd : ∀ x ∈ A, ∀ i j, pos (a x) i < pos (a x) j → (x i).val < (x j).val)
    (bwd : ∀ y ∈ C, ∀ i j, pos (b y) i < pos (b y) j → (y i).val < (y j).val)
    (cross : ∀ x ∈ A, ∀ y ∈ C, 9*D < ulam_lcs n (a x) (b y))
    (s : Pair N) (W : Row n N → Row n N → ℝ) (wn : ∀ x u, 0 ≤ W x u)
    (row : ∀ x, (∑ u, W x u) = uniformOn A x)
    (R : ℝ) (rp : 0 < R) (col : ∀ u, R*(∑ x, W x u) ≤ 1)
    (fee : 4 * 4096 * (∑ x, ∑ u, W x u * ((exceptions s x u).card:ℝ)) ≤ (D:ℝ)^2) :
    R ≤ 2 * ((N:ℝ)^n - C.card) := by
  let cost (x u : Row n N) := 4096 / (D:ℝ)^2 * (exceptions s x u).card
  let score (x u : Row n N) (c : Fin n → Fin D) := W x u * absent C (turn c u)
  have inner (x u : Row n N) :
      (D:ℝ)^n * (3/4*W x u - 4096/(D:ℝ)^2*(W x u * (exceptions s x u).card)) ≤
        ∑ c : Fin n → Fin D, score x u c := by
    unfold score
    rw [←mul_sum]
    by_cases h : x ∈ A
    · have haveit (low : cost x u < 1) :
          8*(univ.filter (fun c : Fin n → Fin D => turn c u ∈ C)).card ≤ D^n := by
        apply match_bound dp dn A C a b fwd bwd cross s x u h
        unfold cost at low
        rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : 0 < (D:ℝ)^2),one_mul] at low
        exact_mod_cast low.le
      have h0 : 0 ≤ cost x u := by unfold cost; positivity
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (missing C u dp _ h0 haveit) (wn x u))
      unfold cost
      ring
    have le := single_le_sum (f:=W x) (fun j _ => wn x j) (mem_univ u)
    rw [row,uniformOn,if_neg h] at le
    rw [le_antisymm le (wn x u)]
    simp
  have total : (∑ x, ∑ u, W x u) = 1 := by simp_rw [row]; exact UPath.unit A an
  have low : (D:ℝ)^n * (1/2) ≤ ∑ x, ∑ u, ∑ c : Fin n → Fin D, score x u c := by
    refine le_trans ?_ (sum_le_sum fun x _ => sum_le_sum fun u _ => inner x u)
    simp only [←mul_sum,sum_sub_distrib,total]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_mul_eq_mul_div 4096]
    have fe := (div_le_iff₀ (by positivity : 0 < (D:ℝ)^2)).mpr
      (by linarith only [fee] :
        4096*(∑ x, ∑ u, W x u * ((exceptions s x u).card:ℝ)) ≤ 1/4 * (D:ℝ)^2)
    linarith only [fe]
  have upper (c : Fin n → Fin D) :
      R * (∑ u, ∑ x, score x u c) ≤ (N:ℝ)^n - C.card := by
    have count : (∑ v, absent C v) = (N:ℝ)^n - C.card := by
      have eq (v) : absent C v = 1 - (if v ∈ C then 1 else 0) := by
        unfold absent
        split <;> norm_num
      simp only [eq,sum_sub_distrib,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
        ZMod.card,nsmul_eq_mul,mul_one,Nat.cast_pow,sum_boole,filter_mem_eq_inter,univ_inter]
    rw [←count,←turn_sum c (absent C),mul_sum]
    refine sum_le_sum fun u _ => ?_
    unfold score
    rw [←sum_mul,←mul_assoc]
    have nn : 0 ≤ absent C (turn c u) := by unfold absent; split <;> norm_num
    exact mul_le_of_le_one_left nn (col u)
  have all : R * ((D:ℝ)^n * (1/2)) ≤ D^n * ((N:ℝ)^n - C.card) := by
    refine (mul_le_mul_of_nonneg_left low rp.le).trans ?_
    have swap :
        (∑ x, ∑ u, ∑ c : Fin n → Fin D, score x u c) =
          ∑ c : Fin n → Fin D, ∑ u, ∑ x, score x u c := by
      rw [sum_comm]
      simp_rw [sum_comm (f:=fun x c => score x _ c)]
      exact sum_comm
    rw [swap,mul_sum]
    exact (sum_le_sum fun c _ => upper c).trans_eq (by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow])
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (D:ℝ)^n)
  linarith only [all]

end ULong

open Finset UPath UStop

theorem ulam_exterior_expansion {n J k : ℕ} (pay : 2^36*(J+1) ≤ k^2)
    (X Y : Finset (Equiv.Perm (Fin n)))
    (cross : ∀ x ∈ X, ∀ y ∈ Y, k ≤ ulam_lcs n x y) :
    min n.factorial (2^J * X.card) ≤ 4 * (n.factorial - Y.card) := by
  classical
  by_contra! bad
  let D := k/10
  have kp : 20 ≤ k := by
    by_contra! e
    have := Nat.pow_le_pow_left e.le 2
    omega
  have dp : 0 < D := by unfold D; omega
  have dk : 9*D < k := by unfold D; omega
  have fee : 4*4096*1024*(J+2) ≤ D^2 := by
    have h : k ≤ 20*D := by unfold D; omega
    have h' := Nat.pow_le_pow_left h 2
    rw [mul_pow] at h'
    omega
  obtain ⟨N,prime,dn,A,C,a,b,an,large,fwd,bwd⟩ := ULong.lift X Y bad D
  letI : Fact N.Prime := ⟨prime⟩
  have ap : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr an
  have cnt (T : Finset (Row n N)) : T.card ≤ N^n := by
    simpa [Row,Fintype.card_fun,ZMod.card] using card_le_univ T
  let L := min ((N:ℝ)^n / A.card) (2^J)
  have lp : 1 ≤ L := le_min (by rw [le_div_iff₀ ap,one_mul]; exact_mod_cast cnt A)
    (one_le_pow₀ (by norm_num))
  have big : L * A.card ≤ (N:ℝ)^n := (le_div_iff₀ ap).mp (min_le_left _ _)
  have high : 2*((N:ℝ)^n - C.card) < L*A.card := by
    unfold L
    rw [min_mul_of_nonneg _ _ ap.le,div_mul_cancel₀ _ ap.ne']
    have hh := (show (2:ℝ) * ((N^n-C.card:ℕ):ℝ) <
        min ((N:ℝ)^n) ((2:ℝ)^J*A.card) by exact_mod_cast large)
    rwa [Nat.cast_sub (cnt C),Nat.cast_pow] at hh
  obtain ⟨W,wn,row,col,loss⟩ := ulam_stopped_transport A an L lp big
  let cost (s : Pair N) := ∑ x, ∑ u, W s x u * ((ULong.exceptions s x u).card:ℝ)
  have total : (∑ s, cost s) ≤ (N:ℝ)^2 * (1024*(Real.log L + 2)) := by
    unfold cost
    simp_rw [← ULong.misses]
    rw [←mul_assoc]
    exact loss
  obtain ⟨s,_,lo⟩ := exists_min_image univ cost univ_nonempty
  have bound : cost s ≤ 1024*(Real.log L+2) := by
    have all := (sum_le_sum lo).trans total
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,ZMod.card,Nat.cast_mul,←sq] at all
    have np : 0 < (N:ℝ) := by exact_mod_cast prime.pos
    exact le_of_mul_le_mul_left all (by positivity)
  have lim : Real.log L ≤ J := by
    have h := Real.log_le_log (zero_lt_one.trans_le lp) (show L ≤ 2^J from min_le_right _ _)
    rw [Real.log_pow] at h
    have l2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    exact h.trans (mul_le_of_le_one_right (by positivity) (by linarith only [l2]))
  apply high.not_ge
  refine ULong.distribution dp dn A C a b an (fun x hx => (fwd x hx).2)
    (fun y hy => (bwd y hy).2)
    (fun x hx y hy => dk.trans_le (cross _ (fwd x hx).1 _ (bwd y hy).1))
    s (W s) (wn s) (row s) _ (mul_pos (zero_lt_one.trans_le lp) ap) (col s) ?_
  change 4 * 4096 * cost s ≤ (D:ℝ)^2
  have h : (4:ℝ)*4096*1024*((J:ℝ)+2) ≤ (D:ℝ)^2 := by exact_mod_cast fee
  linarith only [h,lim,bound]
