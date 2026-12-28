import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionPoolWitness
import AFTD.Kb.Tcs.MatchingRetentionNoBudgetOfOddCover
import AFTD.Kb.Tcs.MatchingRetentionOfPivotBudget
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# matching_retention_regular_fiber

Topic: combinatorics   Node: bd73ced08ee0

Provenance: helper lemma. OP-4566. Construction and frequency estimate in the proposed obstruction for matching_retention_odd_cover_exists. The helpers give a cyclic layout, its saturated extension and the classification of quiet traces. Experiment 87641 checks the parameters.

Fix a block layout with 39 partners per color and a saturated extension at rank p on 21p+20 labels. Suppose the half block size k is an even square at least 1024. Fix a pivot, a set of twenty full exterior labels with disjoint neighborhoods, and a local mask S avoiding the pivot of size at most k. Vary all other exterior masks over sizes at most k and the twenty full masks over sizes greater than k. Except for a fraction at most the number of pools times (8192^18 + 1) divided by k^9, the row is regular and defines a trace exactly when S has size k. Regularity includes a bound of seventeen competing exterior ties per pool and strictly more than k/2 items at each exterior label.
-/

set_option maxHeartbeats 1000000

namespace Retain.Pool

open Finset

/-- Complementary halves share a color. Within each single-point extension
of a fixed set, all the colors are different. -/
structure Paint (V : Type) [DecidableEq V] [Fintype V] (k : ℕ) where
  size : Fintype.card V = 2*k
  tag : Finset V → Fin (2*k)
  complement : ∀ S, tag (univ \ S) = tag S
  unique : ∀ S, ∀ a ∉ S, ∀ b ∉ S, tag (insert a S) = tag (insert b S) → a = b

namespace Paint

variable {V : Type} [DecidableEq V] [Fintype V] {k : ℕ} (P : Paint V k)

def layer (c : Fin (2*k)) := (univ.powersetCard k).filter fun S => P.tag S = c

lemma opposite {S T : Finset V} (hs : S.card = k) (ht : T.card = k) (hd : Disjoint S T) :
    P.tag S = P.tag T := by
  have h : S = univ \ T := by
    apply eq_of_subset_of_card_le (subset_sdiff.mpr ⟨subset_univ S,hd⟩)
    rw [card_sdiff_of_subset (subset_univ _),card_univ,P.size,ht,hs]
    omega
  rw [h, P.complement]

def lower (S : Finset V) := S.image fun i => S.erase i

lemma lower_card (S : Finset V) : (lower S).card = S.card := by
  apply card_image_of_injOn
  intro a ha b _ h
  by_contra hab
  have hb : a ∈ S.erase b := mem_erase.mpr ⟨hab,ha⟩
  change S.erase a = S.erase b at h
  rw [← h] at hb
  exact notMem_erase a S hb

lemma lower_apart {c : Fin (2*k)} :
    ((P.layer c : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint lower := by
  intro S hS T hT hne
  have ht := (mem_filter.mp hS).2.trans (mem_filter.mp hT).2.symm
  apply Finset.disjoint_left.mpr
  intro X hx hy
  obtain ⟨a,ha,ra⟩ := mem_image.mp hx
  obtain ⟨b,hb,rb⟩ := mem_image.mp hy
  have ea : insert a X = S := by rw [← ra, insert_erase ha]
  have eb : insert b X = T := by rw [← rb, insert_erase hb]
  have h1 : a ∉ X := by rw [← ra]; exact notMem_erase _ _
  have h2 : b ∉ X := by rw [← rb]; exact notMem_erase _ _
  have e : a = b := P.unique X _ h1 _ h2 (by rw [ea,eb]; exact ht)
  exact hne (ea.symm.trans (by rw [e,eb]))

/-- Count one-element deletions without multiplicity. -/
lemma layer_bound (c : Fin (2*k)) :
    (P.layer c).card * k ≤ (2*k).choose (k-1) := by
  have h : (P.layer c).biUnion lower ⊆ univ.powersetCard (k-1) := by
    intro S hs
    obtain ⟨T,ht,hx⟩ := mem_biUnion.mp hs
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have et := (mem_powersetCard.mp (mem_filter.mp ht).1).2
    exact mem_powersetCard.mpr ⟨subset_univ _,by rw [card_erase_of_mem ha,et]⟩
  have hi := card_le_card h
  rw [card_biUnion P.lower_apart,card_powersetCard,card_univ,P.size] at hi
  have e : ∑ T ∈ P.layer c, (lower T).card = ∑ _T ∈ P.layer c, k := by
    refine sum_congr rfl ?_
    intro T ht
    exact (lower_card T).trans (mem_powersetCard.mp (mem_filter.mp ht).1).2
  rwa [e,sum_const,smul_eq_mul] at hi

def IsGuard (k : ℕ) (v : V) (g : Finset V) : Prop := v ∉ g ∧ g.card + 1 = k

include P in
lemma missing {v : V} {g h : Finset V} (hg : IsGuard k v g) (hh : IsGuard k v h)
    (hd : Disjoint g h) :
    ∃ x, x ≠ v ∧ x ∉ h ∧ univ \ insert v g = insert x h := by
  have hs : h ⊆ univ \ insert v g := by
    apply subset_sdiff.mpr
    exact ⟨subset_univ _,(disjoint_insert_left.mpr ⟨hh.1,hd⟩).symm⟩
  have hc : ((univ \ insert v g) \ h).card = 1 := by
    rw [card_sdiff_of_subset hs,card_sdiff_of_subset (subset_univ _),card_univ,P.size,
      card_insert_of_notMem hg.1,hg.2]
    have hh' := hh.2
    omega
  obtain ⟨x,hx⟩ := card_eq_one.mp hc
  have hx' : x ∈ (univ \ insert v g) \ h := by rw [hx]; exact mem_singleton_self _
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hx'
  have h3 : x ≠ v := fun he => (mem_sdiff.mp h1).2 (he ▸ mem_insert_self _ _)
  refine ⟨x,h3,h2,?_⟩
  have u := sdiff_union_of_subset hs
  rw [hx,singleton_union] at u
  exact u.symm

lemma neighbors_differ {v : V} {g h : Finset V}
    (hg : IsGuard k v g) (hh : IsGuard k v h) (hd : Disjoint g h) :
    P.tag (insert v g) ≠ P.tag (insert v h) := by
  obtain ⟨x,hx,hx',he⟩ := P.missing hg hh hd
  intro eq
  apply hx
  apply P.unique h _ hx' _ hh.1
  rw [← he, P.complement, eq]

lemma neighbors_injective {v : V} {g h j : Finset V}
    (hg : IsGuard k v g) (hh : IsGuard k v h) (hj : IsGuard k v j)
    (hd : Disjoint g h) (hd' : Disjoint g j)
    (e : P.tag (insert v h) = P.tag (insert v j)) : h = j := by
  obtain ⟨x,_,hx,ex⟩ := P.missing hh hg hd.symm
  obtain ⟨y,_,hy,ey⟩ := P.missing hj hg hd'.symm
  have hxy := P.unique g _ hx _ hy (by rw [← ex,← ey,P.complement,P.complement,e])
  have h1 : univ \ insert v h = univ \ insert v j := by rw [ex,ey,hxy]
  have h2 := congrArg (fun s => (univ : Finset V) \ s) h1
  change univ \ (univ \ insert v h) = univ \ (univ \ insert v j) at h2
  rw [Finset.sdiff_sdiff_eq_self (subset_univ _),Finset.sdiff_sdiff_eq_self (subset_univ _)] at h2
  have h3 := congrArg (fun s : Finset V => s.erase v) h2
  change (insert v h).erase v = (insert v j).erase v at h3
  rwa [erase_insert hh.1,erase_insert hj.1] at h3


lemma central_bound (k : ℕ) :
    (k+1) * (Nat.centralBinom k)^2 ≤ (4^k)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (k+2)*(2*k+1)^2 ≤ 4*(k+1)^3 := by
      nlinarith [show 0 ≤ 3*k + 2 by omega]
    have h1 := Nat.mul_le_mul_right (4 * (Nat.centralBinom k)^2) h
    have h2 := Nat.mul_le_mul_left (16 * (k+1)^2) ih
    apply le_of_mul_le_mul_left _ (show 0 < (k+1)^2 by positivity)
    rw [pow_succ 4]
    have h3 := congrArg (fun x : ℕ => (k+2) * x^2) (Nat.succ_mul_centralBinom_succ k)
    change (k+2) * ((k+1) * Nat.centralBinom (k+1))^2 =
      (k+2) * (2 * (2*k+1) * Nat.centralBinom k)^2 at h3
    linarith only [h1,h2,h3]

def small (V : Type) [DecidableEq V] [Fintype V] (k : ℕ) :=
  (univ : Finset V).powerset.filter fun X => X.card ≤ k

include P in
lemma half : 4^k ≤ 2 * (small V k).card := by
  let S := (univ : Finset V).powerset
  have h : (S.filter (fun X => ¬ X.card ≤ k)).card ≤ (small V k).card := by
    apply card_le_card_of_injOn (fun X => univ \ X)
    · intro X hx
      refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩
      have hn := (mem_filter.mp hx).2
      rw [card_sdiff_of_subset (subset_univ _), card_univ, P.size]
      omega
    · intro X _ Y _ he
      have hxy := congrArg (fun A => (univ : Finset V) \ A) he
      change univ \ (univ \ X) = univ \ (univ \ Y) at hxy
      rwa [Finset.sdiff_sdiff_eq_self (subset_univ _),Finset.sdiff_sdiff_eq_self (subset_univ _)] at hxy
  have hh : (small V k).card + (S.filter (fun X => ¬ X.card ≤ k)).card = S.card :=
    card_filter_add_card_filter_not (s := S) (fun X => X.card ≤ k)
  have hs : S.card = 4^k := by
    unfold S
    rw [card_powerset,card_univ,P.size,pow_mul]
    rfl
  omega

include P in
lemma tie_bound (u : ℕ) (hu : u^2 ≤ k+1) :
    u * (univ.powersetCard k : Finset (Finset V)).card ≤ 2 * (small V k).card := by
  rw [card_powersetCard,card_univ,P.size,← Nat.centralBinom_eq_two_mul_choose]
  refine le_trans ?_ P.half
  have h : (u * Nat.centralBinom k)^2 ≤ (4^k)^2 := by
    rw [mul_pow]
    exact (Nat.mul_le_mul_right _ hu).trans (central_bound k)
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h

lemma layer_tie (c : Fin (2*k)) (hk : 0 < k) :
    (k+1) * (P.layer c).card ≤ (univ.powersetCard k : Finset (Finset V)).card := by
  rw [card_powersetCard,card_univ,P.size]
  have h := Nat.choose_succ_right_eq (2*k) (k-1)
  rw [show k-1+1=k by omega,show 2*k-(k-1)=k+1 by omega] at h
  apply le_of_mul_le_mul_right _ hk
  have h1 := Nat.mul_le_mul_left (k+1) (P.layer_bound c)
  linarith only [h,h1]

lemma color_bound (u : ℕ) (hu : u^2 ≤ k+1) (hk : 0 < k) (c : Fin (2*k)) :
    (u*(k+1)) * (P.layer c).card ≤ 2 * (small V k).card := by
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left u (P.layer_tie c hk)).trans (P.tie_bound u hu)


set_option maxRecDepth 4096 in
lemma exponential (n : ℕ) (hn : 1024 ≤ n) : 4^n * n^8 ≤ 5^n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show (1024:ℕ) = 128*8 by decide, pow_mul, pow_mul 5, ← mul_pow]
    exact Nat.pow_le_pow_left (by decide) 8
  | succ n hn ih =>
    have h : 4*(n+1)^8 ≤ 5*n^8 := by
      have h1 : (100*(n+1))^8 ≤ (101*n)^8 := Nat.pow_le_pow_left (by omega) _
      rw [mul_pow,mul_pow] at h1
      linarith only [h1, Nat.zero_le (n^8)]
    rw [pow_succ 4,pow_succ 5]
    calc
      _ = 4^n * (4*(n+1)^8) := by ring
      _ ≤ 4^n * (5*n^8) := Nat.mul_le_mul_left _ h
      _ = 4^n * n^8 * 5 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih

def short (V : Type) [DecidableEq V] [Fintype V] (k : ℕ) :=
  (univ : Finset V).powerset.filter fun X => 2*X.card ≤ k

include P in
lemma moment (l : ℕ) (hl : k = 2*l) :
    (short V k).card * 2^(3*l) ≤ 3^(4*l) := by
  have h : 3^(4*l) = ∑ S ∈ (univ : Finset V).powerset, 2^(univ \ S).card := by
    have e := Finset.prod_add (fun _ : V => (1 : ℕ)) (fun _ => 2) univ
    simp only [prod_const,one_pow,one_mul,card_univ,P.size,hl] at e
    rw [show 4*l=2*(2*l) by omega]
    exact e
  rw [h]
  calc
    _ = ∑ _ ∈ short V k, 2^(3*l) := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ S ∈ short V k, 2^(univ \ S).card := by
      refine sum_le_sum ?_
      intro S hs
      have he := (mem_filter.mp hs).2
      rw [card_sdiff_of_subset (subset_univ _),card_univ,P.size]
      apply Nat.pow_le_pow_right (by decide)
      omega
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

include P in
lemma short_bound (hk : 1024 ≤ k) (hev : Even k) :
    k^8 * (short V k).card ≤ 2 * (small V k).card := by
  obtain ⟨l,hl⟩ := hev
  have hk' : k = 2*l := by omega
  have h1 := P.moment l hk'
  have h2 : 3^(4*l) * 5^k ≤ 2^(3*l) * 4^k * 4^k := by
    simp only [hk', pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have h3 : (short V k).card * 2^(3*l) * (4^k * k^8) ≤ 2^(3*l) * 4^k * 4^k :=
    (Nat.mul_le_mul h1 (exponential k hk)).trans h2
  have h4 : k^8 * (short V k).card ≤ 4^k := by
    apply le_of_mul_le_mul_left _ (show 0 < 2^(3*l) * 4^k by positivity)
    linarith only [h3]
  exact h4.trans P.half

end Paint

abbrev Bits (t : ℕ) := (Fin (t+1) → ZMod 2) × ZMod 2

lemma bits_card (t : ℕ) : Fintype.card (Bits t) = 2 * 2^(t+1) := by
  simp [Bits, ZMod.card, Nat.mul_comm]

lemma bits_twice {t : ℕ} (v : Bits t) : v + v = 0 := by
  have h (a : ZMod 2) : a + a = 0 := by revert a; decide
  ext i
  · exact h _
  · exact h _

lemma bits_total (t : ℕ) : ∑ v : Bits t, v = 0 := by
  have h : (univ : Finset (ZMod 2)) = {0,1} := by decide
  have ht (a : Fin (t+1) → ZMod 2) : (∑ b : ZMod 2, (a,b)) = (0,1) := by
    rw [h,sum_pair (by decide : (0:ZMod 2) ≠ 1)]
    have he : a + a = 0 := congrArg Prod.fst (bits_twice (t := t) (a,0))
    exact Prod.ext he (zero_add _)
  rw [Fintype.sum_prod_type]
  simp_rw [ht]
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card,
    pow_succ,mul_smul,two_smul,bits_twice,smul_zero]

end Retain.Pool

open Finset Retain.Pool in
theorem matching_retention_guard_coloring (t : ℕ) :
    Nonempty (Paint (Bits t) (2^(t+1))) := by
  let e := Fintype.equivFinOfCardEq (bits_card t)
  refine ⟨⟨bits_card t, fun S => e (∑ x ∈ S, x), ?_, ?_⟩⟩
  · intro S
    apply congrArg e
    apply add_right_cancel (b := ∑ x ∈ S, x)
    rw [sum_sdiff (subset_univ S), bits_total, bits_twice]
  · intro S a ha b hb he
    have h := e.injective he
    rw [sum_insert ha,sum_insert hb] at h
    exact add_right_cancel h

namespace Retain.Pool.Offsets
open Finset

def offset (N j : ℕ) : ℕ := (2 * N ^ 2 + 1) * j + j ^ 2

def Room (m k b : ℕ) : Prop := 2 * offset (2 * k * b) (2 * k * b) < m

variable {m k b : ℕ}

def pool (b : ℕ) (i : ZMod m) (c : Fin (2 * k)) : Finset (ZMod m) :=
  (range b).image fun t => i + (offset (2 * k * b) (c.val * b + t + 1) : ZMod m)

def near (k b : ℕ) (i : ZMod m) : Finset (ZMod m) :=
  (range (2 * k * b + 1)).image fun a => i + (offset (2 * k * b) a : ZMod m)

@[simp] lemma offset_zero (N : ℕ) : offset N 0 = 0 := by simp [offset]

lemma offset_strict (N : ℕ) : StrictMono (offset N) := by
  intro a b hab
  exact Nat.add_lt_add_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left hab (Nat.succ_pos (2 * N ^ 2)))
    (Nat.pow_le_pow_left hab.le 2)

lemma room_of_large (h : 8 * (2 * k * b) ^ 3 < m) : Room m k b := by
  have bound (N : ℕ) : 2 * offset N N ≤ 8 * N ^ 3 := by
    by_cases hn : N = 0
    · simp [hn]
    have hp : 0 < N := Nat.pos_of_ne_zero hn
    have h1 : N ^ 1 ≤ N ^ 3 := Nat.pow_le_pow_right hp (by decide)
    have h2 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hp (by decide)
    rw [pow_one] at h1
    calc
      _ = 4 * N ^ 3 + 2 * N + 2 * N ^ 2 := by unfold offset; ring
      _ ≤ _ := by omega
  exact lt_of_le_of_lt (bound _) h

lemma room_39 (hk : 1024 ≤ k) (hm : 21 * k ^ 5 ≤ m) : Room m k 39 := by
  have hp : 0 < k := by omega
  have hval : 3796416 < 21 * k ^ 2 := by
    have hsq := Nat.pow_le_pow_left hk 2
    norm_num at hsq
    omega
  apply room_of_large
  calc
    _ = 3796416 * k ^ 3 := by ring
    _ < 21 * k ^ 2 * k ^ 3 := Nat.mul_lt_mul_of_pos_right hval (pow_pos hp 3)
    _ = 21 * k ^ 5 := by ring
    _ ≤ _ := hm

private lemma quotient_unique {r x y u v : ℕ} (hu : u < r) (hv : v < r)
    (he : r * x + u = r * y + v) : x = y := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have ht := Nat.mul_le_mul_left r (show x + 1 ≤ y from h)
    rw [Nat.mul_add, Nat.mul_one] at ht
    omega
  · have ht := Nat.mul_le_mul_left r (show y + 1 ≤ x from h)
    rw [Nat.mul_add, Nat.mul_one] at ht
    omega

private lemma offset_add (N a b : ℕ) :
    offset N a + offset N b = (2 * N ^ 2 + 1) * (a + b) + (a ^ 2 + b ^ 2) := by
  unfold offset
  ring

/-- Equality of two sums determines the two indices up to order. -/
lemma offset_unique {N a b c d : ℕ} (ha : a ≤ N) (hb : b ≤ N)
    (hc : c ≤ N) (hd : d ≤ N)
    (he : offset N a + offset N b = offset N c + offset N d) :
    a = c ∨ a = d := by
  have small {x y : ℕ} (hx : x ≤ N) (hy : y ≤ N) : x ^ 2 + y ^ 2 < 2 * N ^ 2 + 1 := by
    have hu := Nat.pow_le_pow_left hx 2
    have hv := Nat.pow_le_pow_left hy 2
    omega
  rw [offset_add, offset_add] at he
  have hs := quotient_unique (small ha hb) (small hc hd) he
  rw [hs] at he
  have hq := Nat.add_left_cancel he
  have hq' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (c : ℤ) ^ 2 + (d : ℤ) ^ 2 := by
    exact_mod_cast hq
  have hs' : (b : ℤ) = c + (d : ℤ) - a := by omega
  rw [hs'] at hq'
  have hz : ((a : ℤ) - c) * ((a : ℤ) - d) = 0 := by nlinarith only [hq']
  rcases mul_eq_zero.mp hz with h | h <;> omega

private lemma cast_unique {x y : ℕ} (hx : x < m) (hy : y < m)
    (he : (x : ZMod m) = (y : ZMod m)) : x = y := by
  have h := congrArg ZMod.val he
  rwa [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at h

private lemma pair_lt {a d : ℕ} (h : Room m k b) (ha : a ≤ 2 * k * b)
    (hd : d ≤ 2 * k * b) :
    offset (2 * k * b) a + offset (2 * k * b) d < m := by
  unfold Room at h
  rw [two_mul] at h
  exact lt_of_le_of_lt (Nat.add_le_add ((offset_strict _).monotone ha)
    ((offset_strict _).monotone hd)) h

private lemma translate_inj {a d : ℕ} (h : Room m k b) (i : ZMod m)
    (ha : a ≤ 2 * k * b) (hd : d ≤ 2 * k * b)
    (he : i + (offset (2 * k * b) a : ZMod m) = i + (offset (2 * k * b) d : ZMod m)) :
    a = d := by
  apply (offset_strict (2 * k * b)).injective
  exact cast_unique (by simpa using pair_lt h ha (Nat.zero_le _))
    (by simpa using pair_lt h hd (Nat.zero_le _)) (add_left_cancel he)

private lemma index_le (c : Fin (2 * k)) {t : ℕ} (ht : t < b) :
    c.val * b + t + 1 ≤ 2 * k * b := by
  have h := Nat.mul_le_mul_right b (show c.val.succ ≤ 2 * k from c.isLt)
  rw [Nat.succ_mul] at h
  omega

lemma pool_card (h : Room m k b) (i : ZMod m) (c : Fin (2 * k)) :
    (pool b i c).card = b := by
  unfold pool
  refine (card_image_of_injOn ?_).trans (card_range b)
  intro a ha d hd he
  have hi := translate_inj h i (index_le c (mem_range.mp ha)) (index_le c (mem_range.mp hd)) he
  omega

lemma pool_disjoint (h : Room m k b) (i : ZMod m) {c d : Fin (2 * k)}
    (hne : c ≠ d) : Disjoint (pool b i c) (pool b i d) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨t, ht, htx⟩ := mem_image.mp hx
  obtain ⟨u, hu, hux⟩ := mem_image.mp hy
  have ht' := mem_range.mp ht
  have hu' := mem_range.mp hu
  have hi := translate_inj h i (index_le c ht') (index_le d hu') (htx.trans hux.symm)
  have hi' : b * c.val + t = b * d.val + u := by
    rw [Nat.mul_comm b c.val, Nat.mul_comm b d.val]
    exact Nat.add_right_cancel hi
  exact hne (Fin.ext (quotient_unique ht' hu' hi'))

lemma oriented (h : Room m k b) {i j : ZMod m} {c d : Fin (2 * k)}
    (hj : j ∈ pool b i c) : i ∉ pool b j d := by
  intro hi
  obtain ⟨t, ht, htj⟩ := mem_image.mp hj
  obtain ⟨u, hu, hui⟩ := mem_image.mp hi
  have he : (offset (2 * k * b) (c.val * b + t + 1) : ZMod m) +
      (offset (2 * k * b) (d.val * b + u + 1) : ZMod m) = 0 := by
    apply add_left_cancel (a := i)
    rw [← add_assoc, htj, hui, add_zero]
  have hl := pair_lt h (index_le c (mem_range.mp ht)) (index_le d (mem_range.mp hu))
  have hz := cast_unique hl (show 0 < m by omega) (by
    rw [Nat.cast_add, Nat.cast_zero]
    exact he)
  have hp := offset_strict (2 * k * b) (Nat.succ_pos (c.val * b + t))
  rw [offset_zero] at hp
  exact (Nat.ne_of_gt hp) (Nat.eq_zero_of_add_eq_zero_right hz)

lemma self_mem (k b : ℕ) (i : ZMod m) : i ∈ near k b i := by
  exact mem_image.mpr ⟨0, mem_range.mpr (Nat.succ_pos _), by simp⟩

lemma insert_pool_subset (b : ℕ) (i : ZMod m) (c : Fin (2 * k)) :
    insert i (pool b i c) ⊆ near k b i := by
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact self_mem _ _ _
  obtain ⟨t, ht, htx⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨_, mem_range.mpr (Nat.lt_succ_of_le (index_le c (mem_range.mp ht))), htx⟩

lemma pool_subset (b : ℕ) (i : ZMod m) (c : Fin (2 * k)) :
    pool b i c ⊆ near k b i :=
  fun _ hx => insert_pool_subset b i c (mem_insert_of_mem hx)

lemma near_card (h : Room m k b) (i : ZMod m) :
    (near k b i).card = 2 * k * b + 1 := by
  unfold near
  refine (card_image_of_injOn ?_).trans (card_range _)
  intro a ha d hd he
  exact translate_inj h i (Nat.le_of_lt_succ (mem_range.mp ha))
    (Nat.le_of_lt_succ (mem_range.mp hd)) he

lemma intersection_le_one (h : Room m k b) {i j : ZMod m} (hne : i ≠ j) :
    (near k b i ∩ near k b j).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨a, ha, hax⟩ := mem_image.mp (mem_inter.mp hx).1
  obtain ⟨u, hu, hux⟩ := mem_image.mp (mem_inter.mp hx).2
  obtain ⟨c, hc, hcy⟩ := mem_image.mp (mem_inter.mp hy).1
  obtain ⟨d, hd, hdy⟩ := mem_image.mp (mem_inter.mp hy).2
  have h1 := Nat.le_of_lt_succ (mem_range.mp ha)
  have h2 := Nat.le_of_lt_succ (mem_range.mp hd)
  have h3 := Nat.le_of_lt_succ (mem_range.mp hc)
  have h4 := Nat.le_of_lt_succ (mem_range.mp hu)
  have he : (offset (2 * k * b) a : ZMod m) + (offset (2 * k * b) d : ZMod m) =
      (offset (2 * k * b) c : ZMod m) + (offset (2 * k * b) u : ZMod m) := by
    linear_combination hax - hux - hcy + hdy
  rw [← Nat.cast_add, ← Nat.cast_add] at he
  have he' := cast_unique (pair_lt h h1 h2) (pair_lt h h3 h4) he
  rcases offset_unique h1 h2 h3 h4 he' with rfl | rfl
  · exact hax.symm.trans hcy
  · exact (hne (add_right_cancel (hax.trans hux.symm))).elim

lemma common_neighbor {i x y : ZMod m} (hx : x ∈ near k b i) (hy : y ∈ near k b i) :
    (near k b x ∩ near k b y).Nonempty := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hy
  refine ⟨_, mem_inter.mpr ⟨mem_image.mpr ⟨d, hd, rfl⟩, mem_image.mpr ⟨a, ha, ?_⟩⟩⟩
  abel

/-- A separated family of centers can block at most one place in a pool. -/
lemma separated_inter_le_one {i : ZMod m} {X F : Finset (ZMod m)}
    (hg : (F : Set (ZMod m)).PairwiseDisjoint (near k b))
    (hx : X ⊆ near k b i) : (X ∩ F).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hxf y hyf
  by_contra hne
  have hsep := hg (mem_inter.mp hxf).2 (mem_inter.mp hyf).2 hne
  obtain ⟨z, hz⟩ := common_neighbor (hx (mem_inter.mp hxf).1) (hx (mem_inter.mp hyf).1)
  exact disjoint_left.mp hsep (mem_inter.mp hz).1 (mem_inter.mp hz).2

lemma loss_le_one (h : Room m k b) {i j : ZMod m} (hne : i ≠ j) (c d : Fin (2 * k)) :
    (pool b i c ∩ insert j (pool b j d)).card ≤ 1 :=
  (card_le_card (inter_subset_inter (pool_subset b i c) (insert_pool_subset b j d))).trans
    (intersection_le_one h hne)

/-- The incoming sources at a point lie among the negative translates. -/
lemma source_count (k b : ℕ) (y : ZMod m) (S : Finset (ZMod m)) :
    (S.filter fun i => y ∈ near k b i).card ≤ 2 * k * b + 1 := by
  let f : ℕ → ZMod m := fun d => y - (offset (2 * k * b) d : ZMod m)
  have sub : (S.filter fun i => y ∈ near k b i) ⊆ (range (2 * k * b + 1)).image f := by
    intro i hi
    obtain ⟨d, hd, hdi⟩ := mem_image.mp (mem_filter.mp hi).2
    exact mem_image.mpr ⟨d, hd, sub_eq_iff_eq_add.mpr hdi.symm⟩
  exact (card_le_card sub).trans (card_image_le.trans_eq (card_range _))

/-- For each possible meeting point and second index, subtraction determines
the second source. -/
lemma meet_count (h : Room m k b) (i : ZMod m) (S : Finset (ZMod m)) :
    (S.filter fun j => (near k b i ∩ near k b j).Nonempty).card ≤
      (2 * k * b + 1) ^ 2 := by
  let B := near k b i ×ˢ range (2 * k * b + 1)
  let f : ZMod m × ℕ → ZMod m := fun w => w.1 - (offset (2 * k * b) w.2 : ZMod m)
  have sub : (S.filter fun j => (near k b i ∩ near k b j).Nonempty) ⊆ B.image f := by
    intro j hj
    obtain ⟨x, hx⟩ := (mem_filter.mp hj).2
    obtain ⟨d, hd, hdj⟩ := mem_image.mp (mem_inter.mp hx).2
    refine mem_image.mpr ⟨(x, d), mem_product.mpr ⟨(mem_inter.mp hx).1, hd⟩, ?_⟩
    exact sub_eq_iff_eq_add.mpr hdj.symm
  calc
    _ ≤ (B.image f).card := card_le_card sub
    _ ≤ B.card := card_image_le
    _ = _ := by simp only [B, card_product, near_card h, card_range, pow_two]

/-- Count source and color pairs, even if all colors are possible at a source. -/
lemma pool_meet_count (b : ℕ) (X : Finset (ZMod m)) (S : Finset (ZMod m × Fin (2 * k))) :
    (S.filter fun w => (X ∩ pool b w.1 w.2).Nonempty).card ≤ X.card * (2 * k * b) := by
  let B := X ×ˢ ((univ : Finset (Fin (2 * k))) ×ˢ range b)
  let f : ZMod m × Fin (2 * k) × ℕ → ZMod m × Fin (2 * k) := fun w =>
    (w.1 - (offset (2 * k * b) (w.2.1.val * b + w.2.2 + 1) : ZMod m), w.2.1)
  have sub : (S.filter fun w => (X ∩ pool b w.1 w.2).Nonempty) ⊆ B.image f := by
    rintro ⟨j, c⟩ hj
    obtain ⟨x, hx⟩ := (mem_filter.mp hj).2
    obtain ⟨t, ht, htj⟩ := mem_image.mp (mem_inter.mp hx).2
    refine mem_image.mpr ⟨(x, c, t), mem_product.mpr ⟨(mem_inter.mp hx).1,
      mem_product.mpr ⟨mem_univ _, ht⟩⟩, ?_⟩
    exact Prod.ext (sub_eq_iff_eq_add.mpr htj.symm) rfl
  calc
    _ ≤ (B.image f).card := card_le_card sub
    _ ≤ B.card := card_image_le
    _ = _ := by simp only [B, card_product, card_univ, Fintype.card_fin, card_range]

lemma spoiler_count (h : Room m k b) (i : ZMod m) (c : Fin (2 * k))
    (S : Finset (ZMod m × Fin (2 * k))) :
    (S.filter fun w => (pool b i c ∩ pool b w.1 w.2).Nonempty).card ≤ b ^ 2 * (2 * k) := by
  refine (pool_meet_count b (pool b i c) S).trans_eq ?_
  rw [pool_card h]
  ring

end Retain.Pool.Offsets

open Finset Retain.Pool.Offsets in
theorem matching_retention_cyclic_pools {m k b : ℕ} (h : Room m k b) :
    (∀ (i : ZMod m) (c : Fin (2 * k)), (pool b i c).card = b) ∧
    (∀ (i : ZMod m) (c d : Fin (2 * k)), c ≠ d → Disjoint (pool b i c) (pool b i d)) ∧
    (∀ (i j : ZMod m) (c d : Fin (2 * k)), j ∈ pool b i c → i ∉ pool b j d) ∧
    (∀ (i : ZMod m) (c : Fin (2 * k)), insert i (pool b i c) ⊆ near k b i) ∧
    (∀ i : ZMod m, (near k b i).card = 2 * k * b + 1) ∧
    (∀ i j : ZMod m, i ≠ j → (near k b i ∩ near k b j).card ≤ 1) ∧
    (∀ i x y : ZMod m, x ∈ near k b i → y ∈ near k b i →
      (near k b x ∩ near k b y).Nonempty) ∧
    (∀ (y : ZMod m) (S : Finset (ZMod m)),
      (S.filter fun i => y ∈ near k b i).card ≤ 2 * k * b + 1) ∧
    (∀ (i : ZMod m) (S : Finset (ZMod m)),
      (S.filter fun j => (near k b i ∩ near k b j).Nonempty).card ≤ (2 * k * b + 1) ^ 2) ∧
    (∀ (i : ZMod m) (c : Fin (2 * k)) (S : Finset (ZMod m × Fin (2 * k))),
      (S.filter fun w => (pool b i c ∩ pool b w.1 w.2).Nonempty).card ≤ b ^ 2 * (2 * k)) := by
  exact ⟨pool_card h, fun i _ _ hne => pool_disjoint h i hne, fun _ _ _ _ hj => oriented h hj,
    insert_pool_subset b, near_card h, fun _ _ hne => intersection_le_one h hne,
    fun _ _ _ hx hy => common_neighbor hx hy, source_count k b, meet_count h, spoiler_count h⟩


namespace Retain.Pool

open Finset

/-- A layout specifies the pool at each label and color. The set near i
includes i itself. Two distinct labels have at most one common neighbor. -/
structure Layout (ι V : Type) [DecidableEq ι] [DecidableEq V] [Fintype ι] [Fintype V]
    (k q : ℕ) where
  paint : Paint V k
  positive : 0 < k
  route : ι → Fin (2*k) → Finset ι
  near : ι → Finset ι
  capacity : ∀ i c, (route i c).card + 1 = 2*q
  oriented : ∀ i j c d, j ∈ route i c → i ∉ route j d
  separate : ∀ i c d, c ≠ d → Disjoint (route i c) (route i d)
  localize : ∀ i c, insert i (route i c) ⊆ near i
  size : ∀ i, (near i).card = 2*k*(2*q-1)+1
  into : ∀ y, (univ.filter fun i => y ∈ near i).card ≤ 2*k*(2*q-1)+1
  crossings : ∀ i, ∀ c, ((univ : Finset (ι × Fin (2*k))).filter
    fun w => (route i c ∩ route w.1 w.2).Nonempty).card ≤ (2*q-1)^2*(2*k)
  collisions : ∀ i, (univ.filter fun j => (near i ∩ near j).Nonempty).card ≤
    (2*k*(2*q-1)+1)^2
  overlap : ∀ i j, i ≠ j → (near i ∩ near j).card ≤ 1
  common : ∀ i x y, x ∈ near i → y ∈ near i → (near x ∩ near y).Nonempty

namespace Layout

variable {ι V : Type} [DecidableEq ι] [DecidableEq V] [Fintype ι] [Fintype V]
    {k q p : ℕ} (D : Layout ι V k q)

def block (V : Type) [Fintype V] (i : ι) := ({i} : Finset ι) ×ˢ (univ : Finset V)

lemma first {i : ι} {a : ι × V} (ha : a ∈ block V i) : a.1 = i :=
  mem_singleton.mp (mem_product.mp ha).1

lemma second_inj {i : ι} {S : Finset (ι × V)} (hs : S ⊆ block V i) :
    Set.InjOn Prod.snd (S : Set (ι × V)) := by
  intro a ha b hb h
  exact Prod.ext ((first (hs ha)).trans (first (hs hb)).symm) h

lemma second_disjoint {i : ι} {S T : Finset (ι × V)}
    (hs : S ⊆ block V i) (ht : T ⊆ block V i) (hd : Disjoint S T) :
    Disjoint (S.image Prod.snd) (T.image Prod.snd) := by
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,he⟩ := mem_image.mp hx'
  have h : b = a := Prod.ext ((first (ht hb)).trans (first (hs ha)).symm) he
  exact disjoint_left.mp hd ha (h ▸ hb)

def scheme : Scheme (ι × V) ι k q where
  part := block V
  pool i A := D.route i (D.paint.tag (A.image Prod.snd))
  positive := D.positive
  width := by intro i; simp [block,D.paint.size]
  apart := by
    intro i j hij
    exact disjoint_left.mpr fun _ ha hb => hij ((first ha).symm.trans (first hb))
  capacity := fun i _ => D.capacity i _
  oriented := fun i j _ _ => D.oriented i j _ _
  opposite := by
    intro i A C ha hc h1 h2 hd
    have e := D.paint.opposite ((card_image_of_injOn (second_inj ha)).trans h1)
      ((card_image_of_injOn (second_inj hc)).trans h2) (second_disjoint ha hc hd)
    exact congrArg (D.route i) e

lemma in_part (x : ι × V) : x ∈ D.scheme.part x.1 :=
  mem_product.mpr ⟨mem_singleton_self _,mem_univ _⟩

lemma pool_near (i : ι) (S : Finset (ι × V)) :
    insert i (D.scheme.pool i S) ⊆ D.near i :=
  D.localize i _

lemma distinct_guards {i : ι} {v : ι × V} (hv : v ∈ D.scheme.part i)
    {g h : Finset (ι × V)}
    (hg : g ⊆ D.scheme.part i) (hh : h ⊆ D.scheme.part i)
    (h₁ : v ∉ g) (h₂ : v ∉ h) (c₁ : g.card + 1 = k) (c₂ : h.card + 1 = k)
    (hd : Disjoint g h) :
    Disjoint (D.scheme.pool i (insert v g)) (D.scheme.pool i (insert v h)) := by
  apply D.separate
  rw [image_insert,image_insert]
  apply D.paint.neighbors_differ _ _ (second_disjoint hg hh hd)
  · refine ⟨?_,by rw [card_image_of_injOn (second_inj hg),c₁]⟩
    rintro h
    obtain ⟨a,ha,e⟩ := mem_image.mp h
    have eq : a = v := Prod.ext ((first (hg ha)).trans (first hv).symm) e
    exact h₁ (eq ▸ ha)
  · refine ⟨?_,by rw [card_image_of_injOn (second_inj hh),c₂]⟩
    rintro h
    obtain ⟨a,ha,e⟩ := mem_image.mp h
    have eq : a = v := Prod.ext ((first (hh ha)).trans (first hv).symm) e
    exact h₂ (eq ▸ ha)

def Good (S : Finset ι) : Prop := (S : Set ι).PairwiseDisjoint D.near

lemma good_inter {S : Finset ι} (hg : D.Good S) (i : ι) :
    (D.near i ∩ S).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨hai,has⟩ := mem_inter.mp ha
  obtain ⟨hbi,hbs⟩ := mem_inter.mp hb
  by_contra h
  obtain ⟨c,hc⟩ := D.common i a b hai hbi
  exact disjoint_left.mp (hg has hbs h) (mem_inter.mp hc).1 (mem_inter.mp hc).2

lemma loss_le (X : Finset (ι × V)) {i j : ι} (hne : i ≠ j) :
    (D.scheme.loss X i j).card ≤ 1 := by
  refine (card_le_card ?_).trans (D.overlap i j hne)
  exact inter_subset_inter ((subset_insert _ _).trans (D.pool_near i _)) (D.pool_near j _)

def Saturated (p : ℕ) (H : Finset (Finset (ι × V))) : Prop :=
  D.scheme.old ⊆ H ∧ (∀ a ∈ H, a.Nonempty) ∧ (∀ a ∈ H, 3 ≤ a.card) ∧
    ¬ Pack H univ (p+1) ∧ ∀ X ⊆ (univ : Finset (ι × V)),
      ¬ Pack H X 1 → Pack H (univ \ X) p

lemma saturate (hm : Fintype.card ι = p*(q+1)+q) (hk : 3 ≤ k) :
    ∃ H, D.Saturated p H := by
  obtain ⟨H,hs,hn,hp,ht⟩ := Budget.close D.scheme.old_nonempty
    (D.scheme.old_upper hm) (D.scheme.old_lower hm)
  refine ⟨H,hs,hn,?_,hp,ht⟩
  intro a ha
  have he : Pack H a 1 := extend ha (hn _ ha) (Subset.refl a) pack_zero
  exact hk.trans ((Nat.le_mul_of_pos_left k (Nat.succ_pos _)).trans
    (D.scheme.physical_minimum hm hs hn hp he))


def pressure (z i : ι) (c : Fin (2*k)) (Y : Finset (ι × V)) :=
  (univ.erase z).filter fun j => (D.scheme.mask Y j).card = k ∧
    (D.route i c ∩ insert j (D.scheme.demand Y j)).Nonempty

def Quiet (z : ι) (Y : Finset (ι × V)) : Prop :=
  (D.scheme.full Y).card = q ∧ D.Good (D.scheme.full Y) ∧
    ∀ i c, (D.pressure z i c Y).card + 3 ≤ q

lemma complement_demand {Y : Finset (ι × V)} {j : ι}
    (hh : (D.scheme.mask (univ \ Y) j).card = k) :
    D.scheme.demand (univ \ Y) j = D.scheme.demand Y j := by
  have h := D.scheme.complement_sum Y j
  have h' : (D.scheme.mask Y j).card = k := by omega
  exact D.scheme.opposite j _ _ inter_subset_right inter_subset_right hh h'
    (Disjoint.mono inter_subset_left inter_subset_left disjoint_sdiff_self_left)

lemma quiet_pack {Y : Finset (ι × V)} {z : ι} (hm : Fintype.card ι = p*(q+1)+q)
    (hy : D.Quiet z Y) : Pack D.scheme.old (univ \ Y) p := by
  let X := univ \ Y
  let T := univ.filter fun i => (D.scheme.mask X i).card = k
  have ht : ∀ i, i ∈ T ↔ (D.scheme.mask X i).card = k := by simp [T]
  have ha : (D.scheme.active X).card = p*(q+1) := by
    have h := D.scheme.complement_count (univ \ Y)
    rw [Finset.sdiff_sdiff_eq_self (subset_univ _),hy.1,hm] at h
    unfold X
    omega
  apply D.scheme.pack_sparse (r := 1) ha ht
  · intro i _ j hj
    exact D.loss_le X (mem_erase.mp (mem_filter.mp hj).1).1.symm
  intro i _
  let c := D.paint.tag ((D.scheme.mask X i).image Prod.snd)
  have h1 : (D.scheme.demand X i \ D.scheme.active X).card ≤ 1 := by
    refine (card_le_card ?_).trans (D.good_inter hy.2.1 i)
    intro j hj
    obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
    refine mem_inter.mpr ⟨D.pool_near i _ (mem_insert_of_mem hj),?_⟩
    have h := D.scheme.complement_full X
    rw [show univ \ X = Y from Finset.sdiff_sdiff_eq_self (subset_univ _)] at h
    rw [h]
    exact mem_sdiff.mpr ⟨mem_univ _,hn⟩
  have h2 : (D.scheme.spoilers X T i).card ≤ (D.pressure z i c Y).card + 1 := by
    refine (card_le_card ?_).trans (card_insert_le z (D.pressure z i c Y))
    intro j hj
    by_cases hz : j = z
    · exact mem_insert.mpr (Or.inl hz)
    obtain ⟨hj,hpos⟩ := mem_filter.mp hj
    have he := (ht j).mp (mem_erase.mp hj).2
    have he' := D.scheme.complement_sum Y j
    change (D.scheme.mask (univ \ Y) j).card = k at he
    refine mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hz,mem_univ _⟩,
      by omega,?_⟩)
    rw [← D.complement_demand he]
    exact card_pos.mp hpos
  have h3 := hy.2.2 i c
  omega

lemma quiet_insert {v : ι × V} {Y : Finset (ι × V)} {z : ι}
    (hv : v ∈ D.scheme.part z)
    (hk : (D.scheme.mask Y z).card < k) (hy : D.Quiet z Y) :
    D.Quiet z (insert v Y) := by
  have hf : D.scheme.full (insert v Y) = D.scheme.full Y := by
    ext j
    rw [D.scheme.mem_full,D.scheme.mem_full]
    by_cases h : j = z
    · subst j
      rw [D.scheme.mask_insert_at hv]
      have h' := card_insert_le v (D.scheme.mask Y z)
      omega
    · rw [D.scheme.mask_insert_off hv h]
  refine ⟨(congrArg Finset.card hf).trans hy.1, by rw [hf]; exact hy.2.1, ?_⟩
  intro i c
  have he : D.pressure z i c (insert v Y) = D.pressure z i c Y := by
    apply filter_congr
    intro j hj
    unfold Scheme.demand
    rw [D.scheme.mask_insert_off hv (mem_erase.mp hj).1]
  rw [he]
  exact hy.2.2 i c

lemma independent {H : Finset (Finset (ι × V))} {Y : Finset (ι × V)} {z : ι}
    (hm : Fintype.card ι = p*(q+1)+q) (hs : D.Saturated p H) (hy : D.Quiet z Y) :
    ¬ Pack H Y 1 := by
  intro h
  have hp : Pack H (univ \ Y) p := change_edges (D.quiet_pack hm hy) (fun _ he _ => hs.1 he)
  exact hs.2.2.2.1 (grow (join_pack hs.2.1 hp h disjoint_sdiff_self_left) (subset_univ _))

lemma trace_iff {H : Finset (Finset (ι × V))} {v : ι × V}
    {Y : Finset (ι × V)} {z : ι}
    (hm : Fintype.card ι = p*(q+1)+q) (hs : D.Saturated p H)
    (hv : v ∈ D.scheme.part z) (hn : v ∉ Y)
    (hk : (D.scheme.mask Y z).card ≤ k) (hy : D.Quiet z Y) :
    Y ∈ Guard.traces H (univ.erase v) v ↔ (D.scheme.mask Y z).card = k := by
  constructor
  · intro h
    by_contra he
    exact D.independent hm hs (D.quiet_insert hv (lt_of_le_of_ne hk he) hy)
      (mem_filter.mp h).2.2
  intro he
  refine mem_filter.mpr ⟨mem_powerset.mpr (fun a ha => mem_erase.mpr ⟨fun e => hn (e ▸ ha),mem_univ _⟩),
    D.independent hm hs hy,?_⟩
  have hz : z ∉ D.scheme.full Y := fun h => (D.scheme.mem_full.mp h).ne he.symm
  have hc : (insert z (D.scheme.full Y)).card = q+1 := by rw [card_insert_of_notMem hz,hy.1]
  have hf : insert z (D.scheme.full Y) ⊆ D.scheme.full (insert v Y) := by
    intro i hi
    apply D.scheme.mem_full.mpr
    rcases mem_insert.mp hi with h | h
    · subst i
      have hv' : v ∉ D.scheme.mask Y z := fun h => hn (mem_inter.mp h).1
      rw [D.scheme.mask_insert_at hv,card_insert_of_notMem hv',he]
      omega
    · have hiz : i ≠ z := fun he => hz (he ▸ h)
      rw [D.scheme.mask_insert_off hv hiz Y]
      exact D.scheme.mem_full.mp h
  have h : insert v Y ∈ H := hs.1 (D.scheme.mem_old.mpr ⟨_,D.scheme.full_cert hf hc⟩)
  exact extend h (hs.2.1 _ h) (Subset.refl _) pack_zero

end Layout
end Retain.Pool

namespace Retain.Pool

open Offsets

def cyclic {V : Type} [Fintype V] [DecidableEq V] {m k q : ℕ} [NeZero m]
    (P : Paint V k) (hk : 0 < k) (hq : 0 < q) (h : Room m k (2*q-1)) :
    Layout (ZMod m) V k q where
  paint := P
  positive := hk
  route := pool (2*q-1)
  near := near k (2*q-1)
  capacity := by intro i c; rw [pool_card h]; omega
  oriented := fun _ _ _ _ hj => Offsets.oriented h hj
  separate := fun i _ _ hne => pool_disjoint h i hne
  localize := insert_pool_subset _
  size := near_card h
  into := fun y => source_count _ _ y _
  crossings := fun i c => spoiler_count h i c _
  collisions := fun i => meet_count h i _
  overlap := fun _ _ hne => intersection_le_one h hne
  common := fun _ _ _ hx hy => common_neighbor hx hy

end Retain.Pool

open Finset Retain Retain.Pool in
theorem matching_retention_cyclic_layout
    (t k m : ℕ) [NeZero m] (ht : 2^(t+1) = k) (hk : 1024 ≤ k)
    (hm : m = k^5 * 21 + 20) :
    ∃ (D : Layout (ZMod m) (Bits t) k 20)
      (H : Finset (Finset (ZMod m × Bits t))), D.Saturated (k^5) H ∧
      ∀ (v : ZMod m × Bits t) (Y : Finset (ZMod m × Bits t)), v ∉ Y →
        (D.scheme.mask Y v.1).card ≤ k → D.Quiet v.1 Y →
        (Y ∈ Guard.traces H (univ.erase v) v ↔ (D.scheme.mask Y v.1).card = k) := by
  have hc : Nonempty (Paint (Bits t) k) := ht ▸ matching_retention_guard_coloring t
  obtain ⟨P⟩ := hc
  let D := cyclic (q := 20) (m := m) P (by omega) (by decide)
    (Offsets.room_39 hk (by rw [Nat.mul_comm 21]; omega))
  have hcard : Fintype.card (ZMod m) = k^5 * (20+1)+20 := (ZMod.card m).trans hm
  obtain ⟨H,hH⟩ := D.saturate hcard (by omega)
  exact ⟨D,H,hH,fun v _ hn hh hy => D.trace_iff hcard hH (D.in_part v) hn hh hy⟩

namespace Retain.Sampling
open Finset

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]

def box (A E : ι → Finset α) (S : Finset ι) :=
  Fintype.piFinset fun i => if i ∈ S then E i else A i

lemma box_estimate (A E : ι → Finset α) (d : ℕ) (w : ι → ℕ)
    (h : ∀ i, d * (E i).card ≤ w i * (A i).card) (S : Finset ι) :
    d^S.card * (box A E S).card ≤ (∏ i ∈ S, w i) * (Fintype.piFinset A).card := by
  have hp : (∏ i, if i ∈ S then d else 1) = d^S.card := by
    rw [prod_ite_mem_eq S (fun _ => d),prod_const]
  unfold box
  rw [← hp,Fintype.card_piFinset,Fintype.card_piFinset,← prod_ite_mem_eq S w,
    ← prod_mul_distrib,← prod_mul_distrib]
  apply prod_le_prod' 
  intro i _
  by_cases hi : i ∈ S
  · simpa only [if_pos hi] using h i
  · simp only [if_neg hi,le_refl]

lemma selected {S : Finset ι} {r : ℕ} (h : r ≤ S.card) :
    ∃ f : Fin r → ι, Function.Injective f ∧ ∀ a, f a ∈ S := by
  obtain ⟨T,hT,hc⟩ := exists_subset_card_eq h
  let e := Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans hc)
  exact ⟨fun i => (e.symm i).val, Subtype.val_injective.comp e.symm.injective,
    fun i => hT (e.symm i).property⟩

end Retain.Sampling

open Finset Retain.Sampling in
theorem matching_retention_spoiler_tail {ι α : Type} [Fintype ι]
    [DecidableEq ι] [DecidableEq α] (A E : ι → Finset α) (d r : ℕ) (w : ι → ℕ)
    (h : ∀ i, d * (E i).card ≤ w i * (A i).card) :
    d^r * ((Fintype.piFinset A).filter (fun x =>
      r ≤ (univ.filter fun i => x i ∈ E i).card)).card ≤
      (∑ i, w i)^r * (Fintype.piFinset A).card := by
  classical
  let F := Fintype.piFinset fun _ : Fin r => (univ : Finset ι)
  let J := F.filter Function.Injective
  let B := fun f : Fin r → ι => box A E (univ.image f)
  have hsub : ((Fintype.piFinset A).filter (fun x =>
      r ≤ (univ.filter fun i => x i ∈ E i).card)) ⊆ J.biUnion B := by
    intro x hx
    obtain ⟨ha,he⟩ := mem_filter.mp hx
    obtain ⟨f,hf,ht⟩ := selected he
    refine mem_biUnion.mpr ⟨f,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
      (fun _ => mem_univ _),hf⟩,Fintype.mem_piFinset.mpr ?_⟩
    intro i
    by_cases hi : i ∈ univ.image f
    · rw [if_pos hi]
      obtain ⟨a,_,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp (ht a)).2
    · rw [if_neg hi]
      exact Fintype.mem_piFinset.mp ha i
  rw [sum_pow',sum_mul]
  refine le_trans (Nat.mul_le_mul_left (d^r)
    ((card_le_card hsub).trans card_biUnion_le)) ?_
  rw [Finset.mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset (filter_subset Function.Injective F))
  apply sum_le_sum
  intro f hf
  have hi := (mem_filter.mp hf).2
  have hh := box_estimate A E d w h (univ.image f)
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin,prod_image hi.injOn] at hh
  exact hh

namespace Retain.Pool.Layout
open Finset

variable {ι V : Type} [DecidableEq ι] [DecidableEq V] [Fintype ι] [Fintype V]
  {k : ℕ} (D : Layout ι V k 20)

/-- Colors at j whose pools intersect the pool at i of color c. -/
def meets (i : ι) (c : Fin (2*k)) (j : ι) : Finset (Fin (2*k)) :=
  univ.filter fun d => (D.route i c ∩ D.route j d).Nonempty

lemma meets_sum (i : ι) (c : Fin (2*k)) :
    ∑ j, (D.meets i c j).card ≤ 39^2 * (2*k) := by
  have h := D.crossings i c
  simp only [meets,card_filter,Fintype.sum_prod_type] at h ⊢
  exact h

def weight (i : ι) (c : Fin (2*k)) (j : ι) : ℕ :=
  (if j ∈ D.route i c then 2*(k+1) else 0) + 2*(D.meets i c j).card

lemma total_weight (i : ι) (c : Fin (2*k)) :
    ∑ j, D.weight i c j ≤ (k+1)*8192 := by
  unfold weight
  rw [sum_add_distrib,← sum_filter,← Finset.mul_sum]
  have h : univ.filter (fun j => j ∈ D.route i c) = D.route i c := by ext; simp
  rw [h,sum_const,smul_eq_mul,show (D.route i c).card = 39 by have := D.capacity i c; omega]
  have hm := D.meets_sum i c
  rw [← Finset.mul_sum]
  omega

def event (i : ι) (c : Fin (2*k)) (J : Finset ι) (j : ι) : Finset (Finset V) :=
  if j ∈ J then
    if j ∈ D.route i c then univ.powersetCard k
    else (D.meets i c j).biUnion D.paint.layer
  else ∅

lemma mem_event (i : ι) (c : Fin (2*k)) {J : Finset ι} {j : ι} (hj : j ∈ J)
    {Y : Finset V} (hy : Y.card = k)
    (hm : (D.route i c ∩ insert j (D.route j (D.paint.tag Y))).Nonempty) :
    Y ∈ D.event i c J j := by
  rw [event, if_pos hj]
  by_cases h : j ∈ D.route i c
  · rw [if_pos h]
    exact mem_powersetCard.mpr ⟨subset_univ _,hy⟩
  · rw [if_neg h]
    obtain ⟨a,ha⟩ := hm
    obtain ⟨h₁,h₂⟩ := mem_inter.mp ha
    have he : a ≠ j := fun eq => h (eq ▸ h₁)
    exact mem_biUnion.mpr ⟨D.paint.tag Y, mem_filter.mpr ⟨mem_univ _, a,
      mem_inter.mpr ⟨h₁,(mem_insert.mp h₂).resolve_left he⟩⟩,
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hy⟩,rfl⟩⟩

lemma event_bound (i : ι) (c : Fin (2*k)) (J : Finset ι) (A : ι → Finset (Finset V))
    (hA : ∀ j ∈ J, A j = Paint.small V k) (u : ℕ) (hu : u^2 ≤ k+1) (j : ι) :
    (u*(k+1)) * (D.event i c J j).card ≤ D.weight i c j * (A j).card := by
  by_cases hj : j ∈ J
  · rw [hA j hj,event,if_pos hj,weight]
    by_cases hm : j ∈ D.route i c
    · rw [if_pos hm,if_pos hm]
      refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      have h := Nat.mul_le_mul_left (k+1) (D.paint.tie_bound u hu)
      linarith only [h]
    · rw [if_neg hm,if_neg hm,zero_add]
      refine le_trans (Nat.mul_le_mul_left _ card_biUnion_le) ?_
      rw [Finset.mul_sum]
      have h := sum_le_sum (s := D.meets i c j)
        (fun d _ => D.paint.color_bound u hu D.positive d)
      rw [sum_const,smul_eq_mul] at h
      refine h.trans_eq ?_
      ring
  · simp [event,hj]

def many (i : ι) (c : Fin (2*k)) (J : Finset ι) (A : ι → Finset (Finset V)) (r : ℕ) :=
  (Fintype.piFinset A).filter fun x =>
    r ≤ (univ.filter fun j => x j ∈ D.event i c J j).card

lemma many_bound (i : ι) (c : Fin (2*k)) (J : Finset ι) (A : ι → Finset (Finset V))
    (hA : ∀ j ∈ J, A j = Paint.small V k) (u r : ℕ) (hu : u^2 ≤ k+1) :
    u^r * (D.many i c J A r).card ≤ 8192^r * (Fintype.piFinset A).card := by
  have h := matching_retention_spoiler_tail A (D.event i c J) (u*(k+1)) r
    (D.weight i c) (D.event_bound i c J A hA u hu)
  have h' := h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (D.total_weight i c) r))
  rw [mul_pow,mul_pow] at h'
  apply le_of_mul_le_mul_left _ (show 0 < (k+1)^r by positivity)
  rw [← Nat.mul_assoc, Nat.mul_comm ((k+1)^r), ← Nat.mul_assoc]
  exact h'

def overloaded (J : Finset ι) (A : ι → Finset (Finset V)) (r : ℕ) :=
  (univ : Finset (ι × Fin (2*k))).biUnion fun w => D.many w.1 w.2 J A r

end Retain.Pool.Layout

open Finset Retain.Pool in
theorem matching_retention_pool_pressure {ι V : Type}
    [DecidableEq ι] [DecidableEq V] [Fintype ι] [Fintype V]
    {k : ℕ} (D : Layout ι V k 20) (J : Finset ι) (A : ι → Finset (Finset V))
    (hA : ∀ j ∈ J, A j = Paint.small V k) (u r : ℕ) (hu : u^2 ≤ k+1) :
    u^r * (D.overloaded J A r).card ≤
      (Fintype.card ι * (2*k)) * (8192^r * (Fintype.piFinset A).card) := by
  unfold Layout.overloaded
  refine le_trans (Nat.mul_le_mul_left _ card_biUnion_le) ?_
  rw [Finset.mul_sum]
  have h := sum_le_sum (s := (univ : Finset (ι × Fin (2*k))))
    (fun w _ => D.many_bound w.1 w.2 J A hA u r hu)
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin] at h
  exact h

namespace Retain.Pool.Layout
open Finset

variable {ι V : Type} [DecidableEq ι] [DecidableEq V] [Fintype ι] [Fintype V]
  {k p : ℕ} (D : Layout ι V k 20)

def shortEvent (J : Finset ι) (j : ι) : Finset (Finset V) :=
  if j ∈ J then Paint.short V k else ∅

def shortRows (J : Finset ι) (A : ι → Finset (Finset V)) (k : ℕ) :=
  (Fintype.piFinset A).filter fun x =>
    1 ≤ (univ.filter fun j => x j ∈ shortEvent (k := k) J j).card

include D in
lemma short_rows_bound (hk : 1024 ≤ k) (hev : Even k) (J : Finset ι)
    (A : ι → Finset (Finset V)) (hA : ∀ j ∈ J, A j = Paint.small V k) :
    k^8 * (shortRows J A k).card ≤ (Fintype.card ι * 2) * (Fintype.piFinset A).card := by
  have he : ∀ j, k^8 * (shortEvent (V := V) (k := k) J j).card ≤ 2 * (A j).card := by
    intro j
    by_cases hj : j ∈ J
    · rw [shortEvent,if_pos hj,hA j hj]
      exact D.paint.short_bound hk hev
    · simp [shortEvent,hj]
  have h := matching_retention_spoiler_tail A _ (k^8) 1 (fun _ => 2) he
  rw [sum_const,smul_eq_mul,card_univ,pow_one,pow_one] at h
  exact h

def exceptional (J : Finset ι) (A : ι → Finset (Finset V)) :=
  D.overloaded J A 18 ∪ shortRows J A k

lemma exceptional_bound (hk : 1024 ≤ k) (hev : Even k) (u : ℕ) (hu : u^2 = k)
    (J : Finset ι) (A : ι → Finset (Finset V)) (hA : ∀ j ∈ J, A j = Paint.small V k) :
    k^9 * (D.exceptional J A).card ≤
      (Fintype.card ι * (2*k)) * (8192^18 + 1) * (Fintype.piFinset A).card := by
  have hu' : u^18 = k^9 := by rw [← hu,← pow_mul]
  have h1 := matching_retention_pool_pressure D J A hA u 18 (by omega)
  rw [hu'] at h1
  have h2 := Nat.mul_le_mul_left k (D.short_rows_bound hk hev J A hA)
  unfold exceptional
  refine le_trans (Nat.mul_le_mul_left _ (card_union_le _ _)) ?_
  linarith only [h1,h2]

def assemble (x : ι → Finset V) : Finset (ι × V) :=
  univ.filter fun a => a.2 ∈ x a.1

@[simp] lemma mem_assemble {x : ι → Finset V} {a : ι × V} :
    a ∈ assemble x ↔ a.2 ∈ x a.1 := by simp [assemble]

lemma mask_project (x : ι → Finset V) (i : ι) :
    (D.scheme.mask (assemble x) i).image Prod.snd = x i := by
  ext a
  constructor
  · intro h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    obtain ⟨h1,h2⟩ := mem_inter.mp hb
    have h := mem_assemble.mp h1
    rwa [first h2] at h
  · intro h
    exact mem_image.mpr ⟨(i,a),mem_inter.mpr ⟨mem_assemble.mpr h,
      mem_product.mpr ⟨mem_singleton_self _,mem_univ _⟩⟩,rfl⟩

lemma mask_size (x : ι → Finset V) (i : ι) :
    (D.scheme.mask (assemble x) i).card = (x i).card := by
  rw [← D.mask_project x i]
  exact (card_image_of_injOn (second_inj (i := i) inter_subset_right)).symm

lemma route_mask (x : ι → Finset V) (i : ι) :
    D.scheme.demand (assemble x) i = D.route i (D.paint.tag (x i)) :=
  congrArg (fun Y => D.route i (D.paint.tag Y)) (D.mask_project x i)

def exterior (V : Type) [DecidableEq V] [Fintype V] (k : ℕ) (z : ι) (F : Finset ι)
    (S : Finset V) (i : ι) : Finset (Finset V) :=
  if i = z then {S} else if i ∈ F then univ.powerset.filter (fun X => k < X.card)
    else Paint.small V k

lemma exterior_small (z : ι) (F : Finset ι) (S : Finset V) (j : ι)
    (hj : j ∈ univ \ insert z F) :
    exterior V k z F S j = Paint.small V k := by
  have h : j ≠ z ∧ j ∉ F := by simpa [not_or] using hj
  simp [exterior,h.1,h.2]

lemma exterior_spec {z : ι} {F : Finset ι} (hz : z ∉ F) {S : Finset V}
    (hs : S.card ≤ k) {x : ι → Finset V}
    (hx : x ∈ Fintype.piFinset (exterior V k z F S)) :
    x z = S ∧ D.scheme.full (assemble x) = F := by
  have h : x z = S := by simpa [exterior] using Fintype.mem_piFinset.mp hx z
  refine ⟨h,?_⟩
  ext j
  rw [D.scheme.mem_full,D.mask_size]
  by_cases he : j = z
  · subst j
    simp [h,hz,hs.not_gt]
  have hm := Fintype.mem_piFinset.mp hx j
  by_cases hj : j ∈ F
  · simp only [exterior,if_neg he,if_pos hj] at hm
    exact iff_of_true (mem_filter.mp hm).2 hj
  · simp only [exterior,if_neg he,if_neg hj] at hm
    exact iff_of_false (Nat.not_lt.mpr (mem_filter.mp hm).2) hj

lemma typical {J : Finset ι} {A : ι → Finset (Finset V)} {x : ι → Finset V}
    (hx : x ∈ Fintype.piFinset A) (hg : x ∉ D.exceptional J A)
    {j : ι} (hj : j ∈ J) :
    k < 2*(x j).card := by
  by_contra! he
  apply hg
  apply mem_union_right
  refine mem_filter.mpr ⟨hx,card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
  rw [shortEvent,if_pos hj]
  exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),he⟩

lemma low_pressure {z : ι} {F : Finset ι}
    {A : ι → Finset (Finset V)} {x : ι → Finset V}
    (hx : x ∈ Fintype.piFinset A) (hg : x ∉ D.exceptional (univ \ insert z F) A)
    (hf : D.scheme.full (assemble x) = F) (i : ι) (c : Fin (2*k)) :
    (D.pressure z i c (assemble x)).card + 3 ≤ 20 := by
  by_contra hh
  apply hg
  apply mem_union_left
  refine mem_biUnion.mpr ⟨(i,c),mem_univ _,mem_filter.mpr ⟨hx,?_⟩⟩
  refine le_trans (show 18 ≤ (D.pressure z i c (assemble x)).card by omega)
    (card_le_card ?_)
  intro j hj
  obtain ⟨hz,hk,hm⟩ := mem_filter.mp hj
  have hn : j ∉ F := by rw [← hf,D.scheme.mem_full,hk]; exact lt_irrefl _
  have h : j ∈ univ \ insert z F :=
    mem_sdiff.mpr ⟨mem_univ _,fun ht => (mem_insert.mp ht).elim (mem_erase.mp hz).1 hn⟩
  rw [D.mask_size] at hk
  rw [D.route_mask] at hm
  exact mem_filter.mpr ⟨mem_univ _,D.mem_event i c h hk hm⟩

def Regular (z : ι) (Y : Finset (ι × V)) : Prop :=
  D.Quiet z Y ∧ ∀ j, j ≠ z → k < 2*(D.scheme.mask Y j).card

lemma regular_of_not_exceptional {z : ι} {F : Finset ι} (hz : z ∉ F)
    (hc : F.card = 20) (hg : D.Good F) {S : Finset V} (hs : S.card ≤ k)
    {x : ι → Finset V} (hx : x ∈ Fintype.piFinset (exterior V k z F S))
    (hn : x ∉ D.exceptional (univ \ insert z F) (exterior V k z F S)) :
    D.Regular z (assemble x) := by
  obtain ⟨_,hf⟩ := D.exterior_spec hz hs hx
  refine ⟨⟨(congrArg Finset.card hf).trans hc,
    by rw [hf]; exact hg, D.low_pressure hx hn hf⟩,?_⟩
  intro j hj
  by_cases h : j ∈ F
  · have h1 := D.scheme.mem_full.mp (show j ∈ D.scheme.full (assemble x) by rwa [hf])
    omega
  · rw [D.mask_size]
    exact D.typical hx hn (mem_sdiff.mpr ⟨mem_univ _,
      fun ht => (mem_insert.mp ht).elim hj h⟩)

end Retain.Pool.Layout

open Finset Retain Retain.Pool Retain.Pool.Layout in
theorem matching_retention_regular_fiber {ι V : Type}
    [DecidableEq ι] [DecidableEq V] [Fintype ι] [Fintype V]
    {k p u : ℕ} (D : Layout ι V k 20) (H : Finset (Finset (ι × V)))
    (hk : 1024 ≤ k) (hev : Even k) (hu : u^2 = k)
    (hm : Fintype.card ι = p*21+20) (hs : D.Saturated p H)
    (v : ι × V) (F : Finset ι) (hz : v.1 ∉ F) (hc : F.card = 20) (hg : D.Good F)
    (S : Finset V) (hv : v.2 ∉ S) (ht : S.card ≤ k) :
    let A := Fintype.piFinset (exterior V k v.1 F S)
    ∃ B ⊆ A,
      k^9 * B.card ≤ (Fintype.card ι * (2*k)) * (8192^18 + 1) * A.card ∧
      ∀ x ∈ A, x ∉ B → D.Regular v.1 (assemble x) ∧
        (assemble x ∈ Guard.traces H (univ.erase v) v ↔ S.card = k) := by
  let J := univ \ insert v.1 F
  let A := exterior V k v.1 F S
  let B := D.exceptional J A
  refine ⟨Fintype.piFinset A ∩ B,inter_subset_left,?_,?_⟩
  · exact (Nat.mul_le_mul_left _ (card_le_card inter_subset_right)).trans
      (D.exceptional_bound hk hev u hu J A (exterior_small _ _ _))
  intro x hx hn
  have hn' : x ∉ B := fun hb => hn (mem_inter.mpr ⟨hx,hb⟩)
  have hr := D.regular_of_not_exceptional hz hc hg ht hx hn'
  have he := (D.exterior_spec hz ht hx).1
  have hv' : v ∉ assemble x := fun h => hv (he ▸ mem_assemble.mp h)
  have hx' : (D.scheme.mask (assemble x) v.1).card = S.card := by rw [D.mask_size,he]
  refine ⟨hr,?_⟩
  rw [D.trace_iff hm hs (D.in_part v) hv' (hx'.le.trans ht) hr.1,hx']
