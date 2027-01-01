import AFTD.Prelude
import AFTD.Kb.Tcs.UlamMaskedSelection
import AFTD.Kb.Tcs.UlamTwoSidedLoss
import AFTD.Kb.Tcs.UlamSpreadOrdersLoss
import AFTD.Kb.Tcs.UlamSpreadOrdersMeet
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamAmbientFibre
import AFTD.Kb.Tcs.UlamShortExterior
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamSparseShifts
import AFTD.Kb.Tcs.UlamDenseOrdersMeet
import AFTD.Kb.Tcs.UlamFixedRatioAnticode
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.UlamMarkedCoupling
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_masked_orders_meet

Topic: combinatorics   Node: 1883d50bede6

Provenance: helper lemma. IN-3847, OP-4544. Sections 4–6 of state/campaigns/ulam_anticode_conjecture/coupling.md, for Conjecture 1 in arXiv:2403.02276 and Problem 2 in Section 6 of arXiv:2612.40620.

For two groups of permutations with a common subsequence of length at least t across every cross pair, suppose each group fixes an order on its support and satisfies the given spread, size and tail tests. The supports have size at most t+J and share at least t labels. Then the two fixed orders agree on at least t labels in the intersection.
-/

set_option maxHeartbeats 1200000
namespace URank
open Finset
open scoped Classical

-- Apply the sparse-shift tail estimate on just the coordinates in A.
-- The complementary coordinates recover the whole string.
private lemma block_tail {n N : ℕ} [NeZero N] (A : Finset (Fin n))
    (b : ℝ) (bp : 0 < b) (bu : b ≤ 1) (f : ZMod N → ℝ)
    (bd : ∀ z, |f z| ≤ 8) (zero : ∑ z, f z = 0)
    (Z : Finset (Fin n → ZMod N))
    (bad : ∀ x ∈ Z, (A.card : ℝ)*b ≤ |∑ i ∈ A, f (x i)|) :
    (Z.card : ℝ) * Real.exp ((A.card : ℝ)*b^2/1024) ≤ 2*(N : ℝ)^n := by
  let e : Fin A.card ≃ ↥A := (A.orderIsoOfFin rfl).toEquiv
  let block (x : Fin n → ZMod N) (j : Fin A.card) := x (e j).val
  let R := Z.image block
  have tail (r : Fin A.card → ZMod N) (hr : r ∈ R) :
      (A.card : ℝ)*b ≤ |∑ j, f (r j)| := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
    have eq : (∑ j, f (block x j)) = ∑ i ∈ A, f (x i) := by
      calc
        _ = ∑ i : ↥A, f (x i.val) := e.sum_comp (fun i => f (x i.val))
        _ = _ := sum_attach A (fun i => f (x i))
    rw [eq]
    exact bad x hx
  have short := USparse.sample_card A.card b bp bu f bd zero R tail
  rw [ZMod.card] at short
  let B : Finset (Fin n) := univ \ A
  let pack : ↥Z → ↥R × (↥B → ZMod N) := fun x =>
    (⟨block x.val, mem_image_of_mem block x.property⟩, fun i => x.val i.val)
  have inj : Function.Injective pack := by
    intro x y eq
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ A
    · have h : block x.val = block y.val := congrArg Subtype.val (congrArg Prod.fst eq)
      obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
      have hxy := congrFun h j
      unfold block at hxy
      rw [hj] at hxy
      exact hxy
    have ib : i ∈ B := mem_sdiff.mpr ⟨mem_univ _, hi⟩
    exact congrFun (congrArg Prod.snd eq) ⟨i, ib⟩
  have cnt : Z.card ≤ R.card * N^(n-A.card) := by
    simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, ZMod.card, B,
      card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin] using
      Fintype.card_le_of_injective pack inj
  have an : A.card ≤ n := by simpa using card_le_card (subset_univ A)
  let E := Real.exp ((A.card : ℝ)*b^2/1024)
  calc
    (Z.card : ℝ) * E ≤ ((R.card : ℝ) * (N : ℝ)^(n-A.card)) * E :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast cnt) (Real.exp_pos _).le
    _ = ((R.card : ℝ) * E) * (N : ℝ)^(n-A.card) := mul_right_comm _ _ _
    _ ≤ (2*(N : ℝ)^A.card) * (N : ℝ)^(n-A.card) :=
      mul_le_mul_of_nonneg_right short (by positivity)
    _ = 2*(N : ℝ)^n := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le an]

private noncomputable def centered {N : ℕ} (a z : ZMod N) : ℝ :=
  (if z.val < a.val then (1 : ℝ) else 0) - (a.val : ℝ)/N

private lemma centered_zero {N : ℕ} [NeZero N] (a : ZMod N) :
    ∑ z, centered a z = 0 := by
  let L := univ.filter fun z : ZMod N => z.val < a.val
  have eq : L.image ZMod.val = range a.val := by
    ext i
    constructor
    · intro hi
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (mem_filter.mp hz).2
    intro hi
    have ia := mem_range.mp hi
    have val : (i : ZMod N).val = i := ZMod.val_natCast_of_lt (ia.trans (ZMod.val_lt a))
    have lt : (i : ZMod N).val < a.val := val.trans_lt ia
    exact mem_image.mpr ⟨(i : ZMod N), mem_filter.mpr ⟨mem_univ _, lt⟩, val⟩
  have count : L.card = a.val := by
    rw [← card_image_of_injective L (ZMod.val_injective N), eq, card_range]
  have np : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  unfold centered
  rw [sum_sub_distrib, sum_boole (fun z : ZMod N => z.val < a.val) univ,
    sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_div_cancel₀ _ np.ne']
  exact sub_eq_zero.mpr (congrArg (fun k : ℕ => (k : ℝ)) count)

private lemma centered_bound {N : ℕ} [NeZero N] (a z : ZMod N) :
    |centered a z| ≤ 8 := by
  have np : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have lo : 0 ≤ (a.val : ℝ)/N := by positivity
  have hi : (a.val : ℝ)/N ≤ 1 := (div_le_one np).mpr (by exact_mod_cast (ZMod.val_lt a).le)
  unfold centered
  split <;> rw [abs_le] <;> constructor <;> linarith only [lo, hi]

private lemma rank_control {n N h : ℕ} [NeZero N] (A : Finset (Fin n))
    (x : Fin n → ZMod N) (a : ZMod N)
    (small : |∑ i ∈ A, centered a (x i)| ≤ (h : ℝ)) :
    let r := (A.filter fun i => (x i).val < a.val).card
    N*r ≤ A.card*a.val + N*h ∧ A.card*a.val ≤ N*r + N*h := by
  let r := (A.filter fun i => (x i).val < a.val).card
  have np : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have eq : (N : ℝ)*(∑ i ∈ A, centered a (x i)) =
      (N : ℝ)*r - (A.card : ℝ)*a.val := by
    unfold centered
    rw [sum_sub_distrib, sum_boole (fun i => (x i).val < a.val) A, sum_const, nsmul_eq_mul,
      mul_sub, mul_left_comm (N : ℝ) (A.card : ℝ), mul_div_cancel₀ _ np.ne']
  have dev : |(N : ℝ)*r - (A.card : ℝ)*a.val| ≤ (N : ℝ)*h := by
    rw [← eq, abs_mul, abs_of_pos np]
    exact mul_le_mul_of_nonneg_left small np.le
  obtain ⟨lo, hi⟩ := abs_le.mp dev
  have upper : (N : ℝ)*r ≤ (A.card : ℝ)*a.val + (N : ℝ)*h := by linarith only [hi]
  have lower : (A.card : ℝ)*a.val ≤ (N : ℝ)*r + (N : ℝ)*h := by linarith only [lo]
  change N*r ≤ A.card*a.val + N*h ∧ A.card*a.val ≤ N*r + N*h
  exact ⟨by exact_mod_cast upper, by exact_mod_cast lower⟩

-- One union bound over all cell thresholds removes at most half of X.
lemma typical {n N J h : ℕ} [NeZero N] (A : Finset (Fin n)) (hp : 0 < h) (ha : h ≤ A.card)
    (cost : 4*(N : ℝ)*2^J ≤ Real.exp ((A.card : ℝ)*((h : ℝ)/A.card)^2/1024))
    (X : Finset (Fin n → ZMod N)) (mass : N^n ≤ 2^J * X.card) :
    ∃ Y ⊆ X, X.card ≤ 2*Y.card ∧ ∀ x ∈ Y, ∀ a : ZMod N,
      let r := (A.filter fun i => (x i).val < a.val).card
      N*r ≤ A.card*a.val+N*h ∧ A.card*a.val ≤ N*r+N*h := by
  let b := (h : ℝ)/A.card
  have ap : (0 : ℝ) < A.card := by exact_mod_cast hp.trans_le ha
  have bp : 0 < b := div_pos (by exact_mod_cast hp) ap
  have bu : b ≤ 1 := (div_le_one ap).mpr (by exact_mod_cast ha)
  let Z (a : ZMod N) := X.filter fun x => (A.card : ℝ)*b ≤ |∑ i ∈ A, centered a (x i)|
  let B := univ.biUnion Z
  let E := Real.exp ((A.card : ℝ)*b^2/1024)
  have each (a : ZMod N) : ((Z a).card : ℝ) * E ≤ 2*(N : ℝ)^n :=
    block_tail A b bp bu (centered a) (centered_bound a) (centered_zero a) (Z a)
      (fun _ hx => (mem_filter.mp hx).2)
  have cover : (B.card : ℝ) * E ≤ (N : ℝ)*(2*(N : ℝ)^n) := by
    have cnt : B.card ≤ ∑ a, (Z a).card := card_biUnion_le
    calc
      _ ≤ (∑ a, ((Z a).card : ℝ)) * E :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast cnt) (Real.exp_pos _).le
      _ ≤ ∑ _a : ZMod N, 2*(N : ℝ)^n := by
        rw [sum_mul]
        exact sum_le_sum fun a _ => each a
      _ = _ := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have half : 2*B.card ≤ X.card := by
    have np : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    have mr : (N : ℝ)^n ≤ 2^J * (X.card : ℝ) := by exact_mod_cast mass
    have pos : 0 < 2*(N : ℝ)*2^J := by positivity
    suffices (2 : ℝ)*B.card ≤ X.card by exact_mod_cast this
    apply (mul_le_mul_iff_right₀ pos).mp
    calc
      _ = (B.card : ℝ)*(4*(N : ℝ)*2^J) := by ring
      _ ≤ (B.card : ℝ)*E := mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg _)
      _ ≤ (N : ℝ)*(2*(N : ℝ)^n) := cover
      _ ≤ (N : ℝ)*(2*(2^J * (X.card : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mr (by norm_num)) np.le
      _ = _ := by ring
  refine ⟨X \ B, sdiff_subset, ?_, ?_⟩
  · have := le_card_sdiff B X
    omega
  intro x hx a
  obtain ⟨xm, avoid⟩ := mem_sdiff.mp hx
  have small : |∑ i ∈ A, centered a (x i)| < (A.card : ℝ)*b := by
    apply lt_of_not_ge
    intro bad
    exact avoid (mem_biUnion.mpr ⟨a, mem_univ _, mem_filter.mpr ⟨xm, bad⟩⟩)
  rw [show (A.card : ℝ)*b = h from mul_div_cancel₀ _ ap.ne'] at small
  exact rank_control A x a small.le

end URank


namespace URank
open UBound USlice UPacket UPath Finset
open scoped Classical
variable {n N M t J k h g : ℕ} [NeZero N]

def colors (M : ℕ) (x : ZMod N) : Finset (Fin N) :=
  {⟨x.val/M, lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt _)⟩,
    ⟨min (x.val/M+1) (N-1),lt_of_le_of_lt (min_le_right _ _) (by have := NeZero.pos N; omega)⟩}

lemma two (x : ZMod N) : (colors M x).card ≤ 2 := by
  unfold colors
  exact (card_insert_le _ _).trans (by simp)

lemma shared (x y : ZMod N) (mp : 0 < M) (hu : ¬ Disjoint (colors M x) (colors M y)) :
    x.val ≤ y.val+2*M := by
  obtain ⟨i,hx,hy⟩ := not_disjoint_iff.mp hu
  have rel (z : ZMod N) (hz : i ∈ colors M z) :
      z.val/M ≤ i.val ∧ i.val ≤ z.val/M+1 := by
    have a : z.val/M < N := lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt _)
    rcases mem_insert.mp hz with eq|eq
    · rw [eq]
      simp
    rw [mem_singleton.mp eq]
    dsimp
    omega
  have e : x.val/M ≤ y.val/M+1 := (rel _ hx).1.trans (rel _ hy).2
  have f := Nat.mul_le_mul_left M e
  rw [mul_add,mul_one] at f
  have a := Nat.mod_lt x.val mp
  have b := Nat.mod_add_div x.val M
  have c := Nat.mod_add_div y.val M
  omega

lemma overlap (x y : ZMod N) (mp : 0 < M)
    (xy : x.val ≤ y.val+M) (yx : y.val ≤ x.val+M) :
    ¬ Disjoint (colors M x) (colors M y) := by
  have dir (a b : ℕ) (le : a ≤ b+M) : a/M ≤ b/M+1 :=
    (Nat.div_le_div_right le).trans_eq (Nat.add_div_right _ mp)
  have mx : x.val/M < N := lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt _)
  have my : y.val/M < N := lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt _)
  let i : Fin N := ⟨max (x.val/M) (y.val/M),max_lt mx my⟩
  have mem (z : ZMod N) (a : z.val/M ≤ i.val) (b : i.val ≤ z.val/M+1) :
      i ∈ colors M z := by
    simp only [colors,mem_insert,mem_singleton,Fin.ext_iff]
    omega
  apply not_disjoint_iff.mpr
  exact ⟨i,mem x (le_max_left _ _) (max_le (Nat.le_succ _) (dir _ _ yx)),
    mem y (le_max_right _ _) (max_le (dir _ _ xy) (Nat.le_succ _))⟩

lemma thin {b : ℝ} (mp : 0 < M) (room : (5:ℝ)*M ≤ N*b) (i : ZMod N) :
    ((univ.filter (fun j => ¬ Disjoint (colors M i) (colors M j))).card:ℝ) ≤ N*b := by
  have bd : (univ.filter (fun j => ¬ Disjoint (colors M i) (colors M j))).card ≤
      (Icc (i.val-2*M) (i.val+2*M)).card := by
    refine card_le_card_of_injOn ZMod.val ?_ (ZMod.val_injective N).injOn
    intro j hj
    have e := (mem_filter.mp hj).2
    have a := shared i j mp e
    have c := shared j i mp (fun f => e f.symm)
    exact mem_Icc.mpr ⟨by omega,c⟩
  rw [Nat.card_Icc] at bd
  have sm : (univ.filter (fun j => ¬ Disjoint (colors M i) (colors M j))).card ≤ 5*M := by omega
  exact (show ((univ.filter (fun j => ¬ Disjoint (colors M i) (colors M j))).card:ℝ)
    ≤ 5*M by exact_mod_cast sm).trans room

def Typical (A : Pool n) (h : ℕ) (x : Row n N) :=
  ∀ a : ZMod N,
    let r := (A.filter fun i => (x i).val < a.val).card
    N*r ≤ A.card*a.val+N*h ∧ A.card*a.val ≤ N*r+N*h

def Draw (A : Pool n) (h : ℕ) (a : Word n) (x : Row n N) : Prop :=
  (∀ i ∉ A, ∀ j ∉ A, pos a i < pos a j → (x i).val < (x j).val) ∧
  ∀ i ∉ A, N*rk a A i ≤ A.card*(x i).val+N*h ∧ A.card*(x i).val ≤ N*rk a A i+N*h


lemma rank_fixed (x y : Word n) (A : Pool n) (fix : ∀ i ∉ A, x.symm i = y.symm i)
    (i : Fin n) (hi : i ∉ A) : rk x A i = rk y A i := by
  have eq : rk x (univ \ A) i = rk y (univ \ A) i := by
    unfold rk
    apply congrArg Finset.card
    refine filter_congr fun j hj => ?_
    simp only [pos,fix j (mem_sdiff.mp hj).2,fix i hi]
  have split (z : Word n) : rk z (univ \ A) i + rk z A i = pos z i := by
    unfold rk
    rw [← card_union_of_disjoint
      ((show Disjoint (univ \ A) A from disjoint_sdiff.symm).mono (filter_subset _ _) (filter_subset _ _)),
      ← filter_union,sdiff_union_of_subset (subset_univ _),count_preceding]
  have pi : pos x i = pos y i := congrArg Fin.val (fix _ hi)
  have := split x
  have := split y
  omega

lemma drawn (a z : Word n) (x : Row n N) (A : Pool n) (typ : Typical A h x)
    (fixed : ∀ i ∉ A, a.symm i = z.symm i)
    (ord : ∀ i j, pos z i < pos z j → (x i).val < (x j).val) : Draw A h a x := by
  constructor
  · intro i hi j hj lt
    apply ord
    simpa only [pos,← fixed i hi,← fixed j hj] using lt
  intro i hi
  have er : rk z A i = (A.filter fun j => (x j).val < (x i).val).card := by
    unfold rk
    apply congrArg Finset.card
    exact filter_congr fun j _ => ⟨ord j i, UJoin.reflects z x ord j i⟩
  rw [rank_fixed a z A fixed i hi,er]
  exact typ (x i)

lemma similar {a z : Word n} {x y : Row n N} {A : Pool n}
    (ax : Draw A h a x) (zy : Draw A h z y)
    (mp : 0 < M) (hg : h ≤ g) (room : M*A.card ≤ g*N)
    (i : Fin n) (hi : i ∉ A) (near : ¬Disjoint (colors M (x i)) (colors M (y i))) :
    rk a A i ≤ rk z A i + 2*(2*g) := by
  have l := Nat.mul_le_mul_left A.card (shared _ _ mp near)
  apply Nat.le_of_mul_le_mul_left _ (NeZero.pos N)
  have m := Nat.mul_le_mul_left N hg
  nlinarith only [(ax.2 i hi).1,(zy.2 i hi).2,l,room,m]
end URank

namespace URank
open UBound Finset
open scoped Classical

-- Recover a relabeling from the prescribed order, as in UPacket.disjoint_order.
private lemma relabel_le {α : Type} [Fintype α] (r : α → ℕ) (e f : Equiv.Perm α)
    (ord : ∀ i j, r (e i) < r (e j) → r (f i) < r (f j)) (i : α) :
    r (f i) ≤ r (e i) := by
  classical
  by_contra! bad
  let L := univ.filter fun j => r (e j) < r (f j)
  have ne : L.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,bad⟩⟩
  obtain ⟨j,hj,mx⟩ := L.exists_max_image (fun x => r (e x)) ne
  let k := e.symm (f j)
  have ek : e k = f j := e.apply_symm_apply _
  have jk : r (e j) < r (e k) := by
    rw [ek]
    exact (mem_filter.mp hj).2
  have hk : k ∈ L := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [ek]
    exact ord j k jk
  exact jk.not_ge (mx k hk)

private lemma relabel_recover {n : ℕ} {p q : Word n} {T : Pool n} (same : Same p q T)
    (e f : Equiv.Perm ↥T)
    (eq : ∀ i : ↥T, p.symm (e i).val = q.symm (f i).val) : e = f := by
  let r (i : ↥T) := pos p i.val
  have ord (i j : ↥T) : r (e i) < r (e j) ↔ r (f i) < r (f j) := by
    dsimp only [r]
    rw [same _ (f i).property _ (f j).property]
    unfold pos
    rw [eq i,eq j]
  apply Equiv.ext
  intro i
  have he : r (e i) = r (f i) := le_antisymm
    (relabel_le r f e (fun j k => (ord j k).mpr) i)
    (relabel_le r e f (fun j k => (ord j k).mp) i)
  exact Subtype.ext (p.symm.injective (Fin.ext he))

-- Only the labels of A may move. Every other label keeps its exact position.
private noncomputable def inflate {n : ℕ} (A : Pool n) (F : Fam n) : Fam n :=
  univ.filter fun y : Word n => ∃ x ∈ F, ∀ i ∉ A, x.symm i = y.symm i

private lemma mem_inflate {n : ℕ} {A : Pool n} {F : Fam n} {y : Word n} :
    y ∈ inflate A F ↔ ∃ x ∈ F, ∀ i ∉ A, x.symm i = y.symm i := by
  simp only [inflate, mem_filter, mem_univ, true_and]

private lemma inflate_same {n : ℕ} {A : Pool n} {x y : Word n}
    (fixed : ∀ i ∉ A, x.symm i = y.symm i) : Same x y (univ \ A) := by
  intro i hi j hj
  unfold pos
  rw [fixed i (mem_sdiff.mp hi).2, fixed j (mem_sdiff.mp hj).2]

private lemma card_inflate {n : ℕ} (T : Pool n) (b : Word n) (H : Fam n)
    (hb : ∀ c ∈ H, Same b c T) :
    (inflate T H).card = T.card.factorial * H.card := by
  classical
  let enc : Equiv.Perm ↥T × ↥H → Word n :=
    fun u => (u.2.val.symm * Equiv.Perm.ofSubtype u.1).symm
  have inj : Function.Injective enc := by
    rintro ⟨e,p⟩ ⟨f,q⟩ h
    have eq : p.val.symm * Equiv.Perm.ofSubtype e = q.val.symm * Equiv.Perm.ofSubtype f :=
      congrArg Equiv.symm h
    have ef : e = f := by
      have co := (hb p.val p.property).symm.trans (hb q.val q.property)
      refine relabel_recover co e f ?_
      intro i
      have hi := congrArg (fun w : Word n => w i.val) eq
      change p.val.symm (Equiv.Perm.ofSubtype e i.val) =
        q.val.symm (Equiv.Perm.ofSubtype f i.val) at hi
      rwa [Equiv.Perm.ofSubtype_apply_coe e i,Equiv.Perm.ofSubtype_apply_coe f i] at hi
    subst f
    have hpq : p.val.symm = q.val.symm := mul_right_cancel eq
    have pq : p = q := Subtype.ext (congrArg Equiv.symm hpq)
    subst q
    rfl
  have image_eq : univ.image enc = inflate T H := by
    ext y
    constructor
    · intro hy
      obtain ⟨u, _, rfl⟩ := mem_image.mp hy
      refine mem_inflate.mpr ⟨u.2.val, u.2.property, ?_⟩
      intro i hi
      change u.2.val.symm i = u.2.val.symm (Equiv.Perm.ofSubtype u.1 i)
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem u.1 hi]
    intro hy
    obtain ⟨x, hx, fixed⟩ := mem_inflate.mp hy
    have fix : ∀ i ∉ T, (x * y.symm) i = i := by
      intro i hi
      change x (y.symm i) = i
      rw [← fixed i hi, x.apply_symm_apply]
    obtain ⟨e, he⟩ := (Equiv.Perm.subtypeEquivSubtypePerm
      (fun i : Fin n => i ∈ T)).surjective ⟨x * y.symm, fix⟩
    have eq := congrArg Subtype.val he
    change Equiv.Perm.ofSubtype e = x * y.symm at eq
    refine mem_image.mpr ⟨(e, ⟨x, hx⟩), mem_univ _, ?_⟩
    change (x.symm * Equiv.Perm.ofSubtype e).symm = y
    have cancel : x.symm * (x * y.symm) = y.symm := by
      apply Equiv.ext
      intro i
      exact x.symm_apply_apply (y.symm i)
    rw [eq, cancel]
    rfl
  rw [← image_eq, card_image_of_injOn inj.injOn, card_univ, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_coe, Fintype.card_coe]


private def marked_order {n N : ℕ} (a : Word n) (T : Pool n) (y : Fin n → ZMod N) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, pos a i < pos a j → (y i).val < (y j).val

private lemma marked_inj {n N : ℕ} {a : Word n} {T : Pool n} {y : Fin n → ZMod N}
    (ord : marked_order a T y) : Set.InjOn y (T : Set (Fin n)) := by
  intro i hi j hj eq
  have e : (y i).val = (y j).val := by rw [eq]
  rcases lt_trichotomy (pos a i) (pos a j) with lt|same|gt
  · exact ((ord i hi j hj lt).ne e).elim
  · exact pos_inj a same
  exact ((ord j hj i hi gt).ne e.symm).elim

-- At a first strict discrepancy, the smaller value already appeared earlier.
private lemma marked_read {n N : ℕ} {a : Word n} {T : Pool n} {y z : Fin n → ZMod N}
    (oy : marked_order a T y) (oz : marked_order a T z) (eq : T.image y = T.image z)
    (i : Fin n) (hi : i ∈ T) : (z i).val ≤ (y i).val := by
  by_contra! bad
  let D := T.filter fun j => (y j).val < (z j).val
  have ne : D.Nonempty := ⟨i,mem_filter.mpr ⟨hi,bad⟩⟩
  obtain ⟨k,hk,first⟩ := D.exists_min_image (pos a) ne
  obtain ⟨kt,lt⟩ := mem_filter.mp hk
  have mem : y k ∈ T.image z := by rw [← eq]; exact mem_image_of_mem y kt
  obtain ⟨j,jt,e⟩ := mem_image.mp mem
  have less : (z j).val < (z k).val := by rw [e]; exact lt
  have earlier : pos a j < pos a k := by
    rcases lt_trichotomy (pos a j) (pos a k) with h|h|h
    · exact h
    · exact (less.ne (congrArg (fun x => (z x).val) (pos_inj a h))).elim
    exact (less.asymm (oz k kt j jt h)).elim
  have gap : (y j).val < (z j).val := by rw [e]; exact oy j jt k kt earlier
  exact earlier.not_ge (first j (mem_filter.mpr ⟨jt,gap⟩))

private lemma encode_desc {N n : ℕ} [NeZero N] (le : n ≤ N) (small : 4*n^2 ≤ N) :
    3*N^n ≤ 4*N.descFactorial n := by
  have np : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have nr : (n : ℝ) ≤ N := by exact_mod_cast le
  have sm : 4*(n : ℝ)^2 ≤ N := by exact_mod_cast small
  have low : -2 ≤ -(n : ℝ)/N := by
    rw [le_div_iff₀ np]
    linarith only [nr, np]
  have frac : (3 : ℝ)/4 ≤ 1 + (n : ℝ)*(-(n : ℝ)/N) := by
    have neg : -(1 : ℝ)/4 ≤ (n : ℝ)*(-(n : ℝ)/N) := by
      rw [← mul_div_assoc, le_div_iff₀ np]
      linarith only [sm]
    linarith only [neg]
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
  have res : 3*(N : ℝ)^n ≤ 4*(N.descFactorial n : ℝ) := by linarith only [mult, wr]
  exact_mod_cast res

private lemma encode_family {N n : ℕ} [NeZero N] (le : n ≤ N)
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

-- Every word can be encoded by at most one tuple per n-set of priorities.
private lemma encode_cap {N n : ℕ} [NeZero N] (F : Fam n)
    (E : Finset (Fin n → ZMod N)) (a : (Fin n → ZMod N) → Word n)
    (good : ∀ x ∈ E, a x ∈ F ∧ ∀ i j, pos (a x) i < pos (a x) j →
      (x i).val < (x j).val) :
    E.card ≤ F.card * N.choose n := by
  classical
  let labels := F ×ˢ (univ : Finset (ZMod N)).powersetCard n
  let key (x : Fin n → ZMod N) := (a x, univ.image x)
  have ord (x) (hx : x ∈ E) : marked_order (a x) univ x :=
    fun i _ j _ => (good x hx).2 i j
  have into (x) (hx : x ∈ E) : key x ∈ labels := by
    refine mem_product.mpr ⟨(good x hx).1,mem_powersetCard.mpr ⟨subset_univ _,?_⟩⟩
    exact (card_image_of_injOn (marked_inj (ord x hx))).trans (by rw [card_univ,Fintype.card_fin])
  have inj : Set.InjOn key (E : Set (Fin n → ZMod N)) := by
    intro x hx y hy eq
    have aw : a x = a y := congrArg Prod.fst eq
    have img : univ.image x = univ.image y := congrArg Prod.snd eq
    have ox := ord x hx
    have oy : marked_order (a x) univ y := by rw [aw]; exact ord y hy
    funext i
    exact ZMod.val_injective N (le_antisymm (marked_read oy ox img.symm i (mem_univ _))
      (marked_read ox oy img i (mem_univ _)))
  calc
    _ ≤ labels.card := card_le_card_of_injOn key (fun x hx => into x hx) inj
    _ = _ := by
      unfold labels
      rw [card_product,card_powersetCard,card_univ,ZMod.card]

end URank


namespace URank
open UBound USlice UPacket UPath Finset
open scoped Classical
variable {n N M t J w h g : ℕ} [NeZero N] {p : ℝ}

lemma discard (F : Fam n) (A B : Pool n) (c : Word n)
    (hp : 1 ≤ h) (wp : 0 < w) (cheap : 16*J*h ≤ w)
    (ac : A.card ≤ t+J) (bc : B.card ≤ t+J) (meet : t ≤ (A ∩ B).card)
    (jh : J ≤ h) (fa : Uniform F A) (sp : Spread F A w) :
    ∃ H ⊆ F, F.card ≤ 2*H.card ∧
      ∀ a ∈ H, ∀ i ∈ B \ A, ¬Close (rk a (A ∩ B) i) (rk c (A ∩ B) i) (2*h) := by
  let R := A ∩ B
  let bad (i) := F.filter fun a => Close (rk a R i) (rk c R i) (2*h)
  let U := (B \ A).biUnion bad
  have le : (B \ A).card ≤ J := by
    have e := card_sdiff_add_card_inter B A
    rw [inter_comm] at e
    omega
  have cap : 2*w*U.card ≤ w*F.card := by
    calc
      _ ≤ 2*w*∑ i ∈ B \ A, (bad i).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _i ∈ B \ A, 2*(8*h*F.card) := by
        rw [mul_sum]
        refine sum_le_sum fun i hi => ?_
        rw [mul_assoc 2]
        exact Nat.mul_le_mul_left 2 (single A R F i (rk c R i) inter_subset_left (by unfold R; omega)
          hp fa sp (mem_sdiff.mp hi).2)
      _ = 16*(B \ A).card*h*F.card := by rw [sum_const,smul_eq_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (le_trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)) cheap)
  rw [mul_comm 2 w,mul_assoc] at cap
  have small := Nat.le_of_mul_le_mul_left cap wp
  refine ⟨F \ U,sdiff_subset,?_,?_⟩
  · have := le_card_sdiff U F
    omega
  intro a ha i hi near
  exact (mem_sdiff.mp ha).2 (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨(mem_sdiff.mp ha).1,near⟩⟩)


lemma coarse_price (A : Pool n) (F : Fam n) (a : Word n)
    (X : Finset (Row n N)) (z : Row n N → Word n)
    (wp : 0 < w) (hg : h ≤ g) (gp : 0 < g) (mp : 0 < M) (room : M*A.card ≤ g*N)
    (pp : 64*(g:ℝ) ≤ p*w) (ha : a ∈ F) (fa : Uniform F A) (sp : Spread F A w)
    (size : A.card.factorial * F.card * N.choose n ≤ 4*X.card)
    (ord : ∀ x ∈ X, ∀ i j, pos (z x) i < pos (z x) j → (x i).val < (x j).val)
    (fixed : ∀ x ∈ X, ∃ u ∈ F, (∀ i ∉ A, u.symm i = (z x).symm i) ∧ Draw A h u x)
    (i : Fin n) (hi : i ∉ A) (c : Fin N) :
    ((X.filter fun x => c ∈ colors M (x i)).card:ℝ) ≤ p*X.card := by
  let Y := X.filter fun x => c ∈ colors M (x i)
  have pn : 0 ≤ p := nonneg_of_mul_nonneg_left ((by positivity : (0:ℝ) ≤ 64*g).trans pp)
    (by positivity : (0:ℝ)<w)
  by_cases yn : Y.Nonempty
  swap
  · change (Y.card:ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp yn,card_empty]
    simp only [Nat.cast_zero]
    positivity
  obtain ⟨y,hy⟩ := yn
  obtain ⟨e,_,_,ey⟩ := fixed y (mem_filter.mp hy).1
  let R := F.filter fun v => Close (rk v A i) (rk e A i) (2*(2*g))
  have near : w * R.card ≤ 8*(2*g)*F.card :=
    single A A F i (rk e A i) (Subset.refl _) (by omega) (by omega) fa sp hi
  have count : Y.card ≤ (inflate A R).card * N.choose n := by
    refine encode_cap _ _ z ?_
    intro x hx
    have xx := (mem_filter.mp hx).1
    obtain ⟨u,uf,eq,dx⟩ := fixed x xx
    have meet : ¬ Disjoint (colors M (x i)) (colors M (y i)) :=
      not_disjoint_iff.mpr ⟨c,(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩
    exact ⟨mem_inflate.mpr ⟨u, mem_filter.mpr ⟨uf,
        similar dx ey mp hg room i hi meet, similar ey dx mp hg room i hi (fun h => meet h.symm)⟩,eq⟩,
      ord x xx⟩
  rw [card_inflate A a R (fun v hv => fa a ha v (mem_filter.mp hv).1)] at count
  have cap : w*Y.card ≤ 64*g*X.card := by
    calc
      _ ≤ w*(A.card.factorial*R.card*N.choose n) := Nat.mul_le_mul_left _ count
      _ = A.card.factorial*(w*R.card)*N.choose n := by ring
      _ ≤ A.card.factorial*(8*(2*g)*F.card)*N.choose n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ near)
      _ = 16*g*(A.card.factorial*F.card*N.choose n) := by ring
      _ ≤ 16*g*(4*X.card) := Nat.mul_le_mul_left _ size
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<w by positivity)
  change (w:ℝ)*Y.card ≤ _
  exact (show (w:ℝ)*Y.card ≤ 64*g*X.card by exact_mod_cast cap).trans
    (by nlinarith only [mul_le_mul_of_nonneg_right pp (Nat.cast_nonneg (α := ℝ) X.card)])
end URank


namespace URank
open Finset UBound USlice UPacket UPath
open scoped Classical
variable {n N J M w h t g : ℕ} [NeZero N] {p : ℝ}

def Free (A B : Pool n) (c : Word n) (h : ℕ) (x : Word n) : Prop :=
  ∀ i ∈ B \ A, ¬Close (rk x (A ∩ B) i) (rk c (A ∩ B) i) (2*h)

lemma table (A B : Pool n) (F : Fam n) (a c : Word n) (ha : a ∈ F)
    (ac : A.card ≤ t+J) (bc : B.card ≤ t+J) (meet : t ≤ (A ∩ B).card)
    (fa : Uniform F A) (sp : Spread F A w)
    (mass : n.descFactorial (n-A.card) ≤ 2^J * F.card)
    (le : n ≤ N) (small : 4*n^2 ≤ N)
    (hp : 1 ≤ h) (wp : 0 < w) (cheap : 16*J*h ≤ w) (jh : J ≤ h) (ht : h ≤ t)
    (hg : h ≤ g) (mp : 0 < M) (room : M*(t+J) ≤ g*N)
    (pp : 64*(g:ℝ) ≤ p*w)
    (cost : 4*(N:ℝ)*2^(J+2) ≤ Real.exp ((A.card:ℝ)*((h:ℝ)/A.card)^2/1024)) :
    ∃ X : Finset (Row n N), X.Nonempty ∧ Real.log ((N:ℝ)^n/X.card) ≤ ((J+3:ℕ):ℝ)+1 ∧
      (∀ x ∈ X, ∃ u ∈ F, Free A B c h u ∧ Draw A h u x) ∧
      ∀ i ∉ A, ∀ l : Fin N, ((X.filter fun x => l ∈ colors M (x i)).card:ℝ) ≤ p*X.card := by
  obtain ⟨H,hf,half,free⟩ := discard F A B c hp wp cheap ac bc meet jh fa sp
  let G := inflate A H
  have eq : G.card = A.card.factorial * H.card := card_inflate A a H (fun u hu => fa a ha u (hf hu))
  have dn : n.factorial ≤ 2^(J+1)*G.card := by
    have an : A.card ≤ n := by simpa using card_le_univ A
    have f := Nat.factorial_mul_descFactorial (n := n) (k := n-A.card) (by omega)
    rw [show n-(n-A.card)=A.card by omega] at f
    rw [← f,eq,pow_succ]
    exact (Nat.mul_le_mul_left _ (mass.trans (Nat.mul_le_mul_left _ half))).trans (by apply le_of_eq; ring)
  have gn : G.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.factorial_pos _).trans_le dn))
  obtain ⟨E,z,ez,good⟩ := encode_family le G gn
  have den : N^n ≤ 2^(J+2)*E.card := by
    have am : N.descFactorial n ≤ 2^(J+1)*E.card := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      refine (Nat.mul_le_mul_right (N.choose n) dn).trans ?_
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ ez
    rw [pow_succ' 2 (J+1),mul_assoc]
    have := encode_desc le small
    omega
  have ta : t ≤ A.card := meet.trans (card_le_card inter_subset_left)
  obtain ⟨X,xe,sx,typ⟩ := typical A hp (ht.trans ta) cost E den
  have nx : N^n ≤ 2^(J+3)*X.card := by
    rw [pow_succ 2 (J+2),mul_assoc]
    exact den.trans (Nat.mul_le_mul_left _ sx)
  have xp : 0 < X.card := Nat.pos_of_mul_pos_left ((pow_pos (NeZero.pos _) n).trans_le nx)
  have fixed (x) (hx : x ∈ X) :
      ∃ u ∈ H, (∀ i ∉ A, u.symm i = (z x).symm i) ∧ Draw A h u x := by
    obtain ⟨u,uh,eq⟩ := mem_inflate.mp (good x (xe hx)).1
    exact ⟨u,uh,eq,drawn u (z x) x A (typ x hx) eq (good x (xe hx)).2⟩
  refine ⟨X,card_pos.mp xp,?_,?_,?_⟩
  · have xr : (0:ℝ) < X.card := by exact_mod_cast xp
    have nr : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
    have ub : (N:ℝ)^n / X.card ≤ 2^(J+3) := by
      rw [div_le_iff₀ xr]
      exact_mod_cast nx
    refine (Real.log_le_log (div_pos (pow_pos nr n) xr) ub).trans ?_
    rw [Real.log_pow]
    have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    nlinarith only [Nat.cast_nonneg (α := ℝ) (J+3), b]
  · intro x hx
    obtain ⟨u,uh,_,dr⟩ := fixed x hx
    exact ⟨u,hf uh,free u uh,dr⟩
  have sz : A.card.factorial * F.card * N.choose n ≤ 4*X.card := by
    calc
      _ ≤ A.card.factorial * (2*H.card) * N.choose n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ half)
      _ = 2 * (G.card * N.choose n) := by rw [eq]; ring
      _ ≤ _ := by omega
  exact coarse_price A F a X z wp hg (by omega) mp
    ((Nat.mul_le_mul_left M ac).trans room) pp ha fa sp sz (fun x hx => (good x (xe hx)).2)
    (fun x hx => by
      obtain ⟨u,uh,e,d⟩ := fixed x hx
      exact ⟨u,hf uh,e,d⟩)
end URank


namespace URank
open UBound USlice UPacket UPath Finset
open scoped Classical
variable {n N t J k h M D K : ℕ} [NeZero N]

lemma shift_bound (A B L : Pool n) {a c : Word n} {x y : Row n N}
    (dx : Draw A h a x) (dy : Draw B h c y) (same : Same a c L)
    (r : Fin D → ZMod N) (S : Pool n)
    (sz : S.card ≤ 2*K) (sums : ∀ i ∉ S, ∃ u, r u = x i + y i) :
    (L \ (A ∪ B)).card ≤ 2*D+2*K := by
  let O := L \ (A ∪ B)
  let z (i : Fin n) := (x i).val + (y i).val
  let lo := univ.image (fun u => (r u).val)
  let hi := univ.image (fun u => (r u).val+N)
  have mem (i : Fin n) (out : i ∉ S) : z i ∈ lo ∪ hi := by
    obtain ⟨u,hu⟩ := sums i out
    rcases lt_or_ge (z i) N with lt|ge
    · exact mem_union_left _ (mem_image.mpr
        ⟨u,mem_univ _,by rw [hu]; exact ZMod.val_add_of_lt lt⟩)
    · exact mem_union_right _ (mem_image.mpr
        ⟨u,mem_univ _,by rw [hu]; exact (ZMod.val_add_val_of_le ge).symm⟩)
  have info (i) (hi : i ∈ O \ S) : i ∈ L ∧ i ∉ A ∧ i ∉ B := by
    simp only [O,mem_sdiff,mem_union] at hi
    tauto
  have strict (i) (hi : i ∈ O \ S) (j) (hj : j ∈ O \ S)
      (lt : pos a i < pos a j) : z i < z j := by
    obtain ⟨il,ia,ib⟩ := info i hi
    obtain ⟨jl,ja,jb⟩ := info j hj
    exact Nat.add_lt_add_of_lt_of_le (dx.1 i ia j ja lt)
      (dy.1 i ib j jb ((same _ il _ jl).mp lt)).le
  have inj : Set.InjOn z ↑(O \ S) := by
    intro i hi j hj eq
    rcases lt_trichotomy (pos a i) (pos a j) with l|e|g
    · exact ((strict i hi j hj l).ne eq).elim
    · exact pos_inj a e
    · exact ((strict j hj i hi g).ne eq.symm).elim
  have bound : (O \ S).card ≤ 2*D := by
    calc
      _ ≤ (lo ∪ hi).card :=
        card_le_card_of_injOn z (fun i h => mem i (mem_sdiff.mp h).2) inj
      _ ≤ lo.card+hi.card := card_union_le _ _
      _ ≤ D+D := Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp))
      _ = _ := by omega
  have := card_sdiff_add_card_inter O S
  have : (O ∩ S).card ≤ S.card := card_le_card inter_subset_right
  change O.card ≤ _
  omega

lemma priority (A B : Pool n) {a c : Word n} {x y : Row n N}
    (dx : Draw A h a x) (dy : Draw B h c y) (ac : A.card ≤ t+J) (bc : B.card ≤ t+J)
    (meet : t ≤ (A ∩ B).card) (tp : 0 < t)
    (jh : J ≤ h) (pay : 5*h*N ≤ t*M)
    (i : Fin n) (ia : i ∉ A) (ib : i ∉ B)
    (near : rk a (A ∩ B) i ≤ rk c (A ∩ B) i+h) :
    (x i).val ≤ (y i).val + M := by
  have ta := meet.trans (card_le_card (show A ∩ B ⊆ A from inter_subset_left))
  have left := Nat.mul_le_mul_right (x i).val ta
  have right := Nat.mul_le_mul_right (y i).val bc
  have yb := Nat.mul_le_mul_left J (ZMod.val_lt (y i)).le
  have ah := rank_delta a (show A ∩ B ⊆ A from inter_subset_left) i
  have bh := rank_delta c (show A ∩ B ⊆ B from inter_subset_right) i
  have rk : rk a A i ≤ rk c B i + 2*h := by omega
  apply Nat.le_of_mul_le_mul_left _ tp
  nlinarith only [left,right,yb,(dx.2 i ia).2,(dy.2 i ib).1,
    Nat.mul_le_mul_left N rk,Nat.mul_le_mul_right N jh,pay]

lemma exact_match (A B : Pool n) {a c u v : Word n} {x y : Row n N}
    (ax : Same a u A) (cy : Same c v B) (dx : Draw A h u x) (dy : Draw B h v y)
    (ac : A.card ≤ t+J) (bc : B.card ≤ t+J) (meet : t ≤ (A ∩ B).card)
    (fa : Free A B c h u) (fb : Free B A a h v)
    (r : Fin D → ZMod N) (S : Pool n)
    (sz : S.card ≤ 2*K) (sums : ∀ i ∉ S, ∃ j, r j = x i + y i)
    (mask : ∀ i ∈ univ \ (A ∪ B), Disjoint (colors M (x i)) (colors M (y i)))
    (mp : 0 < M) (tp : 0 < t) (pay : 5*h*N ≤ t*M) (large : 3*J+2*D+2*K ≤ h)
    (long : t ≤ ulam_lcs n u v) :
    ∃ L ⊆ A ∩ B, t ≤ L.card ∧ Same a c L := by
  obtain ⟨U,sub,szU,same⟩ := deletion u v univ
  let L := (univ : Pool n) \ U
  have lm : t ≤ L.card := by
    have lim : ulam_lcs n u v ≤ n := by
      apply Finset.sup_le
      intro T _
      simpa using card_le_univ T
    unfold L
    rw [card_sdiff_of_subset sub,card_univ,Fintype.card_fin,szU,dist_univ]
    omega
  have cap : (L \ (A ∪ B)).card ≤ 2*D+2*K := shift_bound A B L dx dy same r S sz sums
  have jh : J ≤ h := by omega
  let R := A ∩ B
  have loss : R.card ≤ (L ∩ R).card + h := by
    have m := card_sdiff_add_card_inter L (A ∪ B)
    have u := card_union_add_card_inter A B
    have sb : R ⊆ A ∪ B := inter_subset_left.trans subset_union_left
    have z : L ∩ (A ∪ B) ⊆ (L ∩ R) ∪ ((A ∪ B) \ R) := by
      intro i hi
      simp only [mem_inter,mem_union,mem_sdiff] at *
      tauto
    have e := (card_le_card z).trans (card_union_le _ _)
    rw [card_sdiff_of_subset sb] at e
    have cR := card_le_card sb
    unfold R at *
    omega
  have inside : L ⊆ R := by
    intro i il
    have uv := match_rank (S := R) (L := L) same il
    have vu := match_rank (S := R) (L := L) same.symm il
    have lr : rk u R i ≤ rk v R i+h := by omega
    have rl : rk v R i ≤ rk u R i+h := by omega
    by_cases ia : i ∈ A
    · by_cases ib : i ∈ B
      · exact mem_inter.mpr ⟨ia,ib⟩
      exfalso
      apply fb i (mem_sdiff.mpr ⟨ia,ib⟩)
      rw [inter_comm,rank_same ax inter_subset_left ia]
      change Close (rk v R i) (rk u R i) (2*h)
      exact ⟨by omega,by omega⟩
    by_cases ib : i ∈ B
    · exfalso
      apply fa i (mem_sdiff.mpr ⟨ib,ia⟩)
      rw [rank_same cy inter_subset_right ib]
      change Close (rk u R i) (rk v R i) (2*h)
      exact ⟨by omega,by omega⟩
    have rev : rk v (B ∩ A) i ≤ rk u (B ∩ A) i + h := by rw [inter_comm]; exact rl
    have one := priority A B dx dy ac bc meet tp jh pay i ia ib lr
    have two := priority B A dy dx bc ac (by rwa [inter_comm]) tp jh pay i ib ia rev
    exact (overlap _ _ mp one two (mask i
      (mem_sdiff.mpr ⟨mem_univ _,by simp [ia,ib]⟩))).elim
  exact ⟨L,inside,lm,(ax.mono (inside.trans inter_subset_left)).trans
    (same.trans (cy.symm.mono (inside.trans inter_subset_right)))⟩
end URank


open UBound USlice Finset

theorem ulam_masked_orders_meet {n t N J K D w h g M : ℕ} [NeZero N] {p b s : ℝ}
    (le : n ≤ N) (space : 4*n^2 ≤ N) (dp : 0 < D) (bp : 0 < b) (bs : b ≤ 1/20000)
    (cost : 96*(n:ℝ)*N < Real.exp ((D:ℝ)*b^2/1024))
    (lo : 1 < s) (hi : s < 2) (gain : 800*b ≤ (s-1)*(N:ℝ)^(2*(s-2)))
    (kp : K = 256 * (J+3+1)) (small : 16*((2*K:ℕ):ℝ)*p^(2/s-1) ≤ 1)
    (cheap : 40*K*b ≤ 1) (thin : 5*(M:ℝ) ≤ N*b)
    (hp : 1 ≤ h) (wp : 0 < w) (ex : 16*J*h ≤ w) (large : 3*J+2*D+2*K ≤ h)
    (ht : h ≤ t) (hg : h ≤ g) (mp : 0 < M) (room : M*(t+J) ≤ g*N)
    (pay : 5*h*N ≤ t*M) (pp : 64*(g:ℝ) ≤ p*w)
    (A B : Pool n) (F G : Fam n) (a c : Word n) (ha : a ∈ F) (hc : c ∈ G)
    (ac : A.card ≤ t+J) (bc : B.card ≤ t+J) (meet : t ≤ (A ∩ B).card)
    (fa : Uniform F A) (gb : Uniform G B) (sf : Spread F A w) (sg : Spread G B w)
    (mf : n.descFactorial (n-A.card) ≤ 2^J*F.card)
    (mg : n.descFactorial (n-B.card) ≤ 2^J*G.card)
    (ea : 4*(N:ℝ)*2^(J+2) ≤ Real.exp ((A.card:ℝ)*((h:ℝ)/A.card)^2/1024))
    (eb : 4*(N:ℝ)*2^(J+2) ≤ Real.exp ((B.card:ℝ)*((h:ℝ)/B.card)^2/1024))
    (cross : ∀ x ∈ F, ∀ y ∈ G, t ≤ ulam_lcs n x y) :
    ∃ L ⊆ A ∩ B, t ≤ L.card ∧ Same a c L := by
  classical
  have jh : J ≤ h := by omega
  obtain ⟨X,xn,xm,xx,xs⟩ := URank.table A B F a c ha ac bc meet fa sf mf
    le space hp wp ex jh ht hg mp room pp ea
  obtain ⟨Y,yn,ym,yy,ys⟩ := URank.table B A G c a hc bc ac (by rwa [inter_comm]) gb sg mg
    le space hp wp ex jh ht hg mp room pp eb
  have gp : 0 < g := by omega
  have pn : 0 < p := pos_of_mul_pos_left ((by positivity : (0:ℝ)<64*g).trans_le pp)
    (Nat.cast_nonneg _)
  obtain ⟨x,hx,y,hy,r,S,sz,sums,mask⟩ := ulam_masked_selection le dp bp bs cost lo hi gain
    kp pn small cheap (URank.colors M) URank.two (URank.thin mp thin)
    X Y xn yn xm ym (univ \ (A ∪ B))
    (fun i hi => xs i (fun ia => (mem_sdiff.mp hi).2 (mem_union_left _ ia)))
    (fun i hi => ys i (fun ib => (mem_sdiff.mp hi).2 (mem_union_right _ ib)))
  obtain ⟨u,uf,fr,dx⟩ := xx x hx
  obtain ⟨v,vg,fs,dy⟩ := yy y hy
  exact URank.exact_match A B (fa a ha u uf) (gb c hc v vg) dx dy ac bc meet fr fs r S sz sums mask
    mp (by omega) pay large (cross u uf v vg)
