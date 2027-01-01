import AFTD.Prelude
import AFTD.Kb.Tcs.UlamUniformConcentration
import AFTD.Kb.Tcs.UlamUniformSelection
import AFTD.Kb.Tcs.UlamUniformPairing
import AFTD.Kb.Tcs.UlamOrdinaryOrdersLoss
import AFTD.Kb.Tcs.UlamPolylogAnticode
import AFTD.Kb.Tcs.UlamMaskedOrdersMeet
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMarkedCoupling
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamPowerParameters
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamDenseOrdersMeet
import AFTD.Kb.Tcs.UlamAmbientFibre
import AFTD.Kb.Tcs.UlamSparseShifts

/-!
# ulam_uniform_cylinder

Topic: combinatorics   Node: 5cca18d83f12

Provenance: original. Related work: IN-3879, OP-4544. Partial result toward Conjecture 1 in arXiv:2403.02276 and Section 6 Problem 2 in arXiv:2612.40620. The latter gives exact size and equality at a threshold exponential in the diameter. This gives a uniform asymptotic bound and concentration for arbitrary n at large t.

There exists a natural number T such that for all naturals n,t,d with n=d+t and t≥T the following holds. Let F be a finite set of permutations on Fin n, viewed as maps from positions to labels. Suppose each pair in F has longest common subsequence of length at least n−d and (2t+1) times M is at most (2t+2) times |F| where M is the falling factorial n descending d. Then there are a subset V of Fin n of size t, a permutation v of Fin n and a subfamily G of F whose members all agree with v in relative order on V, comparing inverse images of labels. Moreover |G|≤M and 2^((ceil(log₂(t+2)))^12) times (|F|−|G|) is at most M.
-/

set_option maxHeartbeats 1200000
namespace UWideRank
open Finset
open scoped Classical

-- The next four private estimates and the centered indicator are copied
-- from UlamMaskedOrdersMeet. The interpolation below changes which
-- thresholds need these estimates, leaving the pointwise bound intact.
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

-- Use the two extreme cells in each nonempty bin of the expected rank.
-- The same thresholds work for every input string.
private lemma edges {N : ℕ} [NeZero N] (m : ℕ) :
    ∃ P : Finset (ZMod N), P.card ≤ 2*(m+1) ∧
      ∀ a : ZMod N, ∃ u ∈ P, ∃ v ∈ P, u.val ≤ a.val ∧ a.val ≤ v.val ∧
        m*a.val ≤ m*u.val + N ∧ m*v.val ≤ m*a.val + N := by
  let B (j : ℕ) := univ.filter fun a : ZMod N => m*a.val/N = j
  have pick (j : ℕ) : ∃ u v : ZMod N, ∀ a ∈ B j,
      u ∈ B j ∧ v ∈ B j ∧ u.val ≤ a.val ∧ a.val ≤ v.val := by
    by_cases h : (B j).Nonempty
    · obtain ⟨u,hu,lo⟩ := (B j).exists_min_image ZMod.val h
      obtain ⟨v,hv,hi⟩ := (B j).exists_max_image ZMod.val h
      exact ⟨u,v,fun a ha => ⟨hu,hv,lo a ha,hi a ha⟩⟩
    exact ⟨0,0,fun a ha => (h ⟨a,ha⟩).elim⟩
  choose u v ok using pick
  have gap {j : ℕ} {x y : ZMod N} (hx : x ∈ B j) (hy : y ∈ B j) :
      m*x.val ≤ m*y.val + N := by
    have left := Nat.mod_add_div (m*x.val) N
    have right := Nat.mod_add_div (m*y.val) N
    have rem := Nat.mod_lt (m*x.val) (NeZero.pos N)
    rw [(mem_filter.mp hx).2] at left
    rw [(mem_filter.mp hy).2] at right
    omega
  let R := range (m+1)
  refine ⟨R.image u ∪ R.image v, ?_, ?_⟩
  · refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
    unfold R
    rw [card_range]
    omega
  intro a
  let j : ℕ := m*a.val/N
  have ja : a ∈ B j := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have jr : j ∈ R := by
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (NeZero.pos N)).mpr
    have e := Nat.mul_le_mul_left m (ZMod.val_lt a).le
    have p := NeZero.pos N
    rw [add_mul, one_mul]
    omega
  obtain ⟨hu,hv,lo,hi⟩ := ok j a ja
  exact ⟨u j,mem_union_left _ (mem_image_of_mem u jr),
    v j,mem_union_right _ (mem_image_of_mem v jr),lo,hi,gap ja hu,gap hv ja⟩

private lemma interpolate {n N h : ℕ} [NeZero N] (A : Finset (Fin n))
    (two : 2 ≤ h) (x : Fin n → ZMod N) (a u v : ZMod N)
    (lo : u.val ≤ a.val) (hi : a.val ≤ v.val)
    (left : A.card*a.val ≤ A.card*u.val+N) (right : A.card*v.val ≤ A.card*a.val+N)
    (hu : |∑ i ∈ A, centered u (x i)| ≤ ((h / 2 : ℕ) : ℝ))
    (hv : |∑ i ∈ A, centered v (x i)| ≤ ((h / 2 : ℕ) : ℝ)) :
    let r := (A.filter fun i => (x i).val < a.val).card
    N*r ≤ A.card*a.val+N*h ∧ A.card*a.val ≤ N*r+N*h := by
  let count (b : ZMod N) := (A.filter fun i => (x i).val < b.val).card
  have mono (b c : ZMod N) (bc : b.val ≤ c.val) : N*count b ≤ N*count c := by
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.trans_le bc⟩
  have ma := mono u a lo
  have mb := mono a v hi
  have lower : A.card*u.val ≤ N*count u + N*(h/2) := (rank_control A x u hu).2
  have upper : N*count v ≤ A.card*v.val + N*(h/2) := (rank_control A x v hv).1
  have slack := Nat.mul_le_mul_left N (show h/2+1 ≤ h by omega)
  rw [mul_add,mul_one] at slack
  change N*count a ≤ A.card*a.val+N*h ∧ A.card*a.val ≤ N*count a+N*h
  omega

-- In URank.typical all N thresholds were tested. It is enough to test
-- the two extreme thresholds in each occupied bin at half the tolerance.
lemma typical {n N J h : ℕ} [NeZero N] (A : Finset (Fin n)) (two : 2 ≤ h) (ha : h ≤ A.card)
    (cost : 8*((A.card:ℝ)+1)*2^J ≤ Real.exp ((A.card:ℝ)*(((h/2:ℕ):ℝ)/A.card)^2/1024))
    (X : Finset (Fin n → ZMod N)) (mass : N^n ≤ 2^J * X.card) :
    ∃ Y ⊆ X, X.card ≤ 2*Y.card ∧ ∀ x ∈ Y, URank.Typical A h x := by
  let q := h/2
  let b := (q : ℝ)/A.card
  have qp : 0 < q := by unfold q; omega
  have qa : q ≤ A.card := by unfold q; omega
  have ap : (0 : ℝ) < A.card := by exact_mod_cast qp.trans_le qa
  have bp : 0 < b := div_pos (by exact_mod_cast qp) ap
  have bu : b ≤ 1 := (div_le_one ap).mpr (by exact_mod_cast qa)
  obtain ⟨P,pc,bracket⟩ := edges (N := N) A.card
  let Z (a : ZMod N) := X.filter fun x => (A.card : ℝ)*b ≤ |∑ i ∈ A, centered a (x i)|
  let B := P.biUnion Z
  let E := Real.exp ((A.card : ℝ)*b^2/1024)
  have each (a : ZMod N) : ((Z a).card : ℝ) * E ≤ 2*(N : ℝ)^n :=
    block_tail A b bp bu (centered a) (centered_bound a) (centered_zero a) (Z a)
      (fun _ hx => (mem_filter.mp hx).2)
  have cover : (B.card : ℝ)*E ≤ 2*((A.card:ℝ)+1)*(2*(N : ℝ)^n) := by
    have cnt : B.card ≤ ∑ a ∈ P, (Z a).card := card_biUnion_le
    calc
      _ ≤ (∑ a ∈ P, ((Z a).card : ℝ)) * E :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast cnt) (Real.exp_pos _).le
      _ ≤ ∑ _a ∈ P, 2*(N : ℝ)^n := by
        rw [sum_mul]
        exact sum_le_sum fun a _ => each a
      _ = (P.card:ℝ)*(2*(N:ℝ)^n) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast pc) (by positivity)
  have half : 2*B.card ≤ X.card := by
    have mr : (N : ℝ)^n ≤ 2^J * (X.card : ℝ) := by exact_mod_cast mass
    have pos : 0 < 4*((A.card:ℝ)+1)*2^J := by positivity
    suffices (2 : ℝ)*B.card ≤ X.card by exact_mod_cast this
    apply (mul_le_mul_iff_right₀ pos).mp
    calc
      _ = (B.card : ℝ)*(8*((A.card:ℝ)+1)*2^J) := by ring
      _ ≤ (B.card : ℝ)*E := mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg _)
      _ ≤ 2*((A.card:ℝ)+1)*(2*(N : ℝ)^n) := cover
      _ ≤ 2*((A.card:ℝ)+1)*(2*(2^J * (X.card : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mr (by norm_num)) (by positivity)
      _ = _ := by ring
  refine ⟨X \ B, sdiff_subset, ?_, ?_⟩
  · have := le_card_sdiff B X
    omega
  intro x hx a
  obtain ⟨xm, avoid⟩ := mem_sdiff.mp hx
  have small (z : ZMod N) (hz : z ∈ P) : |∑ i ∈ A, centered z (x i)| ≤ (q : ℝ) := by
    have bound : |∑ i ∈ A, centered z (x i)| < (A.card : ℝ)*b := by
      apply lt_of_not_ge
      intro bad
      exact avoid (mem_biUnion.mpr ⟨z, hz, mem_filter.mpr ⟨xm, bad⟩⟩)
    rw [show (A.card : ℝ)*b = q from mul_div_cancel₀ _ ap.ne'] at bound
    exact bound.le
  obtain ⟨u,hu,v,hv,lo,hi,left,right⟩ := bracket a
  exact interpolate A two x a u v lo hi left right (small u hu) (small v hv)

end UWideRank

-- UlamMaskedOrdersMeet keeps the following relabeling and encoding
-- helpers private. These are the same proofs for the volume of the
-- lifted family, used here with the smaller threshold set.
namespace UWideRank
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
    unfold UBound.pos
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

open USlice UPacket UPath
variable {n N J M w h t g : ℕ} [NeZero N] {p : ℝ}

-- Same row table as URank.table. Only the hypothesis on the tail
-- and the invocation of typical change.
lemma table (A B : Pool n) (F : Fam n) (a c : Word n) (ha : a ∈ F)
    (ac : A.card ≤ t+J) (bc : B.card ≤ t+J) (meet : t ≤ (A ∩ B).card)
    (fa : Uniform F A) (sp : Spread F A w)
    (mass : n.descFactorial (n-A.card) ≤ 2^J * F.card)
    (le : n ≤ N) (small : 4*n^2 ≤ N)
    (hp : 1 ≤ h) (wp : 0 < w) (cheap : 16*J*h ≤ w) (jh : J ≤ h) (ht : h ≤ t)
    (hg : h ≤ g) (mp : 0 < M) (room : M*(t+J) ≤ g*N)
    (pp : 64*(g:ℝ) ≤ p*w)
    (two : 2 ≤ h)
    (cost : 8*((A.card:ℝ)+1)*2^(J+2) ≤ Real.exp ((A.card:ℝ)*(((h/2:ℕ):ℝ)/A.card)^2/1024)) :
    ∃ X : Finset (Row n N), X.Nonempty ∧ Real.log ((N:ℝ)^n/X.card) ≤ ((J+3:ℕ):ℝ)+1 ∧
      (∀ x ∈ X, ∃ u ∈ F, URank.Free A B c h u ∧ URank.Draw A h u x) ∧
      ∀ i ∉ A, ∀ l : Fin N, ((X.filter fun x => l ∈ URank.colors M (x i)).card:ℝ) ≤ p*X.card := by
  obtain ⟨H,hf,half,free⟩ := URank.discard F A B c hp wp cheap ac bc meet jh fa sp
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
  obtain ⟨X,xe,sx,typ⟩ := UWideRank.typical A two (ht.trans ta) cost E den
  have nx : N^n ≤ 2^(J+3)*X.card := by
    rw [pow_succ 2 (J+2),mul_assoc]
    exact den.trans (Nat.mul_le_mul_left _ sx)
  have xp : 0 < X.card := Nat.pos_of_mul_pos_left ((pow_pos (NeZero.pos _) n).trans_le nx)
  have fixed (x) (hx : x ∈ X) :
      ∃ u ∈ H, (∀ i ∉ A, u.symm i = (z x).symm i) ∧ URank.Draw A h u x := by
    obtain ⟨u,uh,eq⟩ := mem_inflate.mp (good x (xe hx)).1
    exact ⟨u,uh,eq,URank.drawn u (z x) x A (typ x hx) eq (good x (xe hx)).2⟩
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
  exact URank.coarse_price A F a X z wp hg (by omega) mp
    ((Nat.mul_le_mul_left M ac).trans room) pp ha fa sp sz (fun x hx => (good x (xe hx)).2)
    (fun x hx => by
      obtain ⟨u,uh,e,d⟩ := fixed x hx
      exact ⟨u,hf uh,e,d⟩)
end UWideRank

namespace UWideMid

-- Adapt the mark budget from UPoly.grid_sizes (UlamPolylogAnticode).
-- The mark cap is larger, but 2^(6*v) still pays for each unit of k.
private lemma mark_budget {l v a k : ℕ} (vp : 256 ≤ v) (au : a ≤ 2^v)
    (tk : 2^v*l ≤ 2^(3*v)*k) (kp : 0 < k) :
    2^17*(16*a*(2^v*l)+4) ≤ 2^(6*v)*k := by
  have short := Nat.mul_le_mul au tk
  have pos : 0 < 2^v*(2^(3*v)*k) := by positivity
  have top : 2^22*(2^v*(2^(3*v)*k)) ≤ 2^(6*v)*k := by
    rw [← mul_assoc (2^v) (2^(3*v)) k, ← mul_assoc _ _ k, ← pow_add, ← pow_add]
    exact Nat.mul_le_mul_right k (Nat.pow_le_pow_right (by decide) (by omega))
  rw [show (2:ℕ)^22 = 4194304 by norm_num] at top
  rw [mul_assoc 16 a, show (2:ℕ)^17 = 131072 by norm_num]
  omega

-- Only the first two tests of UPoly.grid_terms depend on the new mark cap.
-- The remaining tests follow unchanged from the public UPoly.gridprice.
private lemma mark_tests {v k K : ℕ} (vp : 256 ≤ v) (budget : K ≤ 2^(6*v)*k) :
    let δ := ((2:ℝ)^(8*v))⁻¹
    let H : ℕ := 2^(14*v)*k
    let ρ := 800*((2:ℝ)^(60*v))⁻¹
    (K:ℝ) ≤ δ*H ∧ 32*((δ+2*ρ)*K) ≤ k := by
  intro δ H ρ
  have flag : 2^(8*v)*K ≤ H := by
    refine (Nat.mul_le_mul_left _ budget).trans_eq ?_
    unfold H
    rw [← mul_assoc,← pow_add,show 8*v+6*v = 14*v by omega]
  have bill : 64*K ≤ 2^(8*v)*k := by
    refine (Nat.mul_le_mul_left 64 budget).trans ?_
    rw [show (64:ℕ) = 2^6 by norm_num, ← mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_right k (Nat.pow_le_pow_right (by decide) (by omega))
  have rate : (2:ℕ)^(8*v)*(2*800) ≤ 2^(60*v) := by
    refine (Nat.mul_le_mul_left _ (show 2*800 ≤ 2^11 by norm_num)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have eps : 2*ρ ≤ δ := by
    unfold ρ δ
    rw [← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (by positivity),
      le_inv_mul_iff₀ (by positivity)]
    exact_mod_cast rate
  constructor
  · unfold δ
    rw [le_inv_mul_iff₀ (by positivity)]
    exact_mod_cast flag
  · calc
      _ ≤ 32*((δ+δ)*(K:ℝ)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (add_le_add le_rfl eps) (by positivity))
        (by norm_num)
      _ = δ*(64*(K:ℝ)) := by ring
      _ ≤ _ := by
        unfold δ
        rw [inv_mul_le_iff₀ (by positivity)]
        exact_mod_cast bill

-- Take the largest number of auxiliary colors permitted by the shift count.
private lemma channel_width {v a k K : ℕ} (vp : 256 ≤ v) (av : 65536*v ≤ a)
    (kl : 2^(4*a) ≤ k) (budget : K ≤ 2^(6*v)*k) :
    let D : ℕ := 2^(120*v)
    let L : ℕ := k/(16*D)
    0 < L ∧ 4*L ≤ k ∧ 4096*K ≤ L^2 ∧ 16*(L*D) ≤ k := by
  intro D L
  let Q := 16*D
  have dp : 0 < D := by unfold D; positivity
  have qp : 0 < Q := by unfold Q; positivity
  have qe : Q = 2^(120*v+4) := by
    unfold Q D
    rw [pow_add, mul_comm] <;> rfl
  have qk : Q ≤ k := by
    rw [qe]
    exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 120*v+4 ≤ 4*a)).trans kl
  have lp : 0 < L := Nat.div_pos qk qp
  have room : 16*(L*D) ≤ k := by
    have h : L*Q ≤ k := Nat.div_mul_le_self k Q
    exact le_trans (le_of_eq (show 16*(L*D) = L*Q by unfold Q; ring)) h
  have thick : L ≤ L*D := Nat.le_mul_of_pos_right _ dp
  have wide : (2*Q)^2 * (4096*2^(6*v)) ≤ k := by
    have double : 2*Q = 2^(120*v+5) := by
      rw [qe]
      exact (pow_succ' (2:ℕ) (120*v+4)).symm
    rw [double, show (4096:ℕ) = 2^12 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (by omega : (120*v+5)*2+(12+6*v) ≤ 4*a)).trans kl
  have twice : k ≤ 2*Q*L := by
    calc
      k = Q*L + k%Q := (Nat.div_add_mod k Q).symm
      _ ≤ Q*L + Q*L :=
        Nat.add_le_add le_rfl ((Nat.mod_lt k qp).le.trans (Nat.le_mul_of_pos_right _ lp))
      _ = _ := by ring
  refine ⟨lp,by omega,?_,room⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2*Q)^2 by positivity)
  calc
    _ ≤ (2*Q)^2 * (4096*(2^(6*v)*k)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ budget)
    _ = ((2*Q)^2 * (4096*2^(6*v)))*k := by ring
    _ ≤ k*k := Nat.mul_le_mul_right _ wide
    _ ≤ 2*Q*L*(2*Q*L) := Nat.mul_le_mul twice twice
    _ = _ := by ring

private lemma channel_gain (v : ℕ) :
    1 ≤ ((2^(120*v):ℕ):ℝ)*(800*((2:ℝ)^(60*v))⁻¹)^2 := by
  have eq : ((2^(120*v):ℕ):ℝ) = ((2:ℝ)^(60*v))^2 := by
    rw [← pow_mul, show 60*v*2 = 120*v by omega]
    norm_cast
  rw [eq, mul_pow, inv_pow, mul_left_comm, mul_inv_cancel₀ (by positivity)]
  norm_num

lemma middle
    (couple : ∀ {n N J k K D L : ℕ} [Fact N.Prime] [NeZero D] [NeZero L] {ρ : ℝ},
      0 < ρ → 1 ≤ (D:ℝ)*ρ^2 → K=2^17*(J+4) → 2*L ≤ N → 4*L ≤ k →
      4096*K ≤ L^2 → 16*(L*D) ≤ k → ULong.Ordinary n N J k K ρ)
    {n t d a v : ℕ} (dn : n=d+t) (ht : 4 ≤ t) (vp : 256 ≤ v)
    (av : 65536*v ≤ a) (au : a ≤ 2^v) (_tt : t+2 ≤ 2^(2^v))
    (l : ℕ) (high : 2^(6*a) < l) (lt : l ≤ t) :
    UFinal.Meet n t (16*a*(2^v*l)) (t/2) d (10*(l/2^(2*v)+1)) := by
  obtain ⟨tk,width,_,kl,_,rate,bill⟩ := UFinal.midprice vp av au high lt
  let k := l/2^(2*v)+1
  let J := 16*a*(2^v*l)
  let K := 2^17*(J+4)
  let D : ℕ := 2^(120*v)
  let L := k/(16*D)
  let ρ := 800*((2:ℝ)^(60*v))⁻¹
  have kp : 0 < k := Nat.succ_pos _
  have budget : K ≤ 2^(6*v)*k := mark_budget vp au tk kp
  obtain ⟨hs,lr⟩ := mark_tests vp budget
  obtain ⟨sz,lp,cap,price,_,_,ld⟩ := UPoly.gridprice vp av au lt tk kl width
  obtain ⟨lp',four,square,lines⟩ := channel_width vp av kl budget
  obtain ⟨N,large,prime⟩ := Nat.exists_infinite_primes (4*n^2+n+2*L)
  haveI : Fact N.Prime := ⟨prime⟩
  haveI : NeZero D := ⟨by unfold D; positivity⟩
  haveI : NeZero L := ⟨lp'.ne'⟩
  have le : n ≤ N := by omega
  have space : 4*n^2 ≤ N := by omega
  have rp : 0 < ρ := by unfold ρ; positivity
  have pair : ULong.Ordinary n N J k K ρ :=
    couple (D:=D) (L:=L) rp (channel_gain v) rfl (by omega) four square lines
  have pp : 0 < ((2:ℝ)^(a*k))⁻¹ := by positivity
  intro F anti A B H I a₀ c ha hc hf ig ac bc meet fa gb sf sg mf mg
  refine ulam_ordinary_orders_loss le space kp (by omega) rp.le pair pp rate bill
    (by positivity) (by positivity) (by positivity)
    sz lp cap price hs lr ld A B H I a₀ c ha hc ac bc meet fa gb sf sg mf mg ?_
  intro x hx y hy
  have := anti x (hf hx) y (ig hy)
  omega

end UWideMid

namespace UWideEnd

-- The powers for the final mask allow the larger cap on marked labels.
private lemma room_bounds {u a J : ℕ} (ap : 64 ≤ a)
    (large : 262144*a ≤ u) (ju : J ≤ 2^(7*a)) :
    J ≤ 2^u ∧ 4096*(4+2^17*(J+6)) ≤ 2^(u/4) := by
  refine ⟨ju.trans (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
  have pos : 0 < (2:ℕ)^(7*a) := by positivity
  calc
    _ ≤ 2^33 * 2^(7*a) := by
      rw [show (2:ℕ)^17 = 131072 by norm_num,
        show (2:ℕ)^33 = 8589934592 by norm_num]
      omega
    _ = 2^(33+7*a) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private lemma incidence_price {u K : ℕ} (cap : 4096*(4+K) ≤ 2^(u/4)) :
    let p := ((2:ℝ)^u)⁻¹
    let ρ := ((2:ℝ)^(u/4))⁻¹
    16*((2*K:ℕ):ℝ)*(p+2*ρ) ≤ 1 := by
  intro p ρ
  have rate : p ≤ ρ := by
    unfold p ρ
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.div_le_self _ _))
  have count : 16*(2*K)*3 ≤ 2^(u/4) := by omega
  calc
    _ ≤ 16*((2*K:ℕ):ℝ)*(3*ρ) :=
      mul_le_mul_of_nonneg_left (by linarith only [rate]) (by positivity)
    _ ≤ _ := by
      unfold ρ
      rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
      exact_mod_cast count

private lemma noise (u : ℕ) :
    let R : ℕ := 2^(2*(u/4))
    let ρ := ((2:ℝ)^(u/4))⁻¹
    1 ≤ (R:ℝ)*ρ^2 := by
  intro R ρ
  have eq : ((2:ℕ)^(u/4))^2 ≤ R := by
    unfold R
    rw [← pow_mul, mul_comm (u/4)] <;> exact le_rfl
  unfold ρ
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast eq

-- Each coarse bin meets at most N/B+1 original priorities.
private lemma mask_price {u K N : ℕ} (cap : 4096*(4+K) ≤ 2^(u/4)) (bn : 2^u ≤ N) :
    let B : ℕ := 2^u
    let R : ℕ := 2^(2*(u/4))
    8*R*(4*(4+K)*(8*(N/B)+1)) ≤ N := by
  intro B R
  have bp : 0 < B := by unfold B; positivity
  have qp : 1 ≤ N/B := (Nat.le_div_iff_mul_le bp).mpr (by rw [one_mul]; exact bn)
  have spare : R * 2^(u/4) ≤ B := by
    unfold R B
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 8*R*(4*(4+K)*(9*(N/B))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = R*(288*(4+K))*(N/B) := by ring
    _ ≤ (R*2^(u/4))*(N/B) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega : 288*(4+K) ≤ 2^(u/4)))
    _ ≤ B*(N/B) := Nat.mul_le_mul_right _ spare
    _ ≤ N := Nat.mul_div_le _ _

-- Width rounding and the terminal room estimate are the corresponding
-- private lemmas of UlamPolylogAnticode, with unchanged arithmetic.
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

lemma price {t N u v a J : ℕ} (hp : 64 ≤ u) (vp : 256 ≤ v) (vu : v ≤ u) (ap : 64 ≤ a)
    (large : 262144*a ≤ u) (tl : 2^(7*u) ≤ t) (tu : t ≤ 2^(8*u))
    (ju : J ≤ 2^(7*a)) (tn : t ≤ N) :
    let K : ℕ := 2^17*(J+6)
    let D : ℕ := 2^(4*u)
    let p := ((2:ℝ)^u)⁻¹
    let h : ℕ := 2^(5*u)
    let g : ℕ := 16*h
    let B : ℕ := 2^u
    let R : ℕ := 2^(2*(u/4))
    let ρ := ((2:ℝ)^(u/4))⁻¹
    ∃ M : ℕ, 16*((2*K:ℕ):ℝ)*(p+2*ρ) ≤ 1 ∧ 1 ≤ (R:ℝ)*ρ^2 ∧
      32*B*R ≤ D ∧ B ≤ N ∧ 8*R*(4*(4+K)*(8*(N/B)+1)) ≤ N ∧ M ≤ N/B ∧
      16*J*h ≤ t/2 ∧ 3*J+2*D+2*K ≤ h ∧ h ≤ t ∧ h ≤ g ∧ 0 < M ∧
      M*(t+J) ≤ g*N ∧ 5*h*N ≤ t*M ∧ 64*(g:ℝ) ≤ p*(↑(t/2):ℝ) := by
  intro K D p h g B R ρ
  obtain ⟨j,cap⟩ := room_bounds ap large ju
  have kp : 64*K ≤ 2^u :=
    ((Nat.mul_le_mul (by decide : 64 ≤ 4096) (Nat.le_add_left K 4)).trans cap).trans
      (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _))
  have tp : 0 < t := lt_of_lt_of_le (by positivity) tl
  have hn : 0 < h := by unfold h; positivity
  have bn : B ≤ N := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (by omega : u ≤ 7*u)).trans (tl.trans tn)
  have mask : 32*B*R ≤ D := by
    unfold B D R
    rw [show (32:ℕ) = 2^5 by norm_num, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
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
  obtain ⟨M,fit,mp,span,cover⟩ := width tp hn tn jt budget
  have mb : M ≤ N/B := by
    apply (Nat.le_div_iff_mul_le (by unfold B; positivity : 0 < B)).mpr
    exact (Nat.mul_le_mul_right B (Nat.le_mul_of_pos_left M (by decide : 0 < 5))).trans fit
  refine ⟨M,incidence_price (u:=u) (K:=K) cap,noise u,mask,bn,
    mask_price (u:=u) (K:=K) cap bn,mb,?_,?_,ht,
    Nat.le_mul_of_pos_left _ (by decide : 0 < 16),mp,span,cover,?_⟩
  · rw [show 16*J*h = J*(16*h) by ring]
    exact (Nat.mul_le_mul j (Nat.le_mul_of_pos_left _ (by decide : 0 < 64))).trans reserve
  · have ud : 2^u ≤ D := Nat.pow_le_pow_right (by decide) (by omega)
    have dh : 8*D ≤ h := by
      unfold D h
      rw [show (8:ℕ)=2^3 by norm_num,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact endroom j kp ud dh
  · unfold p g
    rw [le_inv_mul_iff₀ (by positivity)]
    exact_mod_cast reserve

-- A rank tail with two test cells per expected-rank bin, at half tolerance.
lemma dkwprice {t u v a J l : ℕ} (hp : 64 ≤ u) (vp : 256 ≤ v) (vu : v ≤ u) (ap : 64 ≤ a)
    (large : 262144*a ≤ u) (tl : 2^(7*u) ≤ t) (tu : t ≤ 2^(8*u))
    (ju : J ≤ 2^(7*a)) (lt : t ≤ l) (lu : l ≤ t+J) :
    8*((l:ℝ)+1)*2^(J+2) ≤ Real.exp ((l:ℝ)*(((2^(5*u)/2:ℕ):ℝ)/l)^2/1024) := by
  let h : ℕ := 2^(5*u)/2
  obtain ⟨j,_⟩ := room_bounds ap large ju
  let E := 8*u+J+7
  have len : l ≤ 2^(8*u+1) := by
    have jt : J ≤ 2^(8*u) := j.trans (Nat.pow_le_pow_right (by decide) (by omega))
    rw [pow_succ]
    omega
  have size : l+1 ≤ 2^(8*u+2) := by
    rw [pow_succ (2:ℕ) (8*u+1)]
    have pos : 0 < (2:ℕ)^(8*u+1) := by positivity
    omega
  have left : 8*(l+1)*2^(J+2) ≤ 2^E := by
    calc
      _ ≤ 8*2^(8*u+2)*2^(J+2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ size)
      _ = 2^E := by
        rw [show (8:ℕ)=2^3 by norm_num,← pow_add,← pow_add]
        congr 1
        unfold E
        omega
  have el : E ≤ 2^(u+4) := by
    have up : u+1 ≤ 2^u := Nat.lt_two_pow_self (n := u)
    unfold E
    rw [pow_add,show (2:ℕ)^4 = 16 by norm_num]
    omega
  have low : 2^(5*u-1) ≤ h := by
    unfold h
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 5*u)] <;> exact le_rfl
  have bill : E*l*1024 ≤ h^2 := by
    calc
      _ ≤ 2^(u+4)*2^(8*u+1)*1024 := Nat.mul_le_mul_right _ (Nat.mul_le_mul el len)
      _ ≤ (2^(5*u-1))^2 := by
        rw [show (1024:ℕ)=2^10 by norm_num,← pow_add,← pow_add,← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.pow_le_pow_left low _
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

end UWideEnd

namespace UWideEnd
open Finset UBound USlice
lemma meet {n t d J u v a : ℕ}
    (dn : n=d+t) (ht : 4 ≤ t) (hu : 64 ≤ u) (vp : 256 ≤ v) (vu : v ≤ u) (ap : 64 ≤ a)
    (large : 262144*a ≤ u) (tl : 2^(7*u) ≤ t) (tu : t ≤ 2^(8*u))
    (_tt : t+2 ≤ 2^(2^v)) (ju : J ≤ 2^(7*a)) :
    UFinal.Meet n t J (t/2) d 0 := by
  classical
  obtain ⟨N,roomN,prime⟩ := Nat.exists_infinite_primes (4*n^2+n)
  haveI : Fact N.Prime := ⟨prime⟩
  have le : n ≤ N := by omega
  have space : 4*n^2 ≤ N := by omega
  obtain ⟨M,inc,budget,lines,bn,cost,mb,ex,large',ht',hg,mp,room,pay,pp⟩ :=
    price hu vp vu ap large tl tu ju (show t ≤ N by omega)
  have hp : 2 ≤ (2:ℕ)^(5*u) :=
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ 5*u by omega))
  have wp : 0 < t/2 := by omega
  have jh : J ≤ 2^(5*u) := by omega
  intro F anti A B G H a₀ c ha hc gf hf ac bc meet fa gb sf sg mf mg
  have ea := dkwprice hu vp vu ap large tl tu ju (meet.trans (card_le_card inter_subset_left)) ac
  have eb := dkwprice hu vp vu ap large tl tu ju (meet.trans (card_le_card inter_subset_right)) bc
  obtain ⟨X,xn,xm,xx,xs⟩ := UWideRank.table A B G a₀ c ha ac bc meet fa sf mf
    le space (by omega) wp ex jh ht' hg mp room pp hp ea
  obtain ⟨Y,yn,ym,yy,ys⟩ := UWideRank.table B A H c a₀ hc bc ac (by rwa [inter_comm]) gb sg mg
    le space (by omega) wp ex jh ht' hg mp room pp hp eb
  have rp : 0 < ((2:ℝ)^(u/4))⁻¹ := by positivity
  have pn : 0 < ((2:ℝ)^u)⁻¹ := by positivity
  obtain ⟨x,hx,y,hy,r,S,sz,sums,mask⟩ := ulam_uniform_selection rp pn inc budget rfl (by positivity)
    lines bn cost mp mb X Y xn yn xm ym (univ \ (A ∪ B))
    (fun i hi => xs i (fun ia => (mem_sdiff.mp hi).2 (mem_union_left _ ia)))
    (fun i hi => ys i (fun ib => (mem_sdiff.mp hi).2 (mem_union_right _ ib)))
  obtain ⟨z,uf,fr,dx⟩ := xx x hx
  obtain ⟨w,vg,fs,dy⟩ := yy y hy
  have cross : t ≤ ulam_lcs n z w := by
    have := anti z (gf uf) w (hf vg)
    omega
  exact URank.exact_match A B (fa a₀ ha z uf) (gb c hc w vg) dx dy ac bc meet fr fs r S sz sums mask
    mp (by omega) pay large' cross
end UWideEnd

open UBound

theorem ulam_uniform_cylinder :
    ∃ T : ℕ, ∀ n t d : ℕ, n=d+t → T ≤ t →
      ∀ F : Fam n, Anti F d → (2*t+1)*n.descFactorial d ≤ (2*t+2)*F.card →
        ∃ (V : Pool n) (v : Word n), V.card=t ∧ ∃ G ⊆ F, (∀ a ∈ G, Same a v V) ∧
        G.card ≤ n.descFactorial d ∧ 2^((Nat.clog 2 (t+2))^12)*(F.card-G.card) ≤ n.descFactorial d := by
  classical
  obtain ⟨T,h⟩ := ulam_uniform_concentration (@UWideMid.middle @ulam_uniform_pairing) @UWideEnd.meet
  refine ⟨T,fun n t d dn ht F anti big => ?_⟩
  obtain ⟨V,v,vt,G,gf,pure,tiny⟩ := h n t d dn ht F anti big
  refine ⟨V,v,vt,G,gf,pure,?_,tiny⟩
  let Q := Finset.univ \ V
  have eq : Q.card = d := by
    unfold Q
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ V),Finset.card_univ,Fintype.card_fin,vt]
    omega
  have sub : G ⊆ cylinder v Q := by
    intro x hx
    rw [mem_cylinder]
    exact (pure x hx).mono (by intro i; simp [Q])
  exact (Finset.card_le_card sub).trans_eq (by rw [card_cylinder,eq])
