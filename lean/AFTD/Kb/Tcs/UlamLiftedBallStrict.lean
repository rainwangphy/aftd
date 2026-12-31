import AFTD.Prelude
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_lifted_ball_strict

Topic: combinatorics   Node: ae046533b2ac

Provenance: helper lemma. IN-3659, OP-4544. Conjecture 1 in arXiv:2403.02276. Theorems 1.1 and 1.2 and §6 of arXiv:2612.40620 give an exponential sufficient threshold and ask to lower it. Helper for ulam_polynomial_anticode. Comparison for lifted balls as in arXiv:2612.40620 §3. Uses a direct count with n>4d².

Suppose h>0, |Q|+2h=d and n>4d². If every permutation of a family F is within distance h from a fixed permutation b off Q, then |F| is strictly below the falling factorial (n)_d.
-/

namespace UBound
open Finset
variable {n d h : ℕ}

noncomputable def cylinder (b : Word n) (Q : Pool n) : Fam n := by
  classical
  exact univ.filter fun a => Same a b (univ \ Q)

lemma mem_cylinder {a b : Word n} {Q : Pool n} : a ∈ cylinder b Q ↔ Same a b (univ \ Q) := by
  classical
  simp only [cylinder, mem_filter, mem_univ, true_and]

-- Assign the free positions first. Match the two remaining sets of positions in order.
private lemma cylinder_extend (b : Word n) (Q : Pool n) (f : ↥Q ↪ Fin n) :
    ∃ a ∈ cylinder b Q, ∀ i : ↥Q, a.symm i = f i := by
  classical
  let A : Pool n := (univ \ Q).image b.symm
  let J : Pool n := univ.image f
  let B : Pool n := univ \ J
  have js : J.card = Q.card := by
    unfold J
    rw [card_image_of_injective _ f.injective, card_univ, Fintype.card_coe]
  have size : B.card = A.card := by
    unfold B A
    rw [card_image_of_injective _ b.symm.injective, card_sdiff_of_subset (subset_univ J),
      card_sdiff_of_subset (subset_univ Q), js]
  let e : ↥A ≃o ↥B := (A.orderIsoOfFin rfl).symm.trans (B.orderIsoOfFin size)
  let src (i : Fin n) (hi : i ∉ Q) : ↥A :=
    ⟨b.symm i, mem_image.mpr ⟨i, mem_sdiff.mpr ⟨mem_univ _, hi⟩, rfl⟩⟩
  let p (i : Fin n) : Fin n :=
    if hi : i ∈ Q then f ⟨i,hi⟩ else (e (src i hi)).val
  have inJ (i : Fin n) (hi : i ∈ Q) : p i ∈ J := by
    dsimp only [p]
    rw [dif_pos hi]
    exact mem_image_of_mem _ (mem_univ _)
  have outJ (i : Fin n) (hi : i ∉ Q) : p i ∉ J := by
    dsimp only [p]
    rw [dif_neg hi]
    exact (mem_sdiff.mp (e (src i hi)).property).2
  have inj : Function.Injective p := by
    intro i j h
    by_cases hi : i ∈ Q
    · by_cases hj : j ∈ Q
      · dsimp only [p] at h
        rw [dif_pos hi, dif_pos hj] at h
        exact congrArg Subtype.val (f.injective h)
      exact (outJ j hj (h ▸ inJ i hi)).elim
    by_cases hj : j ∈ Q
    · exact (outJ i hi (h.symm ▸ inJ j hj)).elim
    dsimp only [p] at h
    rw [dif_neg hi, dif_neg hj] at h
    have same : src i hi = src j hj := e.injective (Subtype.ext h)
    exact b.symm.injective (congrArg Subtype.val same)
  let a : Word n := (Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj)).symm
  refine ⟨a, mem_cylinder.mpr ?_, ?_⟩
  · intro i hi j hj
    have ni := (mem_sdiff.mp hi).2
    have nj := (mem_sdiff.mp hj).2
    change ((p i).val < (p j).val ↔ (b.symm i).val < (b.symm j).val)
    dsimp only [p]
    rw [dif_neg ni, dif_neg nj]
    exact e.lt_iff_lt (x := src i ni) (y := src j nj)
  · intro i
    change p i.val = f i
    dsimp only [p]
    rw [dif_pos i.property]

lemma card_cylinder (b : Word n) (Q : Pool n) :
    (cylinder b Q).card = n.descFactorial Q.card := by
  classical
  let code (a : Word n) : ↥Q ↪ Fin n :=
    ⟨fun i => a.symm i, fun _ _ h => Subtype.ext (a.symm.injective h)⟩
  have bij : (cylinder b Q).card = (univ : Finset (↥Q ↪ Fin n)).card := by
    refine Finset.card_bij (fun a _ => code a) (fun _ _ => mem_univ _) ?_ ?_
    · intro a ha c hc eq
      apply fill a c Q ((mem_cylinder.mp ha).trans (mem_cylinder.mp hc).symm)
      intro x hx
      exact congrArg (fun f : ↥Q ↪ Fin n => (f ⟨x,hx⟩).val) eq
    · intro f _
      obtain ⟨a, ha, e⟩ := cylinder_extend b Q f
      exact ⟨a, ha, Function.Embedding.ext e⟩
  rw [bij, card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]

-- At step k+1 at most k earlier choices can be repeated.
private lemma desc_loss (n k : ℕ) :
    n * n^k ≤ n * n.descFactorial k + k^2 * n^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have one : n * n.descFactorial k ≤ n.descFactorial (k+1) + k * n^k := by
      rw [Nat.descFactorial_succ]
      calc
        _ ≤ (n - k + k) * n.descFactorial k := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := by
          rw [add_mul]
          exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _))
    have inc : k^2 + k ≤ (k+1)^2 := by nlinarith
    rw [pow_succ n k]
    linarith only [Nat.mul_le_mul_left n ih, Nat.mul_le_mul_left n one,
      Nat.mul_le_mul_right (n^k*n) inc]

lemma desc_lower (hn : 4*d^2 < n) : n^d < 2*n.descFactorial d := by
  have np : 0 < n := by omega
  have small : 2*d^2 < n := by omega
  have pw : 0 < n^d := by positivity
  by_contra! no
  linarith only [desc_loss n d, Nat.mul_le_mul_left n no,
    Nat.mul_lt_mul_of_pos_right small pw]

lemma cylinder_cover (F : Fam n) (b : Word n) (Q : Pool n) (hn : 0 < n) (hh : h ≤ n)
    (hf : ∀ a ∈ F, dist a b (univ \ Q) ≤ h) :
    F.card ≤ n.choose h * n^(Q.card + h) := by
  classical
  let H := (univ : Pool n).powersetCard h
  let Y (E : Pool n) := cylinder b (Q ∪ E)
  have sub : F ⊆ H.biUnion Y := by
    intro a ha
    obtain ⟨U,_,eu,same⟩ := deletion a b (univ \ Q)
    have cap : h ≤ (univ : Pool n).card := by simpa using hh
    obtain ⟨E, ue, es, eq⟩ := Finset.exists_subsuperset_card_eq
      (subset_univ U) (eu.le.trans (hf a ha)) cap
    refine mem_biUnion.mpr ⟨E, mem_powersetCard.mpr ⟨es, eq⟩,
      mem_cylinder.mpr (same.mono ?_)⟩
    intro i hi
    obtain ⟨hi, no⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hi, fun hq => no (mem_union_left _ hq)⟩,
      fun hu => no (mem_union_right _ (ue hu))⟩
  calc
      F.card ≤ (H.biUnion Y).card := card_le_card sub
      _ ≤ ∑ E ∈ H, (Y E).card := card_biUnion_le
      _ ≤ ∑ _E ∈ H, n^(Q.card + h) := by
        apply sum_le_sum
        intro E he
        have eq := (mem_powersetCard.mp he).2
        unfold Y
        rw [card_cylinder]
        apply (Nat.descFactorial_le_pow _ _).trans
        apply Nat.pow_le_pow_right hn
        exact (card_union_le Q E).trans (by rw [eq])
      _ = _ := by
        rw [sum_const, Nat.nsmul_eq_mul]
        unfold H
        rw [card_powersetCard, card_univ, Fintype.card_fin]

lemma large_twice (F : Fam n) (b : Word n) (Q : Pool n) (hh : 2 ≤ h)
    (eq : Q.card + 2*h = d) (hn : 4*d^2 < n)
    (hf : ∀ a ∈ F, dist a b (univ \ Q) ≤ h) : 2*F.card ≤ n^d := by
  have hle : h ≤ n := by
    have ds : d ≤ d^2 := by
      rw [pow_two]
      exact (mul_one d).symm.le.trans (Nat.mul_le_mul_left _ (show 1 ≤ d by omega))
    omega
  have fac : 2 ≤ h.factorial :=
    (show 2 ≤ Nat.factorial 2 by decide).trans (Nat.factorial_le hh)
  have bound : 2*n.choose h ≤ n^h := by
    refine (Nat.mul_le_mul_right _ fac).trans ?_
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  calc
    2*F.card ≤ 2*(n.choose h * n^(Q.card+h)) :=
      Nat.mul_le_mul_left _ (cylinder_cover F b Q (by omega) hle hf)
    _ = (2*n.choose h) * n^(Q.card+h) := (mul_assoc _ _ _).symm
    _ ≤ n^h * n^(Q.card+h) := Nat.mul_le_mul_right _ bound
    _ = n^d := by rw [← pow_add, show h + (Q.card+h) = d by omega]

lemma large (F : Fam n) (b : Word n) (Q : Pool n) (hh : 2 ≤ h)
    (eq : Q.card + 2*h = d) (hn : 4*d^2 < n)
    (hf : ∀ a ∈ F, dist a b (univ \ Q) ≤ h) : F.card < n.descFactorial d := by
  have lim := large_twice F b Q hh eq hn hf
  have lower := desc_lower hn
  omega

end UBound

namespace UBound
open Finset
variable {n d : ℕ}

-- An adjacent move to the left is already a right move of its neighbor.
private lemma one_swap {a b : Word n} {S : Pool n} {x : Fin n}
    (hx : x ∈ S) (h : Same a b (S \ {x})) (adj : rk a S x + 1 = rk b S x) :
    ∃ y ∈ S, Same a b (S \ {y}) ∧ rk b S y < rk a S y := by
  let A := S.filter fun z => pos a z < pos a x
  let B := S.filter fun z => pos b z < pos b x
  have sizes : A.card + 1 = B.card := adj
  obtain ⟨y, yb, ya⟩ := exists_mem_notMem_of_card_lt_card (show A.card < B.card by omega)
  obtain ⟨ys, yx⟩ := mem_filter.mp yb
  have ne : y ≠ x := fun e => yx.ne (congrArg (pos b) e)
  have ax : pos a x < pos a y := by
    have le : pos a x ≤ pos a y := le_of_not_gt (fun h' => ya (mem_filter.mpr ⟨ys, h'⟩))
    exact lt_of_le_of_ne le (fun h' => ne (a.symm.injective (Fin.ext h'.symm)))
  have hy : y ∈ S \ {x} := mem_sdiff.mpr ⟨ys, fun h' => ne (mem_singleton.mp h')⟩
  have eq : insert y A = B := by
    apply eq_of_subset_of_card_le
    · intro z hz
      rcases mem_insert.mp hz with e | za
      · exact e.symm ▸ yb
      obtain ⟨zs, zx⟩ := mem_filter.mp za
      have zne : z ≠ x := fun e => zx.ne (congrArg (pos a) e)
      have zm : z ∈ S \ {x} := mem_sdiff.mpr ⟨zs, fun h' => zne (mem_singleton.mp h')⟩
      have zy := (h z zm y hy).mp (zx.trans ax)
      exact mem_filter.mpr ⟨zs, zy.trans yx⟩
    · rw [card_insert_of_notMem ya, sizes]
  have cmp (z : Fin n) (zs : z ∈ S) (zy : z ≠ y) :
      pos a z < pos a x ↔ pos b z < pos b x := by
    have zz : z ∈ insert y A ↔ z ∈ B := by rw [eq]
    simpa [A, B, zs, zy] using zz
  refine ⟨y, ys, ?_, ?_⟩
  · intro i hi j hj
    obtain ⟨is, iy⟩ := mem_sdiff.mp hi
    obtain ⟨js, jy⟩ := mem_sdiff.mp hj
    by_cases jx : j = x
    · subst j
      exact cmp i is (fun he => iy (mem_singleton.mpr he))
    by_cases ix : i = x
    · subst i
      have aj : pos a j ≠ pos a x := fun e => jx (a.symm.injective (Fin.ext e))
      have bj : pos b j ≠ pos b x := fun e => jx (b.symm.injective (Fin.ext e))
      have c := cmp j js (fun he => jy (mem_singleton.mpr he))
      omega
    exact h i (mem_sdiff.mpr ⟨is, fun he => ix (mem_singleton.mp he)⟩)
      j (mem_sdiff.mpr ⟨js, fun he => jx (mem_singleton.mp he)⟩)
  · unfold rk
    apply card_lt_card
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨zs, zy⟩ := mem_filter.mp hz
      have zx : z ≠ x := fun e => (zy.trans yx).ne (congrArg (pos b) e)
      have zm : z ∈ S \ {x} := mem_sdiff.mpr ⟨zs, fun he => zx (mem_singleton.mp he)⟩
      exact mem_filter.mpr ⟨zs, (h z zm y hy).mpr zy⟩
    · intro sub
      have bad := sub (mem_filter.mpr ⟨hx, ax⟩)
      exact lt_asymm yx (mem_filter.mp bad).2

private def one_key (i j : ℕ) : ℕ × ℕ := if i < j then (i, j - 1) else (i - 1, j)

private lemma one_key_inj {i j u v : ℕ} (h : i < j ∨ j+1 < i) (g : u < v ∨ v+1 < u)
    (eq : one_key i j = one_key u v) : i = u ∧ j = v := by
  unfold one_key at eq
  split_ifs at eq <;> simp only [Prod.mk.injEq] at eq <;> omega

private def one_record (a b : Word n) (S : Pool n) : Option (ℕ × ℕ) → Prop
  | none => Same a b S
  | some key => ∃ x ∈ S, Same a b (S \ {x}) ∧
      (rk b S x < rk a S x ∨ rk a S x + 1 < rk b S x) ∧
      key = one_key (rk b S x) (rk a S x)

private def one_keys (s : ℕ) : Finset (Option (ℕ × ℕ)) :=
  insert none (((range (s-1)) ×ˢ (range (s-1))).image some)

private lemma one_keys_bound (s : ℕ) : (one_keys s).card ≤ (s-1)^2 + 1 := by
  unfold one_keys
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  exact card_image_le.trans (by rw [card_product, card_range, pow_two])

private lemma one_rk_bound (a : Word n) (S : Pool n) {x : Fin n} (hx : x ∈ S) :
    rk a S x < S.card := by
  unfold rk
  exact card_lt_card ⟨filter_subset _ _, fun h => lt_irrefl _ (mem_filter.mp (h hx)).2⟩

private lemma one_encode {a b : Word n} {S : Pool n} (hf : dist a b S ≤ 1) :
    ∃ k ∈ one_keys S.card, one_record a b S k := by
  have moved (x : Fin n) (hx : x ∈ S) (same : Same a b (S \ {x}))
      (dir : rk b S x < rk a S x ∨ rk a S x + 1 < rk b S x) :
      ∃ k ∈ one_keys S.card, one_record a b S k := by
    let k := one_key (rk b S x) (rk a S x)
    refine ⟨some k, ?_, x, hx, same, dir, rfl⟩
    refine mem_insert_of_mem (mem_image.mpr ⟨k, ?_, rfl⟩)
    have ha := one_rk_bound a S hx
    have hb := one_rk_bound b S hx
    simp only [k, one_key]
    split_ifs <;> simp only [mem_product, mem_range] <;> omega
  obtain ⟨U, us, sz, same⟩ := deletion a b S
  by_cases z : U.card = 0
  · have emp := card_eq_zero.mp z
    refine ⟨none, mem_insert_self _ _, ?_⟩
    simpa [one_record, emp] using same
  have single : U.card = 1 := by omega
  obtain ⟨x, rfl⟩ := card_eq_one.mp single
  have hx : x ∈ S := us (mem_singleton_self x)
  by_cases hr : rk a S x = rk b S x
  · refine ⟨none, mem_insert_self _ _, fillRank a b S {x} same ?_⟩
    intro y hy
    have e : y = x := mem_singleton.mp (mem_inter.mp hy).2
    exact e.symm ▸ hr
  by_cases adj : rk a S x + 1 = rk b S x
  · obtain ⟨y, hy, same', gt⟩ := one_swap hx same adj
    exact moved y hy same' (Or.inl gt)
  exact moved x hx same (by omega)

private lemma one_decode {a b c : Word n} {S : Pool n} {k : Option (ℕ × ℕ)}
    (ha : one_record a b S k) (hc : one_record c b S k) : Same a c S := by
  cases k with
  | none =>
    change Same a b S at ha
    change Same c b S at hc
    exact ha.trans hc.symm
  | some p =>
    obtain ⟨x, hx, ax, dx, px⟩ := ha
    obtain ⟨y, hy, cy, dy, py⟩ := hc
    obtain ⟨base, target⟩ := one_key_inj dx dy (px.symm.trans py)
    have xy : x = y := by
      by_contra ne
      have diff : pos b x ≠ pos b y := fun h => ne (b.symm.injective (Fin.ext h))
      rcases lt_or_gt_of_ne diff with h | h
      · exact ((rk_lt (a := b) hx hy).mpr h).ne base
      · exact ((rk_lt (a := b) hy hx).mpr h).ne base.symm
    subst y
    refine fillRank a c S {x} (ax.trans cy.symm) ?_
    intro z hz
    have eq : z = x := mem_singleton.mp (mem_inter.mp hz).2
    exact eq.symm ▸ target

lemma one_bound (F : Fam n) (b : Word n) (Q : Pool n)
    (hf : ∀ a ∈ F, dist a b (univ \ Q) ≤ 1) :
    F.card ≤ ((n - Q.card - 1)^2 + 1) * n.descFactorial Q.card := by
  classical
  let S := univ \ Q
  let K := one_keys S.card
  let G (k : Option (ℕ × ℕ)) := F.filter fun a => one_record a b S k
  have cover : F ⊆ K.biUnion G := by
    intro a ha
    obtain ⟨k, hk, recA⟩ := one_encode (hf a ha)
    exact mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨ha, recA⟩⟩
  have size (k : Option (ℕ × ℕ)) : (G k).card ≤ n.descFactorial Q.card := by
    by_cases h : (G k).Nonempty
    · obtain ⟨c, hc⟩ := h
      have sub : G k ⊆ cylinder c Q := by
        intro a ha
        exact mem_cylinder.mpr (one_decode (mem_filter.mp ha).2 (mem_filter.mp hc).2)
      exact (card_le_card sub).trans_eq (card_cylinder c Q)
    simp [not_nonempty_iff_eq_empty.mp h]
  have sc : S.card = n - Q.card := by
    rw [show S = univ \ Q from rfl, card_sdiff_of_subset (subset_univ Q),
      card_univ, Fintype.card_fin]
  calc
    F.card ≤ (K.biUnion G).card := card_le_card cover
    _ ≤ ∑ k ∈ K, (G k).card := card_biUnion_le
    _ ≤ ∑ _k ∈ K, n.descFactorial Q.card := sum_le_sum fun k _ => size k
    _ = K.card * n.descFactorial Q.card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by rw [← sc]; exact one_keys_bound S.card)

lemma one (F : Fam n) (b : Word n) (Q : Pool n)
    (eq : Q.card + 2 = d) (hn : 4*d^2 < n)
    (hf : ∀ a ∈ F, dist a b (univ \ Q) ≤ 1) : F.card < n.descFactorial d := by
  have dd : d ≤ d^2 := by
    simpa [pow_two] using Nat.mul_le_mul_left d (show 1 ≤ d by omega)
  have big : 1 < n - Q.card - 1 := by omega
  have ratio : (n - Q.card - 1)^2 + 1 < (n - Q.card - 1) * (n - Q.card) := by
    let t := n - Q.card - 1
    have add : n - Q.card = t + 1 := by unfold t; omega
    calc
      t^2 + 1 < t^2 + t := Nat.add_lt_add_left big _
      _ = t * (n - Q.card) := by rw [add]; ring
  have rhs : n.descFactorial d = (n - Q.card - 1) * (n - Q.card) * n.descFactorial Q.card := by
    rw [← eq, show Q.card + 2 = Q.card + 1 + 1 by omega,
      Nat.descFactorial_succ, Nat.descFactorial_succ, ← mul_assoc,
      show n - (Q.card + 1) = n - Q.card - 1 by omega]
  rw [rhs]
  exact (one_bound F b Q hf).trans_lt
    (Nat.mul_lt_mul_of_pos_right ratio (Nat.descFactorial_pos.mpr (by omega)))

end UBound

open Finset UBound

theorem ulam_lifted_ball_strict {n d h : ℕ} (F : Fam n) (b : Word n) (Q : Pool n) (hh : 0 < h)
    (eq : Q.card + 2*h = d) (hn : 4*d^2 < n)
    (hf : ∀ a ∈ F, UBound.dist a b (univ \ Q) ≤ h) : F.card < n.descFactorial d := by
  by_cases h1 : h = 1
  · subst h
    exact one F b Q (by omega) hn hf
  exact large F b Q (h := h) (by omega) eq hn hf
