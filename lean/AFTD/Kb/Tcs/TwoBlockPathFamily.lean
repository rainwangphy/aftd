import AFTD.Prelude
import AFTD.Kb.Tcs.CyclicPathZeroResponse
import AFTD.Kb.Tcs.PathAdjMatrix
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# two_block_path_family

Topic: combinatorics   Node: 95dc44208f0a

Provenance: helper lemma. OP-4854, IN-3777. Two-block construction using the cyclic endpoint lemma. Compare arXiv:2611.40762 §3, which uses a Schur complement for extensions.

Let q,r be odd integers at least 3, with n=q−1+r−1. For i in Fin L suppose aᵢ and bᵢ are natural steps coprime to q and r respectively. For i<j the sum and the natural difference of the later and earlier steps are coprime to their modulus in each block. Suppose also that 2(aᵢ+aⱼ) divides q−1. Then there are L permutations of Fin n whose path adjacency sums for i<j have binary rank n.
-/

namespace CP

abbrev P (q : ℕ) := {x : ZMod q // x ≠ 0}
abbrev V (q r : ℕ) := P q ⊕ P r

private lemma cardP (q : ℕ) [NeZero q] : Fintype.card (P q) = q - 1 := by
  change Fintype.card {x : ZMod q // ¬ x = 0} = q - 1
  rw [Fintype.card_subtype_compl (fun x : ZMod q => x = 0),
    Fintype.card_subtype_eq, ZMod.card]

theorem vertices {n q r : ℕ} [NeZero q] [NeZero r] (_hq : 3 ≤ q) (_hr : 3 ≤ r)
    (hn : n = (q-1)+(r-1)) : Nonempty (Fin n ≃ V q r) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  unfold V
  rw [Fintype.card_fin, Fintype.card_sum, cardP, cardP]
  omega

private def blockAt {q : ℕ} (a : ZMod q) (ha : IsUnit a) (i : ℕ) (hi : i < q-1) : P q :=
  ⟨((i+1 : ℕ) : ZMod q) * a, by
    intro h
    have hz : ((i+1 : ℕ) : ZMod q) = 0 := ha.mul_right_cancel (h.trans (zero_mul a).symm)
    have ev := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt (show i+1 < q by omega), ZMod.val_zero] at ev
    omega⟩

private lemma blockAt_inj {q : ℕ} {a : ZMod q} {ha : IsUnit a} {i j : ℕ}
    {hi : i < q-1} {hj : j < q-1} (h : blockAt a ha i hi = blockAt a ha j hj) :
    i = j := by
  have he : ((i+1 : ℕ) : ZMod q) * a = ((j+1 : ℕ) : ZMod q) * a :=
    congrArg Subtype.val h
  have ev := congrArg ZMod.val (ha.mul_right_cancel he)
  rw [ZMod.val_natCast_of_lt (show i+1 < q by omega),
    ZMod.val_natCast_of_lt (show j+1 < q by omega)] at ev
  omega

theorem word {n q r : ℕ} [NeZero q] [NeZero r] (hq : 3 ≤ q) (hr : 3 ≤ r)
    (hn : n = (q-1)+(r-1)) (a : ZMod q) (b : ZMod r) (ha : IsUnit a) (hb : IsUnit b) :
    ∃ w : Fin n ≃ V q r,
      (∀ i : Fin n, i.val < q-1 → ∃ u : P q, w i = .inl u ∧
        u.val = -((i.val+1 : ℕ) : ZMod q) * a) ∧
      (∀ i : Fin n, q-1 ≤ i.val → ∃ u : P r, w i = .inr u ∧
        u.val = ((i.val-(q-1)+1 : ℕ) : ZMod r) * b) := by
  let f (i : Fin n) : V q r :=
    if hi : i.val < q-1 then .inl (blockAt (-a) ha.neg i.val hi)
    else .inr (blockAt b hb (i.val-(q-1)) (by omega))
  have inj : Function.Injective f := by
    intro i j h
    unfold f at h
    by_cases hi : i.val < q-1 <;> by_cases hj : j.val < q-1
    · rw [dif_pos hi, dif_pos hj] at h
      exact Fin.ext (blockAt_inj (Sum.inl.inj h))
    · rw [dif_pos hi, dif_neg hj] at h
      cases h
    · rw [dif_neg hi, dif_pos hj] at h
      cases h
    · rw [dif_neg hi, dif_neg hj] at h
      have eq := blockAt_inj (Sum.inr.inj h)
      apply Fin.ext
      omega
  obtain ⟨e⟩ := vertices hq hr hn
  have bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, Fintype.card_congr e⟩
  refine ⟨Equiv.ofBijective f bij, ?_, ?_⟩
  · intro i hi
    refine ⟨blockAt (-a) ha.neg i.val hi, ?_, ?_⟩
    · change f i = _
      unfold f
      rw [dif_pos hi]
    · change ((i.val+1 : ℕ) : ZMod q) * (-a) = _
      rw [mul_neg, neg_mul]
  · intro i hi
    refine ⟨blockAt b hb (i.val-(q-1)) (by omega), ?_, rfl⟩
    change f i = _
    unfold f
    rw [dif_neg (not_lt.mpr hi)]

end CP
namespace CP

variable {n q r : ℕ}

noncomputable def left (e : Fin n ≃ V q r) (x : Fin n → ZMod 2) (t : ZMod q) : ZMod 2 :=
  if h : t = 0 then 0 else x (e.symm (.inl ⟨t, h⟩))

noncomputable def right (e : Fin n ≃ V q r) (x : Fin n → ZMod 2) (t : ZMod r) : ZMod 2 :=
  if h : t = 0 then 0 else x (e.symm (.inr ⟨t, h⟩))

@[simp] theorem left_zero (e : Fin n ≃ V q r) (x : Fin n → ZMod 2) : left e x 0 = 0 := by
  simp [left]

@[simp] theorem right_zero (e : Fin n ≃ V q r) (x : Fin n → ZMod 2) : right e x 0 = 0 := by
  simp [right]

theorem left_apply (e : Fin n ≃ V q r) (x : Fin n → ZMod 2) (u : P q) :
    left e x u.val = x (e.symm (.inl u)) := by
  unfold left
  rw [dif_neg u.property]

theorem right_apply (e : Fin n ≃ V q r) (x : Fin n → ZMod 2) (v : P r) :
    right e x v.val = x (e.symm (.inr v)) := by
  unfold right
  rw [dif_neg v.property]

-- Number the slots from one, extending by zero at both ends of the path.
private def slot (π : Equiv.Perm (Fin n)) (x : Fin n → ZMod 2) (k : ℕ) : ZMod 2 :=
  ∑ j : Fin n, if j.val + 1 = k then x (π j) else 0

private lemma slot_at (π : Equiv.Perm (Fin n)) (x : Fin n → ZMod 2) (i : Fin n) :
    slot π x (i.val + 1) = x (π i) := by
  unfold slot
  rw [Fintype.sum_eq_single i, if_pos rfl]
  intro j hj
  exact if_neg (fun e => hj (Fin.ext (Nat.add_right_cancel e)))

private lemma slot_start (π : Equiv.Perm (Fin n)) (x : Fin n → ZMod 2) : slot π x 0 = 0 := by
  simp [slot]

private lemma slot_end (π : Equiv.Perm (Fin n)) (x : Fin n → ZMod 2) :
    slot π x (n+1) = 0 := by
  unfold slot
  exact Finset.sum_eq_zero fun j _ => if_neg (show j.val + 1 ≠ n+1 by omega)

private lemma path_at (π : Equiv.Perm (Fin n)) (x : Fin n → ZMod 2) (i : Fin n) :
    (path_adj_matrix π).mulVec x (π i) = slot π x i.val + slot π x (i.val+2) := by
  calc
    _ = ∑ j : Fin n, path_adj_matrix π (π i) (π j) * x (π j) :=
      (Equiv.sum_comp π (fun v => path_adj_matrix π (π i) v * x v)).symm
    _ = _ := by
      unfold slot
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [path_adj_matrix, Matrix.of_apply, Equiv.symm_apply_apply]
      by_cases h : j.val + 1 = i.val
      · have hs : j.val + 1 ≠ i.val + 2 := by omega
        rw [if_pos (Or.inr h), if_pos h, if_neg hs, one_mul, add_zero]
      by_cases k : i.val + 1 = j.val
      · have hs : j.val + 1 = i.val + 2 := by omega
        rw [if_pos (Or.inl k), if_neg h, if_pos hs, one_mul, zero_add]
      have hs : j.val + 1 ≠ i.val + 2 := by omega
      rw [if_neg (not_or.mpr ⟨k, h⟩), if_neg h, if_neg hs, zero_mul, zero_add]

private lemma step_ne_zero {m k : ℕ} (a : ZMod m) (ha : IsUnit a) (hk : 0 < k) (hm : k < m) :
    (k : ZMod m) * a ≠ 0 := by
  intro he
  have h : (k : ZMod m) = 0 := ha.mul_right_cancel (he.trans (zero_mul a).symm)
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hm, ZMod.val_zero] at hv
  omega

theorem action [NeZero q] [NeZero r] (hq : 3 ≤ q) (hr : 3 ≤ r)
    (hn : n = (q-1)+(r-1)) (a : ZMod q) (b : ZMod r) (ha : IsUnit a) (hb : IsUnit b)
    (w : Fin n ≃ V q r)
    (hL : ∀ i : Fin n, i.val < q-1 → ∃ u : P q, w i = .inl u ∧
      u.val = -((i.val+1 : ℕ) : ZMod q) * a)
    (hR : ∀ i : Fin n, q-1 ≤ i.val → ∃ v : P r, w i = .inr v ∧
      v.val = ((i.val-(q-1)+1 : ℕ) : ZMod r) * b)
    (e : Fin n ≃ V q r) (x : Fin n → ZMod 2) :
    (∀ u : P q, (path_adj_matrix (w.trans e.symm)).mulVec x (e.symm (.inl u)) =
      left e x (u.val+a) + left e x (u.val-a) + (if u.val = a then right e x b else 0)) ∧
    (∀ v : P r, (path_adj_matrix (w.trans e.symm)).mulVec x (e.symm (.inr v)) =
      right e x (v.val+b) + right e x (v.val-b) + (if v.val = b then left e x a else 0)) := by
  let π : Equiv.Perm (Fin n) := w.trans e.symm
  have L (k : ℕ) (hk : k < q) : slot π x k = left e x (-(k : ZMod q) * a) := by
    cases k with
    | zero => rw [slot_start, Nat.cast_zero, neg_zero, zero_mul, left_zero]
    | succ k =>
      let i : Fin n := ⟨k, by omega⟩
      obtain ⟨u, wi, hu⟩ := hL i (by dsimp [i]; omega)
      change slot π x (i.val+1) = left e x (-((i.val+1 : ℕ) : ZMod q) * a)
      rw [slot_at, ← hu, left_apply]
      change x (e.symm (w i)) = _
      rw [wi]
  have R (k : ℕ) (hk : 0 < k) (kr : k ≤ r) :
      slot π x (q-1+k) = right e x ((k : ZMod r) * b) := by
    by_cases last : k = r
    · subst k
      rw [show q-1+r = n+1 by omega, slot_end, ZMod.natCast_self, zero_mul, right_zero]
    let i : Fin n := ⟨q-1+k-1, by omega⟩
    obtain ⟨v, wi, hv⟩ := hR i (by dsimp [i]; omega)
    have ev : i.val-(q-1)+1 = k := by dsimp [i]; omega
    rw [ev] at hv
    rw [show q-1+k = i.val+1 by dsimp [i]; omega, slot_at, ← hv, right_apply]
    change x (e.symm (w i)) = _
    rw [wi]
  constructor
  · intro u
    let i := w.symm (.inl u)
    have wi : w i = .inl u := w.apply_symm_apply _
    have il : i.val < q-1 := by
      by_contra! notL
      obtain ⟨v, wv, _⟩ := hR i notL
      have stop := wi.symm.trans wv
      cases stop
    obtain ⟨u', wi', hu'⟩ := hL i il
    have hu : u.val = -((i.val+1 : ℕ) : ZMod q) * a :=
      (congrArg Subtype.val (Sum.inl.inj (wi.symm.trans wi'))).trans hu'
    have pred : u.val + a = -(i.val : ZMod q) * a := by
      rw [hu, Nat.cast_add_one]
      ring
    have succ : u.val - a = -((i.val+2 : ℕ) : ZMod q) * a := by
      rw [hu]
      push_cast
      ring
    have after : slot π x (i.val+2) =
        left e x (u.val-a) + (if u.val = a then right e x b else 0) := by
      by_cases inside : i.val+2 < q
      · have ua : u.val ≠ a := by
          intro eq
          have z := succ.symm.trans (sub_eq_zero.mpr eq)
          rw [neg_mul, neg_eq_zero] at z
          exact step_ne_zero a ha (show 0 < i.val+2 by omega) inside z
        rw [if_neg ua, add_zero, succ, L _ inside]
      have endq : i.val+2 = q := by omega
      have ua : u.val = a := by
        apply sub_eq_zero.mp
        rw [succ, endq, ZMod.natCast_self, neg_zero, zero_mul]
      have first := R 1 (by omega) (by omega)
      rw [Nat.cast_one, one_mul] at first
      rw [if_pos ua, ua, sub_self, left_zero, zero_add, show i.val+2 = q-1+1 by omega, first]
    have path := path_at π x i
    have pi : π i = e.symm (.inl u) := congrArg e.symm wi
    rw [pi, L i.val (by omega), ← pred, after, ← add_assoc] at path
    exact path
  · intro v
    let i := w.symm (.inr v)
    have wi : w i = .inr v := w.apply_symm_apply _
    have ir : q-1 ≤ i.val := by
      by_contra! notR
      obtain ⟨u, wu, _⟩ := hL i notR
      have stop := wi.symm.trans wu
      cases stop
    obtain ⟨v', wi', hv'⟩ := hR i ir
    let k := i.val-(q-1)+1
    have hv : v.val = (k : ZMod r) * b :=
      (congrArg Subtype.val (Sum.inr.inj (wi.symm.trans wi'))).trans hv'
    have kp : 0 < k := by unfold k; omega
    have kr : k < r := by unfold k; omega
    have atK : i.val + 1 = q-1+k := by unfold k; omega
    have succ : v.val + b = ((k+1 : ℕ) : ZMod r) * b := by
      rw [hv, Nat.cast_add_one k]
      ring
    have after : slot π x (i.val+2) = right e x (v.val+b) := by
      rw [show i.val+2 = q-1+(k+1) by omega, R (k+1) (by omega) (by omega), ← succ]
    have before : slot π x i.val =
        right e x (v.val-b) + (if v.val = b then left e x a else 0) := by
      by_cases first : k = 1
      · have vb : v.val = b := by rw [hv, first, Nat.cast_one, one_mul]
        have last : -((q-1 : ℕ) : ZMod q) * a = a := by
          rw [Nat.cast_sub (show 1 ≤ q by omega), ZMod.natCast_self, Nat.cast_one,
            zero_sub, neg_neg, one_mul]
        rw [if_pos vb, vb, sub_self, right_zero, zero_add, show i.val = q-1 by omega,
          L (q-1) (by omega), last]
      have pred : v.val - b = ((k-1 : ℕ) : ZMod r) * b := by
        rw [hv, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
        ring
      have vb : v.val ≠ b := by
        intro eq
        exact step_ne_zero b hb (show 0 < k-1 by omega) (by omega)
          (pred.symm.trans (sub_eq_zero.mpr eq))
      rw [if_neg vb, add_zero, pred, show i.val = q-1+(k-1) by omega,
        R (k-1) (by omega) (by omega)]
    have path := path_at π x i
    have pi : π i = e.symm (.inr v) := congrArg e.symm wi
    rw [pi, before, after, add_comm (_ + _) _, ← add_assoc] at path
    exact path

end CP
namespace CP

theorem fullRank {n : ℕ} {M : Matrix (Fin n) (Fin n) B}
    (ker : ∀ x, M.mulVec x = 0 → x = 0) : M.rank = n := by
  have u : IsUnit M := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y e
    apply sub_eq_zero.mp
    apply ker
    rw [Matrix.mulVec_sub, e, sub_self]
  rw [Matrix.rank_of_isUnit _ u, Fintype.card_fin]
end CP

theorem two_block_path_family {L n q r : ℕ}
    (hq : 3 ≤ q) (hr : 3 ≤ r) (oq : Odd q) (orr : Odd r)
    (hn : n = (q-1)+(r-1)) (a b : Fin L → ℕ)
    (ha : ∀ i, Nat.Coprime (a i) q) (hb : ∀ i, Nat.Coprime (b i) r)
    (qa : ∀ i j, i < j → Nat.Coprime (a i + a j) q ∧ Nat.Coprime (a j - a i) q ∧
      2 * (a i + a j) ∣ q-1)
    (rb : ∀ i j, i < j → Nat.Coprime (b i + b j) r ∧ Nat.Coprime (b j - b i) r) :
    ∃ f : Fin L → Equiv.Perm (Fin n), ∀ i j, i < j →
      (path_adj_matrix (f i) + path_adj_matrix (f j)).rank = n := by
  classical
  have : NeZero q := ⟨by omega⟩
  have : NeZero r := ⟨by omega⟩
  obtain ⟨e⟩ := CP.vertices hq hr hn
  have au (i) := (ZMod.isUnit_iff_coprime _ _).mpr (ha i)
  have bu (i) := (ZMod.isUnit_iff_coprime _ _).mpr (hb i)
  choose w hl hr' using fun i => CP.word hq hr hn _ _ (au i) (bu i)
  refine ⟨fun i => (w i).trans e.symm, fun i j ij => ?_⟩
  obtain ⟨ap, am, ad⟩ := qa i j ij
  obtain ⟨bp, bm⟩ := rb i j ij
  apply CP.fullRank
  intro x hx
  rw [Matrix.add_mulVec] at hx
  have step (i) := CP.action hq hr hn _ _ (au i) (bu i) (w i) (hl i) (hr' i) e x
  have endpoints := cyclic_path_zero_response hq oq ap am (ha i) ad (CP.left e x)
    (CP.left_zero e x) (by
      intro u hu ui uj
      have h := congrFun hx (e.symm (.inl ⟨u, hu⟩))
      simp only [Pi.add_apply, Pi.zero_apply, (step i).1, (step j).1, if_neg ui, if_neg uj,
        add_zero] at h
      exact h)
  have rz : CP.right e x = 0 := by
    apply CP.kernel orr (CP.sumunit bp) (CP.diffunit hr bm) _ (CP.right_zero _ _)
    intro v hv
    have h := congrFun hx (e.symm (.inr ⟨v, hv⟩))
    simp only [Pi.add_apply, Pi.zero_apply, (step i).2, (step j).2, endpoints.1,
      endpoints.2, ite_self, add_zero] at h
    exact h
  have lz : CP.left e x = 0 := by
    apply CP.kernel oq (CP.sumunit ap) (CP.diffunit hq am) _ (CP.left_zero _ _)
    intro u hu
    have h := congrFun hx (e.symm (.inl ⟨u, hu⟩))
    simp only [Pi.add_apply, Pi.zero_apply, (step i).1, (step j).1, rz,
      ite_self, add_zero] at h
    exact h
  funext t
  obtain ⟨y, rfl⟩ := e.symm.surjective t
  cases y with
  | inl u => exact (CP.left_apply e x u).symm.trans (congrFun lz u.val)
  | inr v => exact (CP.right_apply e x v).symm.trans (congrFun rz v.val)
