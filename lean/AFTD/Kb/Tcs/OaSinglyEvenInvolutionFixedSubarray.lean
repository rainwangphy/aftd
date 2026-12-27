import AFTD.Prelude
import AFTD.Kb.Tcs.HasIndexOneOa
import AFTD.Kb.Tcs.NotHasIndexOneOaThreeFiveTwo

/-!
# oa_singly_even_involution_fixed_subarray

Topic: combinatorics   Node: 5a5f1108515e

Provenance: helper lemma. OP-4505, fixed points of symmetries preserving the individual columns. For the order-ten problem compare the introduction of J. Combin. Theory Ser. A 204 (2024), 105864.

Let an index-one orthogonal array of strength three and degree five have order v congruent to two modulo four. Suppose an involution of the rows acts separately by permutations squaring to the identity in each column, moves some letter and fixes some letter. There is an even number h between four and v/3 such that each column has h fixed letters and an index-one orthogonal array of the same strength and degree exists at order h.
-/

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
namespace OAaction

variable {v : ℕ} {D : Type} [Fintype D] (R : D → Fin 5 → Fin v)
  (hR : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    Function.Bijective (fun d => (R d i, R d j, R d k)))
  (τ : D → D) (u : Fin 5 → Fin v → Fin v)
  (eq : ∀ d i, R (τ d) i = u i (R d i))

include hR eq in
theorem fixed_array (pos : ∀ i, ∃ a, u i a = a) :
    ∃ h : ℕ, 0 < h ∧ (∀ i, Fintype.card {a : Fin v // u i a = a} = h) ∧
      (2 ≤ h → has_index_one_oa 3 5 h) := by
  classical
  let A (i : Fin 5) := {a : Fin v // u i a = a}
  let X := {d : D // τ d = d}
  let val (d : X) (i : Fin 5) : A i :=
    ⟨R d.val i, (eq d.val i).symm.trans (congrArg (fun z => R z i) d.property)⟩
  let proj (i j k : Fin 5) (d : X) := (val d i, val d j, val d k)
  -- Every triple of fixed letters has a unique lift. Its translate
  -- has the same three letters, so this lift is a fixed row.
  have hp (i j k : Fin 5) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
      Function.Bijective (proj i j k) := by
    constructor
    · intro d e h
      have hi : val d i = val e i := congrArg Prod.fst h
      have hj : val d j = val e j := congrArg Prod.fst (congrArg Prod.snd h)
      have hk : val d k = val e k := congrArg Prod.snd (congrArg Prod.snd h)
      exact Subtype.ext ((hR i j k ij ik jk).1
        (Prod.ext (congrArg Subtype.val hi)
          (Prod.ext (congrArg Subtype.val hj) (congrArg Subtype.val hk))))
    · rintro ⟨a,b,c⟩
      obtain ⟨d, hd⟩ := (hR i j k ij ik jk).2 (a.val,b.val,c.val)
      have hi : R d i = a.val := congrArg Prod.fst hd
      have hj : R d j = b.val := congrArg Prod.fst (congrArg Prod.snd hd)
      have hk : R d k = c.val := congrArg Prod.snd (congrArg Prod.snd hd)
      have fix : τ d = d := by
        apply (hR i j k ij ik jk).1
        change (R (τ d) i, R (τ d) j, R (τ d) k) = (R d i,R d j,R d k)
        rw [eq,eq,eq,hi,hj,hk,a.property,b.property,c.property]
      exact ⟨⟨d,fix⟩,Prod.ext (Subtype.ext hi) (Prod.ext (Subtype.ext hj) (Subtype.ext hk))⟩
  have count (i j k : Fin 5) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
      Fintype.card X = Fintype.card (A i) * (Fintype.card (A j) * Fintype.card (A k)) := by
    rw [Fintype.card_congr (Equiv.ofBijective _ (hp i j k ij ik jk)),
      Fintype.card_prod, Fintype.card_prod]
  have positive (i) : 0 < Fintype.card (A i) := by
    obtain ⟨a,ha⟩ := pos i
    exact Fintype.card_pos_iff.mpr ⟨⟨a,ha⟩⟩
  let h := Fintype.card (A 0)
  have size (i : Fin 5) : Fintype.card (A i) = h := by
    have spare : ∀ t : Fin 5, ∃ j k : Fin 5,
        t ≠ j ∧ t ≠ k ∧ 0 ≠ j ∧ 0 ≠ k ∧ j ≠ k := by decide +kernel
    obtain ⟨j,k,ij,ik,zj,zk,jk⟩ := spare i
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (positive j) (positive k))
      ((count i j k ij ik jk).symm.trans (count 0 j k zj zk jk))
  refine ⟨h,positive 0,size,?_⟩
  intro hh
  let e (i) := Fintype.equivFinOfCardEq (size i)
  let row (d : X) (i : Fin 5) := e i (val d i)
  refine ⟨hh,by decide,Set.range row,?_⟩
  intro c hc y
  have bij := hp (c 0) (c 1) (c 2) (hc.ne (by decide)) (hc.ne (by decide)) (hc.ne (by decide))
  let z (i : Fin 3) := (e (c i)).symm (y i)
  obtain ⟨d,hd⟩ := bij.2 (z 0,z 1,z 2)
  have match_row : ∀ i, row d (c i) = y i := by
    intro i
    change e (c i) (val d (c i)) = y i
    apply (e (c i)).eq_symm_apply.mp
    fin_cases i
    · exact congrArg Prod.fst hd
    · exact congrArg Prod.fst (congrArg Prod.snd hd)
    · exact congrArg Prod.snd (congrArg Prod.snd hd)
  refine ⟨row d,⟨⟨d,rfl⟩,match_row⟩,?_⟩
  rintro _ ⟨⟨d',rfl⟩,hd'⟩
  have same (i : Fin 3) : val d' (c i) = val d (c i) :=
    (e (c i)).injective ((hd' i).trans (match_row i).symm)
  exact congrArg row (bij.1 (Prod.ext (same 0) (Prod.ext (same 1) (same 2))))

end OAaction

-- size

namespace OAaction

variable {v : ℕ} {D : Type} (R : D → Fin 5 → Fin v)
    (hR : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      Function.Bijective (fun d => (R d i, R d j, R d k)))
    (τ : D → D) (u : Fin 5 → Fin v → Fin v)
    (eq : ∀ d i, R (τ d) i = u i (R d i))

include hR eq in
theorem fixed_bound (pos : ∀ i, ∃ a, u i a = a) (move : ∃ i a, u i a ≠ a)
    (h : ℕ) (card : ∀ i, Fintype.card {a : Fin v // u i a = a} = h) : 3*h ≤ v := by
  obtain ⟨i,a,ha⟩ := move
  let σ : Equiv.Perm (Fin 5) := Equiv.swap 0 i
  let j := σ 1
  let k (r : Fin 3) := σ r.succ.succ
  have hσ : σ 0 = i := Equiv.swap_apply_left _ _
  have hij : i ≠ j := fun e =>
    (show (0 : Fin 5) ≠ 1 by decide) (σ.injective (hσ.trans e))
  have hik (r) : i ≠ k r := by
    intro e
    exact (show (0 : Fin 5) ≠ r.succ.succ by fin_cases r <;> decide) (σ.injective (hσ.trans e))
  have hjk (r) : j ≠ k r :=
    σ.injective.ne (show (1 : Fin 5) ≠ r.succ.succ by fin_cases r <;> decide)
  have hk : Function.Injective k := by
    intro r s hrs
    have : r.succ.succ = s.succ.succ := σ.injective hrs
    exact Fin.succ_injective 3 (Fin.succ_injective 4 this)
  obtain ⟨b,hb⟩ := pos j
  let L (r : Fin 3) : Fin h ≃ {x : Fin v // u (k r) x = x} :=
    (Fintype.equivFinOfCardEq (card (k r))).symm
  -- Fix a moved letter and a fixed letter, then prescribe a fixed letter
  -- in one of the three remaining columns.
  have hit (r : Fin 3) (s : Fin h) :
      ∃ d, R d i = a ∧ R d j = b ∧ R d (k r) = (L r s).val := by
    obtain ⟨d,hd⟩ := (hR i j (k r) hij (hik r) (hjk r)).2 (a,b,(L r s).val)
    change (R d i, R d j, R d (k r)) = (a,b,(L r s).val) at hd
    exact ⟨d,(Prod.mk.inj hd).1,Prod.mk.inj (Prod.mk.inj hd).2⟩
  choose row good using hit
  have fixed (r s) : u (k r) (R (row r s) (k r)) = R (row r s) (k r) := by
    rw [(good r s).2.2]
    exact (L r s).property
  let code (p : Fin 3 × Fin h) := R (row p.1 p.2) (k 0)
  have inj : Function.Injective code := by
    rintro ⟨r,s⟩ ⟨t,w⟩ he
    have same : row r s = row t w :=
      (hR i j (k 0) hij (hik 0) (hjk 0)).1
        (Prod.ext ((good r s).1.trans (good t w).1.symm)
          (Prod.ext ((good r s).2.1.trans (good t w).2.1.symm) he))
    have rt : r = t := by
      by_contra ne
      have other : u (k t) (R (row r s) (k t)) = R (row r s) (k t) := by
        rw [same]
        exact fixed t w
      -- Three fixed entries would force the entire row to be fixed.
      have imm : τ (row r s) = row r s := by
        apply (hR j (k r) (k t) (hjk r) (hjk t) (hk.ne ne)).1
        simp only [eq, (good r s).2.1, hb, fixed r s, other]
      have q := eq (row r s) i
      rw [imm, (good r s).1] at q
      exact ha q.symm
    subst t
    have sw : s = w := by
      apply (L r).injective
      apply Subtype.ext
      rw [← (good r s).2.2, ← (good r w).2.2, same]
    exact Prod.ext rfl sw
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective code inj

end OAaction

-- parity

namespace OAaction

private def pairSign {v : ℕ} (u : Fin v → Fin v) (i : Fin v) : ℤ :=
  if i < u i then 1 else -1

private lemma pairSign_flip {v : ℕ} (u : Fin v → Fin v)
    (hu : Function.Involutive u) (fu : ∀ i, u i ≠ i) (i : Fin v) :
    pairSign u (u i) = -pairSign u i := by
  unfold pairSign
  rw [hu i]
  rcases lt_or_gt_of_ne (fu i) with h | h
  · rw [if_pos h, if_neg (not_lt.mpr h.le)]
    norm_num
  · rw [if_neg (not_lt.mpr h.le), if_pos h]

private lemma oddSum {D : Type} [Fintype D] (τ : D → D) (ht : Function.Involutive τ)
    (f : D → ℤ) (h : ∀ d, f (τ d) = -f d) : ∑ d, f d = 0 := by
  have he : (∑ d, f (τ d)) = ∑ d, f d :=
    Equiv.sum_comp (Equiv.mk τ τ ht ht) f
  simp only [h, Finset.sum_neg_distrib] at he
  omega

private lemma pairSum {v : ℕ} {D : Type} [Fintype D] (x y : D → Fin v)
    (h : Function.Bijective (fun d => (x d, y d))) (f g : Fin v → ℤ)
    (hg : ∑ i, g i = 0) : (∑ d, f (x d) * g (y d)) = 0 := by
  calc
    _ = ∑ p : Fin v × Fin v, f p.1 * g p.2 :=
      Equiv.sum_comp (Equiv.ofBijective _ h) (fun p : Fin v × Fin v => f p.1 * g p.2)
    _ = ∑ i : Fin v, f i * (∑ j, g j) := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.mul_sum]
    _ = 0 := by simp [hg]

-- Pair projections kill the quadratic terms of the signed indicator.
-- Applying the involution to all three signs kills its odd terms.
theorem three_moving {v : ℕ} (hv : v % 4 = 2) {D : Type} [Fintype D]
    (x y z : D → Fin v)
    (xy : Function.Bijective (fun d => (x d, y d)))
    (xz : Function.Bijective (fun d => (x d, z d)))
    (yz : Function.Bijective (fun d => (y d, z d)))
    (τ : D → D) (ht : Function.Involutive τ)
    (u w r : Fin v → Fin v) (hu : Function.Involutive u)
    (hw : Function.Involutive w) (hr : Function.Involutive r)
    (fu : ∀ i, u i ≠ i) (fw : ∀ i, w i ≠ i) (fr : ∀ i, r i ≠ i)
    (hx : ∀ d, x (τ d) = u (x d)) (hy : ∀ d, y (τ d) = w (y d))
    (hz : ∀ d, z (τ d) = r (z d)) : False := by
  have card : Fintype.card D = v * v := by
    simpa using Fintype.card_congr (Equiv.ofBijective _ xy)
  let a (d : D) := pairSign u (x d)
  let b (d : D) := pairSign w (y d)
  let c (d : D) := pairSign r (z d)
  have ha (d : D) : a (τ d) = -a d := by
    unfold a
    rw [hx, pairSign_flip u hu fu]
  have hb (d : D) : b (τ d) = -b d := by
    unfold b
    rw [hy, pairSign_flip w hw fw]
  have hc (d : D) : c (τ d) = -c d := by
    unfold c
    rw [hz, pairSign_flip r hr fr]
  have sw := oddSum w hw (pairSign w) (pairSign_flip w hw fw)
  have sr := oddSum r hr (pairSign r) (pairSign_flip r hr fr)
  have ab : (∑ d, a d * b d) = 0 := pairSum x y xy (pairSign u) (pairSign w) sw
  have ac : (∑ d, a d * c d) = 0 := pairSum x z xz (pairSign u) (pairSign r) sr
  have bc : (∑ d, b d * c d) = 0 := pairSum y z yz (pairSign w) (pairSign r) sr
  have abc : (∑ d, a d * b d * c d) = 0 := by
    refine oddSum τ ht (fun d => a d * b d * c d) ?_
    intro d
    simp only [ha, hb, hc]
    ring
  have total : (∑ d, (1 + a d) * (1 + b d) * (1 + c d)) = (v : ℤ)^2 := by
    simp only [add_mul, mul_add, one_mul, mul_one, Finset.sum_add_distrib,
      ab, ac, bc, abc, oddSum τ ht a ha, oddSum τ ht b hb, oddSum τ ht c hc]
    simp [card, sq]
  have hd : (8 : ℤ) ∣ (v : ℤ)^2 := by
    rw [← total]
    apply Finset.dvd_sum
    intro d _
    simp only [a, b, c, pairSign]
    split_ifs <;> norm_num
  have hq : (v : ℤ) = 4 * ((v / 4 : ℕ) : ℤ) + 2 := by omega
  have hs : (v : ℤ)^2 = 8 * (2 * ((v / 4 : ℕ) : ℤ)^2 + 2 * ((v / 4 : ℕ) : ℤ)) + 4 := by
    rw [hq]
    ring
  omega

end OAaction

-- shorten

namespace OAaction

-- Shortening at a fixed symbol leaves a pairwise orthogonal array.
-- Any three further columns include one with a fixed symbol.
theorem involution_all {v : ℕ} (hv : v % 4 = 2) {D : Type} [Fintype D]
    (R : D → Fin 5 → Fin v)
    (hR : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      Function.Bijective (fun d => (R d i, R d j, R d k)))
    (τ : D → D) (ht : Function.Involutive τ)
    (u : Fin 5 → Equiv.Perm (Fin v)) (hu : ∀ i, u i ^ 2 = 1)
    (eq : ∀ d i, R (τ d) i = u i (R d i))
    (pos : ∃ i a, u i a = a) : ∀ i, ∃ a, u i a = a := by
  obtain ⟨i, a, ha⟩ := pos
  let C (j : Fin 5) (d : {d : D // R d i = a}) := R d j
  let T (d : {d : D // R d i = a}) : {d : D // R d i = a} :=
    ⟨τ d, by rw [eq, d.property, ha]⟩
  have hT : Function.Involutive T := fun d => Subtype.ext (ht d)
  have pair (j k : Fin 5) (hj : i ≠ j) (hk : i ≠ k) (hjk : j ≠ k) :
      Function.Bijective (fun d => (C j d, C k d)) := by
    constructor
    · intro d e h
      apply Subtype.ext
      apply (hR i j k hj hk hjk).1
      exact Prod.ext (d.property.trans e.property.symm) h
    · rintro ⟨b, c⟩
      obtain ⟨d, hd⟩ := (hR i j k hj hk hjk).2 (a, b, c)
      exact ⟨⟨d, congrArg Prod.fst hd⟩, congrArg Prod.snd hd⟩
  have inv (j : Fin 5) : Function.Involutive (u j) := by
    intro x
    simpa only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using
      congrArg (fun p : Equiv.Perm (Fin v) => p x) (hu j)
  have spare : ∀ i j : Fin 5, ∃ x y z : Fin 5,
      i ≠ x ∧ i ≠ y ∧ i ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      j ≠ x ∧ j ≠ y ∧ j ≠ z := by decide +kernel
  have more (j : Fin 5) : ∃ k, i ≠ k ∧ j ≠ k ∧ ∃ b, u k b = b := by
    by_contra no
    have moving (k : Fin 5) (hik : i ≠ k) (hjk : j ≠ k) : ∀ b, u k b ≠ b :=
      fun b hb => no ⟨k, hik, hjk, b, hb⟩
    obtain ⟨x, y, z, ix, iy, iz, xy, xz, yz, jx, jy, jz⟩ := spare i j
    exact three_moving hv (C x) (C y) (C z)
      (pair x y ix iy xy) (pair x z ix iz xz) (pair y z iy iz yz)
      T hT (u x) (u y) (u z) (inv x) (inv y) (inv z)
      (moving x ix jx) (moving y iy jy) (moving z iz jz)
      (fun d => eq d x) (fun d => eq d y) (fun d => eq d z)
  obtain ⟨j, hij, _, b, hb⟩ := more i
  obtain ⟨k, hik, hjk, c, hc⟩ := more j
  obtain ⟨d, hd⟩ := (hR i j k hij hik hjk).2 (a, b, c)
  change (R d i, R d j, R d k) = (a, b, c) at hd
  simp only [Prod.mk.injEq] at hd
  obtain ⟨hi, hj, hk⟩ := hd
  have hfix : τ d = d := by
    apply (hR i j k hij hik hjk).1
    change (R (τ d) i, R (τ d) j, R (τ d) k) = (R d i, R d j, R d k)
    rw [eq, eq, eq, hi, hj, hk, ha, hb, hc]
  intro l
  exact ⟨R d l, (eq d l).symm.trans (congrArg (fun e => R e l) hfix)⟩

end OAaction

-- glue
namespace OAaction

theorem fixed_mod {v p n : ℕ} [Fact p.Prime] (u : Equiv.Perm (Fin v))
    (hu : u ^ p ^ n = 1) :
    Fintype.card {x // u x = x} ≡ v [MOD p] := by
  have hc : Fintype.card {x // u x = x} = u.supportᶜ.card := by
    have he : ∀ x, u x = x ↔ x ∈ u.supportᶜ := by simp
    exact (Fintype.card_congr (Equiv.subtypeEquivRight he)).trans (Fintype.card_coe _)
  rw [hc]
  simpa only [Fintype.card_fin] using Equiv.Perm.card_compl_support_modEq hu

end OAaction

theorem oa_singly_even_involution_fixed_subarray {v : ℕ} (hv : v % 4 = 2)
    {D : Type} [Fintype D] (R : D → Fin 5 → Fin v)
    (hR : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      Function.Bijective (fun d => (R d i, R d j, R d k)))
    (τ : D → D) (ht : Function.Involutive τ) (u : Fin 5 → Equiv.Perm (Fin v))
    (hu : ∀ i, u i ^ 2 = 1) (eq : ∀ d i, R (τ d) i = u i (R d i))
    (move : ∃ i a, u i a ≠ a) (pos : ∃ i a, u i a = a) :
    ∃ h : ℕ, 4 ≤ h ∧ 3*h ≤ v ∧ h % 2 = 0 ∧
      (∀ i, Fintype.card {a : Fin v // u i a = a} = h) ∧ has_index_one_oa 3 5 h := by
  have all := OAaction.involution_all hv R hR τ ht u hu eq pos
  obtain ⟨h,hpos,card,sub⟩ := OAaction.fixed_array R hR τ (fun i => u i) eq all
  have bound := OAaction.fixed_bound R hR τ (fun i => u i) eq all move h card
  have even : h % 2 = 0 := by
    have hc := OAaction.fixed_mod (p := 2) (n := 1) (u 0) (hu 0)
    change Fintype.card {a : Fin v // u 0 a = a} % 2 = v % 2 at hc
    have hm : Fintype.card {a : Fin v // u 0 a = a} = h := card 0
    omega
  have arr := sub (by omega)
  have ne : h ≠ 2 := fun e => not_has_index_one_oa_three_five_two (e ▸ arr)
  exact ⟨h,by omega,bound,even,card,arr⟩
