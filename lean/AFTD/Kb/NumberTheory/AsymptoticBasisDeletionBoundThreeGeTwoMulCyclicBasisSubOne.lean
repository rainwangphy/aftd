import AFTD.Prelude
import AFTD.Kb.NumberTheory.AsymptoticBasisDeletionBound
import AFTD.Kb.NumberTheory.CyclicBasisMaxOrder
import AFTD.Kb.NumberTheory.AsymptoticBasisOrder

/-!
# asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one

Topic: elementary_number_theory   Node: 0329d7b697ad

Provenance: formalization of a published result. Source: arXiv:2612.32407 Corollary 2 -- Lower bounds for cyclic bases of orders two and three

For every positive integer k, G_k(3) ≥ 2 * m(2, k) - 1.
-/

def asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_D (m : ℕ) : Set ℕ :=
  {x | ∃ j : ℕ, 1 ≤ j ∧ (x = 2 * m * j ∨ x = 2 * m * j + 1)}

private lemma asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_sum_indicator
    (d t : ℕ) (ht : t ≤ d) :
    (∑ i : Fin d, if (i : ℕ) < t then (1 : ℕ) else 0) = t := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => if k < t then (1 : ℕ) else 0) d]
  have hd : d = t + (d - t) := by omega
  rw [hd, Finset.sum_range_add]
  have h1 : (∑ x ∈ Finset.range t, if x < t then (1 : ℕ) else 0) = t := by
    rw [Finset.sum_boole]
    have hfilt : Finset.filter (fun x : ℕ => x < t) (Finset.range t) = Finset.range t := by
      ext x; simp
    rw [hfilt]; simp
  have h2 : (∑ x ∈ Finset.range (d - t), if t + x < t then (1 : ℕ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have : ¬ t + x < t := by omega
    simp [this]
  rw [h1, h2, add_zero]

private lemma asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_sum_q
    (d Q : ℕ) (hd : 0 < d) (hQ : d ≤ Q) :
    (∑ i : Fin d, (1 + if i = (⟨0, hd⟩ : Fin d) then Q - d else 0)) = Q := by
  rw [Finset.sum_add_distrib]
  have hzero : (∑ i : Fin d, if i = (⟨0, hd⟩ : Fin d) then Q - d else 0) = Q - d := by
    rw [Finset.sum_ite_eq']; simp
  simp [hzero, Finset.sum_const, hQ]

private lemma asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_exists_D_sum
    (m d Q t : ℕ) (hd : 0 < d) (hQ : d ≤ Q) (ht : t ≤ d) :
    ∃ v : Fin d → ℕ,
      (∀ i, v i ∈ asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_D m) ∧
      (∑ i, v i) = 2 * m * Q + t := by
  let a : Fin d := ⟨0, hd⟩
  let q : Fin d → ℕ := fun i => 1 + if i = a then Q - d else 0
  let eps : Fin d → ℕ := fun i => if (i : ℕ) < t then 1 else 0
  have hqsum : (∑ i, q i) = Q := by
    simpa [q, a] using
      asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_sum_q d Q hd hQ
  have hepssum : (∑ i, eps i) = t := by
    simpa [eps] using
      asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_sum_indicator d t ht
  refine ⟨fun i => 2 * m * q i + eps i, ?_, ?_⟩
  · intro i
    refine ⟨q i, ?_, ?_⟩
    · simp only [q]; omega
    · by_cases h : (i : ℕ) < t
      · right; simp [eps, h]
      · left; simp [eps, h]
  · calc
      (∑ i, (2 * m * q i + eps i))
          = (∑ i, 2 * m * q i) + (∑ i, eps i) := Finset.sum_add_distrib
      _ = 2 * m * (∑ i, q i) + (∑ i, eps i) := by rw [Finset.mul_sum]
      _ = 2 * m * Q + t := by rw [hqsum, hepssum]

private lemma asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_D_eventually
    (m : ℕ) (hm : 0 < m) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ f : Fin (2 * m - 1) → ℕ,
      (∀ i, f i ∈ asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_D m) ∧
      (∑ i, f i) = n := by
  let r := 2 * m - 1
  let M := 2 * m
  have hr : 0 < r := by omega
  have hM : 0 < M := by omega
  refine ⟨M * r, ?_⟩
  intro n hn
  let t := n % M
  let Q := n / M
  have hQ : r ≤ Q := by
    rw [Nat.le_div_iff_mul_le hM]
    calc r * M = M * r := Nat.mul_comm _ _
      _ ≤ n := hn
  have ht : t ≤ r := by
    have := Nat.mod_lt n hM
    omega
  obtain ⟨v, hvD, hvsum⟩ :=
    asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_exists_D_sum
      m r Q t hr hQ ht
  refine ⟨v, hvD, ?_⟩
  rw [hvsum]
  have hdiv := Nat.div_add_mod n M
  simpa [M, Q, t, Nat.mul_comm] using hdiv

private lemma asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_D_lower
    (m q : ℕ) (hm : 0 < m) (hq0 : 0 < q) (hqr : q < 2 * m - 1)
    (hrep : ∃ N : ℕ, ∀ n ≥ N, ∃ f : Fin q → ℕ,
      (∀ i, f i ∈ asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_D m) ∧
      (∑ i, f i) = n) : False := by
  rcases hrep with ⟨N, hN⟩
  let M := 2 * m
  let c := q + 1
  have hMpos : 0 < M := by omega
  have hMge1 : 1 ≤ M := by omega
  have hcM : c < M := by omega
  let n := M * (N + 1) + c
  have hnN : N ≤ n := by
    have hle : N + 1 ≤ M * (N + 1) := by
      calc
        N + 1 = 1 * (N + 1) := by rw [one_mul]
        _ ≤ M * (N + 1) := Nat.mul_le_mul_right (N + 1) hMge1
    dsimp [n]; omega
  obtain ⟨f, hfD, hfsum⟩ := hN n hnN
  let eps : Fin q → ℕ := fun i => f i % M
  have heps_le_one : ∀ i, eps i ≤ 1 := by
    intro i
    rcases hfD i with ⟨j, hj, hcase⟩
    rcases hcase with h | h
    · have hmod : (2 * m * j) % M = 0 := by
        dsimp [M]; exact Nat.mul_mod_right (2 * m) j
      simp [eps, h, hmod]
    · have hmod : (2 * m * j + 1) % M = 1 := by
        dsimp [M]
        rw [Nat.mul_add_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega : 1 < 2 * m)
      simp [eps, h, hmod]
  have heps_le_q : (∑ i, eps i) ≤ q := by
    calc
      (∑ i, eps i) ≤ (∑ _i : Fin q, (1 : ℕ)) := by
        exact Finset.sum_le_sum (fun i _ => heps_le_one i)
      _ = q := by simp
  have heps_lt_M : (∑ i, eps i) < M := by omega
  have hsum_mod : (∑ i, f i) ≡ (∑ i, eps i) [MOD M] := by
    exact Nat.ModEq.sum (fun i _ => (Nat.mod_modEq (f i) M).symm)
  have hn_mod : n ≡ c [MOD M] := by
    unfold Nat.ModEq
    have hcalc : n % M = c % M := by
      dsimp [n]
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hcM]
    exact hcalc
  have hc_eps : c ≡ (∑ i, eps i) [MOD M] := by
    apply hn_mod.symm.trans
    simpa [hfsum] using hsum_mod
  have heq := Nat.ModEq.eq_of_lt_of_lt hc_eps hcM heps_lt_M
  dsimp [c] at heq
  omega

private lemma asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_ord_le
    (S : Set ℕ) (r : ℕ) (hr : 0 < r)
    (h : ∃ N : ℕ, ∀ n ≥ N, ∃ f : Fin r → ℕ, (∀ i, f i ∈ S) ∧ (∑ i, f i) = n) :
    asymptotic_basis_order S ≤ (r : ℕ∞) := by
  unfold asymptotic_basis_order
  apply sInf_le
  exact ⟨r, ⟨hr, h⟩, rfl⟩

private lemma asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_ord_ge
    (S : Set ℕ) (r : ℕ)
    (h : ∀ q : ℕ, 0 < q →
      (∃ N : ℕ, ∀ n ≥ N, ∃ f : Fin q → ℕ, (∀ i, f i ∈ S) ∧ (∑ i, f i) = n) → r ≤ q) :
    (r : ℕ∞) ≤ asymptotic_basis_order S := by
  unfold asymptotic_basis_order
  apply le_sInf
  intro b hb
  rcases hb with ⟨q, hq, rfl⟩
  exact ENat.natCast_le_natCast.mpr (h q hq.1 hq.2)

private theorem asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_D_order
    (m : ℕ) (hm : 0 < m) :
    asymptotic_basis_order
        (asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_D m)
      = ((2 * m - 1 : ℕ) : ℕ∞) := by
  have hr : 0 < 2 * m - 1 := by omega
  have hle : asymptotic_basis_order
        (asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_D m)
      ≤ ((2 * m - 1 : ℕ) : ℕ∞) :=
    asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_ord_le _ _
      hr (asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_D_eventually m hm)
  have hge : ((2 * m - 1 : ℕ) : ℕ∞) ≤ asymptotic_basis_order
        (asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_D m) := by
    apply asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_ord_ge
    intro q hq0 hrep
    by_contra hlt'
    have hlt : q < 2 * m - 1 := by omega
    exact asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_D_lower
      m q hm hq0 hlt hrep
  exact le_antisymm hle hge

private lemma asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_union_eventually
    (m : ℕ) (hm : 0 < m) (A0 : Finset (ZMod m))
    (hcover : ∀ x : ZMod m, ∃ j : ℕ, j ≤ 2 ∧ ∃ f : Fin j → ZMod m,
      (∀ i, f i ∈ A0) ∧ (∑ i, f i) = x)
    (F0 : Finset ℕ) (hF : ∀ x : ℕ, x ∈ F0 ↔ ∃ z ∈ A0, x = 2 * z.val) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ g : Fin 3 → ℕ,
      (∀ i, g i ∈ asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_D m
        ∪ (F0 : Set ℕ)) ∧ (∑ i, g i) = n := by
  have : NeZero m := ⟨Nat.pos_iff_ne_zero.mp hm⟩
  refine ⟨20 * m, ?_⟩
  intro n hn
  obtain ⟨j, hj2, f, hfmem, hfsumz⟩ := hcover (((n / 2 : ℕ) : ZMod m))
  let S : ℕ := ∑ i : Fin j, (f i).val
  let u : Fin j → ℕ := fun i => 2 * (f i).val
  let t : ℕ := n % 2
  let d : ℕ := 3 - j
  have hdpos : 0 < d := by omega
  have htle : t ≤ d := by
    have ht2 : t < 2 := Nat.mod_lt n (by norm_num)
    omega
  have hn2 : n = 2 * (n / 2) + t := by
    have := Nat.div_add_mod n 2
    simpa [t] using this.symm
  have hn2half : 10 * m ≤ n / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
    omega
  have hSle : S ≤ 2 * m := by
    calc
      S ≤ (∑ _i : Fin j, m) := by
        apply Finset.sum_le_sum
        intro i _
        exact Nat.le_of_lt (ZMod.val_lt (f i))
      _ = j * m := by simp [Finset.sum_const]
      _ ≤ 2 * m := Nat.mul_le_mul_right m hj2
  have hSlehalf : S ≤ n / 2 := by omega
  have hScast : (S : ZMod m) = ((n / 2 : ℕ) : ZMod m) := by
    calc
      (S : ZMod m) = ∑ i : Fin j, ((f i).val : ZMod m) := by simp [S]
      _ = ∑ i : Fin j, f i := by simp
      _ = ((n / 2 : ℕ) : ZMod m) := hfsumz
  have hSmod : S ≡ n / 2 [MOD m] := by
    exact (ZMod.natCast_eq_natCast_iff S (n / 2) m).mp hScast
  have hdvd : m ∣ n / 2 - S := (Nat.modEq_iff_dvd' hSlehalf).mp hSmod
  let Q : ℕ := (n / 2 - S) / m
  have hmQ : m * Q = n / 2 - S := Nat.mul_div_cancel' hdvd
  have hQge8 : 8 ≤ Q := by
    rw [show Q = (n / 2 - S) / m from rfl]
    rw [Nat.le_div_iff_mul_le hm]
    omega
  have hQge : d ≤ Q := by omega
  obtain ⟨v, hvD, hvsum⟩ :=
    asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_exists_D_sum
      m d Q t hdpos hQge htle
  have huF : ∀ i : Fin j, u i ∈ F0 := by
    intro i
    rw [hF]
    exact ⟨f i, hfmem i, rfl⟩
  have huD_union : ∀ i : Fin j,
      u i ∈ asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_D m
        ∪ (F0 : Set ℕ) := by
    intro i; exact Or.inr (by simpa using huF i)
  have hvD_union : ∀ i : Fin d,
      v i ∈ asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_D m
        ∪ (F0 : Set ℕ) := by
    intro i; exact Or.inl (hvD i)
  have hsum_u : (∑ i : Fin j, u i) = 2 * S := by
    simp [u, S, Finset.mul_sum]
  have hvsum' : (∑ i : Fin d, v i) = n - 2 * S := by
    rw [hvsum]
    have hcalc : 2 * m * Q + t = 2 * (n / 2 - S) + t := by
      rw [Nat.mul_assoc, hmQ]
    rw [hcalc]; omega
  have h3 : j + d = 3 := by omega
  rw [← h3]
  refine ⟨Fin.append u v, ?_, ?_⟩
  · intro k
    refine Fin.addCases (motive := fun k =>
      Fin.append u v k ∈ asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_D m
        ∪ (F0 : Set ℕ)) ?_ ?_ k
    · intro i
      rw [Fin.append_left]; exact huD_union i
    · intro i
      rw [Fin.append_right]; exact hvD_union i
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [hsum_u, hvsum']; omega

private lemma asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_cyclic_witness
    (k : ℕ) (hk : 1 ≤ k) :
    0 < cyclic_basis_max_order 2 k ∧
    ∃ A : Finset (ZMod (cyclic_basis_max_order 2 k)), A.card = k ∧
      ∀ x : ZMod (cyclic_basis_max_order 2 k),
        ∃ j : ℕ, j ≤ 2 ∧ ∃ f : Fin j → ZMod (cyclic_basis_max_order 2 k),
          (∀ i, f i ∈ A) ∧ (∑ i, f i) = x := by
  classical
  let S : Set ℕ := {m | 0 < m ∧ ∃ A : Finset (ZMod m), A.card = k ∧
    ∀ x : ZMod m, ∃ j : ℕ, j ≤ 2 ∧ ∃ f : Fin j → ZMod m,
      (∀ i, f i ∈ A) ∧ (∑ i, f i) = x}
  have hdef : cyclic_basis_max_order 2 k = sSup S := rfl
  have hbase : k ∈ S := by
    have : NeZero k := ⟨Nat.pos_iff_ne_zero.mp (by omega : 0 < k)⟩
    refine ⟨by omega, Finset.univ, ?_, ?_⟩
    · rw [Finset.card_univ, ZMod.card]
    · intro x
      refine ⟨1, by norm_num, fun _ => x, ?_, ?_⟩
      · intro i; simp
      · simp
  have hnonempty : S.Nonempty := ⟨k, hbase⟩
  have hbdd : BddAbove S := by
    refine ⟨1 + k + k * k, ?_⟩
    intro n hn
    rcases hn with ⟨hnpos, A, hA, hcover⟩
    have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hnpos⟩
    let pair : Finset (ZMod n) := A.biUnion fun a => A.image (fun b => a + b)
    let Bset : Finset (ZMod n) := ({0} ∪ A) ∪ pair
    have hsub : (Finset.univ : Finset (ZMod n)) ⊆ Bset := by
      intro x _
      rcases hcover x with ⟨j, hj, f, hfmem, hfsum⟩
      interval_cases j
      · have hx0 : x = 0 := by simpa using hfsum.symm
        simp [Bset, hx0]
      · have hx1 : x = f 0 := by simpa using hfsum.symm
        simp only [Bset, pair, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_biUnion, Finset.mem_image]
        left; right; rw [hx1]; exact hfmem 0
      · have hx2 : x = f 0 + f 1 := by
          simpa [Fin.sum_univ_two] using hfsum.symm
        simp only [Bset, pair, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_biUnion, Finset.mem_image]
        right
        refine ⟨f 0, hfmem 0, f 1, hfmem 1, ?_⟩
        rw [hx2]
    have hcarduniv : (Finset.univ : Finset (ZMod n)).card = n := by
      rw [Finset.card_univ, ZMod.card]
    have hleuniv : (Finset.univ : Finset (ZMod n)).card ≤ Bset.card :=
      Finset.card_le_card hsub
    rw [hcarduniv] at hleuniv
    have hpair : pair.card ≤ k * k := by
      calc
        pair.card ≤ ∑ a ∈ A, (A.image (fun b => a + b)).card := Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ A, k := by
          apply Finset.sum_le_sum
          intro a ha
          calc
            (A.image (fun b => a + b)).card ≤ A.card := Finset.card_image_le
            _ = k := hA
        _ = k * k := by simp [hA]
    have hUA : ({0} ∪ A).card ≤ 1 + k := by
      calc
        ({0} ∪ A).card ≤ ({0} : Finset (ZMod n)).card + A.card :=
          Finset.card_union_le _ _
        _ = 1 + k := by simp [hA]
    have hB : Bset.card ≤ (1 + k) + k * k := by
      calc
        Bset.card = (({0} ∪ A) ∪ pair).card := rfl
        _ ≤ ({0} ∪ A).card + pair.card := Finset.card_union_le _ _
        _ ≤ (1 + k) + k * k := Nat.add_le_add hUA hpair
    omega
  have hsupmem : sSup S ∈ S := Nat.sSup_mem hnonempty hbdd
  rw [hdef]
  exact hsupmem

/-- For every positive integer k, the deletion bound G_k(3) is at least 2 * m(2, k) - 1. -/
theorem asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one (k : ℕ) (hk : 1 ≤ k) :
    2 * (cyclic_basis_max_order 2 k : ℕ∞) - 1 ≤ asymptotic_basis_deletion_bound 3 k := by
  classical
  obtain ⟨hmpos, A0, hA0card, hcover⟩ :=
    asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_cyclic_witness k hk
  let m := cyclic_basis_max_order 2 k
  have : NeZero m := ⟨Nat.pos_iff_ne_zero.mp hmpos⟩
  let G : Finset ℕ := A0.image (fun z : ZMod m => 2 * z.val)
  have hGcard : G.card = k := by
    have hinj : Function.Injective (fun z : ZMod m => 2 * z.val) := by
      intro a b hab
      have h2 : 2 * a.val = 2 * b.val := hab
      have hval : a.val = b.val := Nat.mul_left_cancel (by norm_num : 0 < 2) h2
      exact ZMod.val_injective m hval
    rw [Finset.card_image_of_injective _ hinj, hA0card]
  have hGchar : ∀ x : ℕ, x ∈ G ↔ ∃ z ∈ A0, x = 2 * z.val := by
    intro x
    simp only [G, Finset.mem_image]
    constructor
    · rintro ⟨z, hz, h⟩; exact ⟨z, hz, h.symm⟩
    · rintro ⟨z, hz, h⟩; exact ⟨z, hz, h.symm⟩
  let A : Set ℕ := asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_D m
    ∪ (G : Set ℕ)
  have hGsub : (G : Set ℕ) ⊆ A := by
    intro x hx; exact Or.inr hx
  have hsub : A \ (G : Set ℕ)
      = asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_D m := by
    ext x
    constructor
    · intro hx
      rcases hx with ⟨hxA, hxG⟩
      rcases hxA with hD | hG'
      · exact hD
      · exact absurd hG' hxG
    · intro hD
      refine ⟨Or.inl hD, ?_⟩
      intro hxG
      rcases (hGchar x).mp hxG with ⟨z, hz, hxz⟩
      rcases hD with ⟨j, hj, hcase⟩
      have hzlt : z.val < m := ZMod.val_lt z
      have hge : 2 * m ≤ 2 * m * j := by
        calc 2 * m = 2 * m * 1 := by rw [Nat.mul_one]
          _ ≤ 2 * m * j := Nat.mul_le_mul_left _ hj
      rcases hcase with h | h
      · rw [h] at hxz; omega
      · rw [h] at hxz; omega
  have hordD : asymptotic_basis_order
        (asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_D m)
      = ((2 * m - 1 : ℕ) : ℕ∞) :=
    asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_D_order m hmpos
  have hordA_le : asymptotic_basis_order A ≤ (3 : ℕ∞) := by
    have hev :=
      asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_union_eventually
        m hmpos A0 hcover G hGchar
    have h := asymptotic_basis_deletion_bound_three_ge_two_mul_cyclic_basis_sub_one_ord_le
      A 3 (by norm_num) hev
    simpa using h
  have hordAG : asymptotic_basis_order (A \ (G : Set ℕ)) ≠ ⊤ := by
    rw [hsub, hordD]
    exact ENat.natCast_ne_top _
  have hxmem : ((2 * m - 1 : ℕ) : ℕ∞) ∈
      {x : ℕ∞ | ∃ (A : Set ℕ) (F : Finset ℕ),
        ∃ (_ : asymptotic_basis_order A ≤ ↑(3 : ℕ))
          (_ : ↑F ⊆ A) (_ : F.card = k)
          (_ : asymptotic_basis_order (A \ ↑F) ≠ ⊤),
          asymptotic_basis_order (A \ ↑F) = x} := by
    refine ⟨A, G, ?_, hGsub, hGcard, hordAG, ?_⟩
    · simpa using hordA_le
    · rw [hsub, hordD]
  have hle : ((2 * m - 1 : ℕ) : ℕ∞) ≤ asymptotic_basis_deletion_bound 3 k := by
    unfold asymptotic_basis_deletion_bound
    exact le_sSup hxmem
  have heq : 2 * (m : ℕ∞) - 1 = ((2 * m - 1 : ℕ) : ℕ∞) := by
    change ((2 : ℕ) : ℕ∞) * (m : ℕ∞) - ((1 : ℕ) : ℕ∞) = ((2 * m - 1 : ℕ) : ℕ∞)
    rw [← ENat.natCast_mul, ← ENat.natCast_sub]
  rw [heq]
  exact hle
