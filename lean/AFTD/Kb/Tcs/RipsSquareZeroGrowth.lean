import AFTD.Prelude

/-!
# rips_square_zero_growth

Topic: combinatorics   Node: bcabbd881738

Provenance: helper lemma. Proposed here for OP-4251. See state/campaigns/hypercube_rips_top_parity_basis/specialization.md.

A family of vectors indexed by row subsets is shifted by adjoining a new index and killed by already present indices. Let M contain the vector indexed by the empty set but omit the one indexed by the full set. If H contains M and all its single shifts and has dimension at most dim M plus one, every family vector lies in H. A gap of two also suffices with at least three rows.
-/

section
namespace RipsGrowth

open Module Finset

variable {F V I : Type*} [Field F] [AddCommGroup V] [Module F V]

private theorem two [FiniteDimensional F V] {M H : Submodule F V}
    (hMH : M ≤ H) {b : ℕ} (hd : finrank F H ≤ finrank F M + b) (hb : b ≤ 2)
    (p q : Module.End F V) (hp : ∀ w ∈ M, p w ∈ H) (hq : ∀ w ∈ M, q w ∈ H)
    {x y z : V} (hx : x ∈ H) (hy : y ∈ H) (hz : z ∉ H)
    (hpx : p x = 0) (hqx : q x = z) (hpy : p y = z) :
    2 ≤ b ∧ ∀ w ∈ H, ∃ m ∈ M, ∃ a c : F, w = m + a • x + c • y := by
  let P := M ⊔ Submodule.span F {x}
  let Q := P ⊔ Submodule.span F {y}
  have hP : M < P := by
    refine lt_of_le_not_ge le_sup_left ?_
    intro h
    have hx' : x ∈ P := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    exact hz (hqx ▸ hq x (h hx'))
  have hQ : P < Q := by
    refine lt_of_le_not_ge le_sup_left ?_
    intro h
    have hy' : y ∈ Q := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    obtain ⟨m, hm, u, hu, hmu⟩ := Submodule.mem_sup.mp (h hy')
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    apply hz
    rw [← hpy, ← hmu, map_add, map_smul, hpx, smul_zero, add_zero]
    exact hp m hm
  have hle : Q ≤ H :=
    sup_le (sup_le hMH ((Submodule.span_singleton_le_iff_mem ..).mpr hx))
      ((Submodule.span_singleton_le_iff_mem ..).mpr hy)
  have hpdim := Submodule.finrank_lt_finrank_of_lt hP
  have hqdim := Submodule.finrank_lt_finrank_of_lt hQ
  have hldim := Submodule.finrank_mono hle
  have heq : Q = H := Submodule.eq_of_le_of_finrank_le hle (by omega)
  refine ⟨by omega, ?_⟩
  intro w hw
  rw [← heq] at hw
  obtain ⟨t, ht, u, hu, htu⟩ := Submodule.mem_sup.mp hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨m, hm, s, hs, hms⟩ := Submodule.mem_sup.mp ht
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hs
  exact ⟨m, hm, a, c, by rw [hms, htu]⟩

private theorem third {M H : Submodule F V}
    (p q t : Module.End F V)
    (hp : ∀ w ∈ M, p w ∈ H) (hq : ∀ w ∈ M, q w ∈ H) (ht : ∀ w ∈ M, t w ∈ H)
    {u x y z : V} (hu : u ∈ M)
    (hpx : p x = 0) (hqx : q x = z) (hpy : p y = z) (hqy : q y = 0)
    (hpz : p z = 0) (hqz : q z = 0)
    (hpt : p (t u) = t x) (hqt : q (t u) = t y) (hqtx : q (t x) = t z)
    (hptz : p (t z) = 0) (hqtz : q (t z) = 0) (httz : t (t z) = 0)
    (hdec : ∀ w ∈ H, ∃ m ∈ M, ∃ a c : F, w = m + a • x + c • y) :
    t z ∈ H := by
  obtain ⟨m, hm, a, c, h⟩ := hdec _ (ht u hu)
  let d : Module.End F V := t - a • p - c • q
  have hd (v : V) : d v = t v - a • p v - c • q v := rfl
  have hdx : d x = p m := by
    rw [hd, ← hpt, h, map_add, map_add, map_smul, map_smul, hpx, hqx, hpy]
    simp
  have hdy : d y = q m := by
    rw [hd, ← hqt, h, map_add, map_add, map_smul, map_smul, hqx, hpy, hqy]
    simp
  have hdh : ∀ w ∈ H, d w ∈ H := by
    intro w hw
    obtain ⟨n, hn, r, s, rfl⟩ := hdec w hw
    rw [map_add, map_add, map_smul, map_smul, hdx, hdy, hd]
    exact H.add_mem (H.add_mem
      (H.sub_mem (H.sub_mem (ht n hn) (H.smul_mem a (hp n hn))) (H.smul_mem c (hq n hn)))
      (H.smul_mem r (hp m hm))) (H.smul_mem s (hq m hm))
  have htz : q (d x) = t z := by
    rw [hd, map_sub, map_sub, map_smul, map_smul, hqtx, hpx, hqx, hqz]
    simp
  obtain ⟨n, hn, r, s, he⟩ := hdec (d x) (hdx.symm ▸ hp m hm)
  have hrel : t z = q n + r • z := by
    rw [← htz, he, map_add, map_add, map_smul, map_smul, hqx, hqy]
    simp
  by_cases hr : r = 0
  · rw [hrel, hr, zero_smul, add_zero]
    exact hq n hn
  have heq := congrArg d hrel
  rw [map_add, map_smul, hd, hd z, hpz, hqz, hptz, hqtz, httz] at heq
  simp only [smul_zero, sub_zero] at heq
  apply (H.smul_mem_iff hr).mp
  exact (H.add_mem_iff_right (hdh _ (hq n hn))).mp (heq ▸ H.zero_mem)

theorem growth [FiniteDimensional F V] [Fintype I] [DecidableEq I]
    (M H : Submodule F V) (e : I → Module.End F V) (v : Finset I → V)
    (h0 : v ∅ ∈ M)
    (hfull : v univ ∉ M) (hshift : ∀ i S, e i (v S) = if i ∈ S then 0 else v (insert i S))
    (hle : M ≤ H) (hstep : ∀ i w, w ∈ M → e i w ∈ H)
    {b : ℕ} (hd : finrank F H ≤ finrank F M + b)
    (hb : b ≤ 1 ∨ b ≤ 2 ∧ 3 ≤ Fintype.card I) :
    ∀ S, v S ∈ H := by
  classical
  intro S₀
  by_contra hmiss
  let bad := univ.filter fun S => v S ∉ H
  have he : bad.Nonempty := ⟨S₀,mem_filter.mpr ⟨mem_univ _,hmiss⟩⟩
  obtain ⟨T, hT, hmin⟩ := exists_min_image bad Finset.card he
  have hz := (mem_filter.mp hT).2
  have hpred (k : I) (hk : k ∈ T) : v (T.erase k) ∈ H := by
    by_contra hn
    exact (card_erase_lt_of_mem hk).not_ge
      (hmin _ (mem_filter.mpr ⟨mem_univ _, hn⟩))
  have hmore : 1 < T.card := by
    have hp : 0 < T.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (by
      intro h
      exact hz (h.symm ▸ hle h0)))
    by_contra hn
    obtain ⟨i, hi⟩ := card_eq_one.mp (show T.card = 1 by omega)
    apply hz
    rw [hi]
    simpa [hshift] using hstep i _ h0
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hmore
  have hpx : e i (v (T.erase j)) = 0 := by
    rw [hshift, if_pos (mem_erase.mpr ⟨hij, hi⟩)]
  have hqx : e j (v (T.erase j)) = v T := by simp [hshift, hj]
  have hpy : e i (v (T.erase i)) = v T := by simp [hshift, hi]
  have hqy : e j (v (T.erase i)) = 0 := by
    rw [hshift, if_pos (mem_erase.mpr ⟨hij.symm, hj⟩)]
  obtain ⟨h2, hdec⟩ := two hle hd (by omega) (e i) (e j) (hstep i) (hstep j)
    (hpred j hj) (hpred i hi) hz hpx hqx hpy
  have hdrop (S : Finset I) (hS : v S ∈ H) (hiS : i ∈ S) (hjS : j ∈ S) : v S ∈ M := by
    obtain ⟨m, hm, a, c, hd'⟩ := hdec _ hS
    have ha : a = 0 := by
      by_contra hn
      have heq : e j (v S) = 0 := by rw [hshift, if_pos hjS]
      rw [hd', map_add, map_add, map_smul, map_smul, hqx, hqy, smul_zero, add_zero] at heq
      exact hz ((H.smul_mem_iff hn).mp
        ((H.add_mem_iff_right (hstep j m hm)).mp (heq.symm ▸ H.zero_mem)))
    have hc : c = 0 := by
      by_contra hn
      have heq : e i (v S) = 0 := by rw [hshift, if_pos hiS]
      rw [hd', map_add, map_add, map_smul, map_smul, hpx, hpy, smul_zero, add_zero] at heq
      exact hz ((H.smul_mem_iff hn).mp
        ((H.add_mem_iff_right (hstep i m hm)).mp (heq.symm ▸ H.zero_mem)))
    simpa [hd', ha, hc] using hm
  have hpair : T = {i, j} := by
    ext l
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hl
      by_contra hn
      have hm := hdrop _ (hpred l hl)
        (mem_erase.mpr ⟨fun h => hn (.inl h.symm), hi⟩)
        (mem_erase.mpr ⟨fun h => hn (.inr h.symm), hj⟩)
      apply hz
      simpa [hshift, hl] using hstep l _ hm
    · rintro (rfl | rfl) <;> assumption
  have hlt : T.card < (univ : Finset I).card := by
    rw [hpair, card_univ]
    have : ({i,j} : Finset I).card = 2 := by simp [hij]
    omega
  obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hki : k ≠ i := by rintro rfl; contradiction
  have hkj : k ≠ j := by rintro rfl; contradiction
  have hx : T.erase j = {i} := by rw [hpair, Finset.pair_comm i j]; simp [hij.symm]
  have hy : T.erase i = {j} := by rw [hpair]; simp [hij]
  have ht : e k (v T) ∈ H := by
    refine third (e i) (e j) (e k) (hstep i) (hstep j) (hstep k) h0
      hpx hqx hpy hqy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hdec
    · simp [hshift, hi]
    · simp [hshift, hj]
    · simp [hshift, hx, hki, hki.symm]
      exact congrArg v (Finset.pair_comm i k)
    · simp [hshift, hy, hkj, hkj.symm]
      exact congrArg v (Finset.pair_comm j k)
    · rw [← hqx]
      simp [hshift, hki, hkj, hkj.symm, hij.symm, hx, insert_comm j k]
    · simp [hshift, hk, hi]
    · simp [hshift, hk, hj]
    · simp [hshift, hk]
  rw [hshift, if_neg hk] at ht
  have hall : ∀ S : Finset I, v (S ∪ insert k T) ∈ M := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [empty_union]
      exact hdrop _ ht (mem_insert_of_mem hi) (mem_insert_of_mem hj)
    | @insert l S _ ih =>
      rw [insert_union]
      by_cases hl : l ∈ S ∪ insert k T
      · rwa [insert_eq_of_mem hl]
      apply hdrop _ _ (by simp [hi]) (by simp [hj])
      simpa only [hshift, if_neg hl] using hstep l _ ih
  have heq : univ ∪ insert k T = (univ : Finset I) := by ext; simp
  exact hfull (by simpa only [heq] using hall univ)

end RipsGrowth
end

open Module Finset in
theorem rips_square_zero_growth {F V I : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Fintype I] [DecidableEq I]
    (M H : Submodule F V) (e : I → Module.End F V) (v : Finset I → V)
    (h0 : v ∅ ∈ M)
    (hfull : v univ ∉ M) (hshift : ∀ i S, e i (v S) = if i ∈ S then 0 else v (insert i S))
    (hle : M ≤ H) (hstep : ∀ i w, w ∈ M → e i w ∈ H)
    {b : ℕ} (hd : finrank F H ≤ finrank F M + b)
    (hb : b ≤ 1 ∨ b ≤ 2 ∧ 3 ≤ Fintype.card I) :
    ∀ S, v S ∈ H := by
  exact RipsGrowth.growth M H e v h0 hfull hshift hle hstep hd hb
