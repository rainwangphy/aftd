import AFTD.Prelude

/-!
# prefix_two_sparse_scalar_strict_gaps

Topic: combinatorics   Node: 4df582fc007b

Provenance: original. Related work: OP-4561, IN-2963. Compare https://arxiv.org/pdf/2612.08645 conjecture 2 and §6. Experiments 83323, 83327, 83329 and 83332 in the single edge test for prefix_two_sparse_star_three_fixed. These refute a proposed extension of the scalar dyadic lower bound to lists of magnitudes each strictly larger than the sum of all preceding ones.

For every natural number H, the following two equivalences hold. Every finite list of step lengths in {1,4,6,13} admits an integer walk confined to the closed interval [0,H], with freely chosen starting position and each change either plus or minus the specified step length, if and only if H is at least 23. Here the walk must stay in the interval at every time including the start. For the alphabet {1,2,4,8,17} the analogous assertion holds if and only if H is at least 31.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

private def psScStep (a m : ℕ) := (m <<< a) ||| (m >>> a)

private def psScCover (A : List ℕ) (B : ℕ) (F : List ℕ) :=
  !F.isEmpty && F.all (fun m => m != 0 && decide (m < 2^(B+1)) &&
    A.all (fun a => F.any fun n => (n &&& psScStep a m) == n))

private def psScTrace (B : ℕ) : List ℕ → ℕ
  | [] => 2^(B+1)-1
  | a::w => (2^(B+1)-1) &&& psScStep a (psScTrace B w)

private def psScPath (B : ℕ) (w : List ℕ) (x : ℕ → ℕ) :=
  (∀ j ≤ w.length, x j ≤ B) ∧
    ∀ j (hj : j < w.length), x (j+1) = x j + w[j] ∨ x j = x (j+1) + w[j]

private theorem psScBit (a m t : ℕ) :
    (psScStep a m).testBit t = true ↔
      ∃ j, m.testBit j = true ∧ (j = t + a ∨ t = j + a) := by
  simp only [psScStep,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro (⟨h,e⟩|h)
    · exact ⟨_,e,Or.inr (by omega)⟩
    exact ⟨_,h,Or.inl (by omega)⟩
  rintro ⟨j,h,e|e⟩
  · exact Or.inr (by rwa [show a+t = j by omega])
  exact Or.inl ⟨by omega,by rwa [show t-a = j by omega]⟩

private theorem psScStart (B : ℕ) (w : List ℕ) (s : ℕ) :
    (psScTrace B w).testBit s = true ↔
      ∃ x : ℕ → ℕ, x 0 = s ∧ psScPath B w x := by
  induction w generalizing s with
  | nil =>
    simp only [psScTrace,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    constructor
    · exact fun h => ⟨fun _ => s,rfl,fun _ _ => by dsimp;omega,fun j hj => by simp at hj⟩
    rintro ⟨x,hx,h,_⟩
    exact Nat.lt_succ_of_le (hx ▸ h 0 le_rfl)
  | cons a w ih =>
    rw [psScTrace,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_two_pow_sub_one,
      decide_eq_true_eq,psScBit]
    constructor
    · rintro ⟨hs,j,hj,he⟩
      obtain ⟨x,h0,hb,hw⟩ := (ih j).mp hj
      refine ⟨fun t => if t = 0 then s else x (t-1),by simp,?_,?_⟩
      · rintro (_|t) ht
        · simpa using Nat.le_of_lt_succ hs
        simpa using hb t (by simpa using ht)
      rintro (_|t) ht
      · simpa [h0] using he
      simpa using hw t (by simpa using ht)
    rintro ⟨x,h0,hb,hw⟩
    refine ⟨by have := hb 0 (by simp); omega,x 1,(ih _).mpr ?_,by subst s; exact hw 0 (by simp)⟩
    exact ⟨fun t => x (t+1),rfl,fun t ht => hb _ (by simpa),
      fun t ht => hw (t+1) (by simpa using ht)⟩

private theorem psScExact (A : List ℕ) (B : ℕ) (F bad : List ℕ)
    (hc : psScCover A B F = true)
    (hf : bad.all (fun a => A.contains a) = true)
    (he : psScTrace (B-1) bad = 0) (H : ℕ) :
    (∀ w : List ℕ, (∀ a ∈ w, a ∈ A) → ∃ x, psScPath H w x) ↔ B ≤ H := by
  constructor
  · intro h
    by_contra! hlt
    obtain ⟨x,hx,hw⟩ := h bad (by simpa using hf)
    have hh := (psScStart (B-1) bad (x 0)).mpr
      ⟨x,rfl,fun t ht => (hx t ht).trans (by omega),hw⟩
    simp [he] at hh
  intro h w hw
  simp only [psScCover,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,
    List.all_eq_true,List.any_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at hc
  have aux (u : List ℕ) (hu : ∀ a ∈ u, a ∈ A) :
      ∃ m ∈ F, ∀ j, m.testBit j = true → (psScTrace H u).testBit j = true := by
    induction u with
    | nil =>
      obtain ⟨m,hm⟩ := List.exists_mem_of_ne_nil F hc.1
      refine ⟨m,hm,?_⟩
      intro j hj
      simp only [psScTrace,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
      by_contra! hj'
      have hh : m < 2^j := (hc.2 m hm).1.2.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      exact Bool.false_ne_true ((Nat.testBit_eq_false_of_lt hh).symm.trans hj)
    | cons a u ih =>
      obtain ⟨m,hm,hs⟩ := ih fun b hb => hu b (by simp [hb])
      obtain ⟨n,hn,heq⟩ := (hc.2 m hm).2 a (hu a (by simp))
      refine ⟨n,hn,?_⟩
      intro j hj
      have ht := congrArg (fun z : ℕ => z.testBit j) heq
      simp only [Nat.testBit_and,hj,Bool.true_and] at ht
      obtain ⟨k,hk,he'⟩ := (psScBit _ _ _).mp ht
      rw [psScTrace,Nat.testBit_and,Bool.and_eq_true,psScBit,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
      refine ⟨?_,k,hs k hk,he'⟩
      by_contra! hj'
      have hh : n < 2^j := (hc.2 n hn).1.2.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      exact Bool.false_ne_true ((Nat.testBit_eq_false_of_lt hh).symm.trans hj)
  obtain ⟨m,hm,hsub⟩ := aux w hw
  obtain ⟨j,hj⟩ := Nat.exists_testBit_of_ne_zero (hc.2 m hm).1.1
  obtain ⟨x,_,hx⟩ := (psScStart _ _ j).mp (hsub _ hj)
  exact ⟨x,hx⟩

theorem prefix_two_sparse_scalar_strict_gaps (H : ℕ) :
    ((∀ w : List ℕ, (∀ a ∈ w, a ∈ [1,4,6,13]) → ∃ x : ℕ → ℕ,
      (∀ j ≤ w.length, x j ≤ H) ∧ ∀ j (hj : j < w.length),
        x (j+1) = x j + w[j] ∨ x j = x (j+1) + w[j]) ↔ 23 ≤ H) ∧
    ((∀ w : List ℕ, (∀ a ∈ w, a ∈ [1,2,4,8,17]) → ∃ x : ℕ → ℕ,
      (∀ j ≤ w.length, x j ≤ H) ∧ ∀ j (hj : j < w.length),
        x (j+1) = x j + w[j] ∨ x j = x (j+1) + w[j]) ↔ 31 ≤ H) := by
  constructor
  · exact psScExact [1,4,6,13] 23
      [16335519, 8373246, 13599219, 5498826, 4089468, 16393311, 12526845, 12281565, 15853455, 9168849, 10462713, 14394843, 15934671, 14614779, 10086297, 2057976, 14181915, 12805827, 1828824, 16449759]
      [13, 6, 13, 4, 13, 6, 13, 4, 13, 6, 13, 4, 13, 6, 13, 4, 6, 13]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) H
  · exact psScExact [1,2,4,8,17] 31
      [1073225724, 4164844575, 3998118519, 3487713267, 3840833319, 2414241777, 3868094823, 4007929719, 3805180743, 1324250994, 3149405661, 3739371387, 1002069468, 2665899897, 4008187767, 2398515057, 4198128735, 3471986547, 787380084, 3099491613, 4252778175, 3421132755, 2105441982, 4020389367, 2946917877, 4159975407, 3623251947, 4231683135, 2347661265, 1608416250, 3755371515, 3095297565, 989609820, 4002042231, 804937716, 4272047487, 2125995390, 2733537093, 3219658749, 2331934545, 4266928767, 2881117653, 1425964842, 3148502493, 4197348447, 4264187007, 3469636467, 2144611326, 3904797975, 2835250965, 721321812, 3873859431, 1476149226, 4272428415, 1852733046, 4233521727, 3974903607, 3565059627, 3487836147, 1340499954, 3972952887, 3865998951, 3115998621, 3471587187, 3141164253, 1860593526, 4222766559, 3686424027, 2612952537, 3149295069, 4139408751, 3135142749]
      [17, 8, 17, 4, 17, 8, 17, 4, 17, 2, 17, 8, 17, 4, 17, 8, 17, 2, 17, 4, 17, 8, 17]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) H
