import AFTD.Prelude
import AFTD.Kb.Tcs.HasIndexOneOa
import AFTD.Kb.Tcs.OaThreeFiveTernaryInflation
import AFTD.Kb.Tcs.OaThreeFiveProjectionRows
import AFTD.Kb.Tcs.OaThreeFiveTernaryHoleRows

/-!
# oa_three_five_projection_inflation

Topic: combinatorics   Node: 70592321dc04

Provenance: helper lemma. Projection variant of the single-hole inflation in arXiv:2612.40199, Section 2 and Construction 3.3 for OP-4505.

Let K, G, F and H be finite fields with K of odd characteristic, F a K-algebra, |F| = |K||H|, and G and H of size at least five. If an index-one OA(3,5,|K|+1) exists, then so does an index-one OA(3,5,|G||F|+|H|).
-/

set_option maxHeartbeats 1400000
namespace OAprojection
open OAternary
open scoped Classical
noncomputable section

-- Use any array on r+1 symbols. Label one distinguished row by zero
-- in every column and remove that row from the product with H.
theorem full (F H : Type) [Field H] [Fintype F] [Fintype H] (r : ℕ)
    (hf : Fintype.card F = r * Fintype.card H) (hh : 5 ≤ Fintype.card H)
    (base : has_index_one_oa 3 5 (r+1)) :
    ∃ (D : Type) (inst : Fintype D), letI := inst;
      ∃ R : D → Fin 5 → F ⊕ H,
        Fintype.card D = (Fintype.card F + Fintype.card H)^3 - (Fintype.card H)^3 ∧
        (∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → ∀ d e : D,
          R d i = R e i → R d j = R e j → R d k = R e k → d = e) ∧
        (∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → ∀ d : D,
          (∃ x, R d i = Sum.inl x) ∨ (∃ x, R d j = Sum.inl x) ∨
          (∃ x, R d k = Sum.inl x)) := by

  classical
  obtain ⟨_,_,A,hA⟩ := base
  let D := ↥A
  let R (d : D) (i : Fin 5) := d.val i
  have sep : separates R := by
    intro i j k hij hik hjk d e hi hj hk
    let u : Fin 3 → Fin 5 := ![i,j,k]
    have hu : Function.Injective u := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [u,hij,hik,hjk,Ne.symm hij,Ne.symm hik,Ne.symm hjk]
    apply Subtype.ext
    apply (hA u hu (fun x => R d (u x))).unique ⟨d.property,fun _ => rfl⟩
    refine ⟨e.property,?_⟩
    intro x
    fin_cases x
    · exact hi.symm
    · exact hj.symm
    · exact hk.symm
  let u : Fin 3 → Fin 5 := ![0,1,2]
  let π (d : D) (i : Fin 3) := R d (u i)
  have hπ : Function.Bijective π := by
    constructor
    · intro d e he
      exact sep 0 1 2 (by decide) (by decide) (by decide) d e
        (congrFun he 0) (congrFun he 1) (congrFun he 2)
    · intro y
      have hu : Function.Injective u := by
        intro a b
        fin_cases a <;> fin_cases b <;> simp [u]
      obtain ⟨d,hd,hy⟩ := (hA u hu y).exists
      exact ⟨⟨d,hd⟩,funext hy⟩
  have hD : Fintype.card D = (r+1)^3 := by
    simpa using Fintype.card_congr (Equiv.ofBijective π hπ)
  obtain ⟨d₀,_⟩ := hπ.2 (fun _ => 0)
  obtain ⟨v⟩ : Nonempty (Fin 5 ↪ H) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hh)
  let enc (i : Fin 5) : ({a : Fin (r+1) // ¬a = R d₀ i} × H) ≃ F :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_subtype_compl (fun a => a = R d₀ i),
        Fintype.card_subtype_eq, Fintype.card_fin, Nat.add_sub_cancel, hf])
  let pair (i : Fin 5) (a : Fin (r+1)) (b : H) : F ⊕ H :=
    if h : a = R d₀ i then Sum.inr b else Sum.inl (enc i (⟨a,h⟩, b))
  have inj {i : Fin 5} {a c : Fin (r+1)} {b d : H}
      (he : pair i a b = pair i c d) : a = c ∧ b = d := by
    by_cases ha : a = R d₀ i
    · by_cases hc : c = R d₀ i
      · exact ⟨ha.trans hc.symm, by simpa [pair, ha, hc] using he⟩
      · simp [pair, ha, hc] at he
    · by_cases hc : c = R d₀ i
      · simp [pair, ha, hc] at he
      · simp only [pair, dif_neg ha, dif_neg hc, Sum.inl.injEq] at he
        have eq := (enc i).injective he
        exact ⟨congrArg Subtype.val (congrArg Prod.fst eq), congrArg Prod.snd eq⟩
  let E := {d : D // ¬ d = d₀} × (H × H × H)
  let T (d : E) (i : Fin 5) := pair i (R d.1.val i) (poly d.2 (v i))
  refine ⟨E, inferInstance, T, ?_, ?_, ?_⟩
  · unfold E
    rw [Fintype.card_prod, Fintype.card_subtype_compl (fun d : D => d = d₀),
      Fintype.card_subtype_eq, hD, Fintype.card_prod, Fintype.card_prod]
    apply Nat.eq_sub_of_add_eq
    have hpos : 1 ≤ (r+1)^3 := Nat.one_le_pow _ _ (by omega)
    zify [hpos] at hf ⊢
    rw [hf]
    ring
  · intro i j k hij hik hjk d e hi hj hk
    exact Prod.ext (Subtype.ext (sep i j k hij hik hjk d.1.val e.1.val
      (inj hi).1 (inj hj).1 (inj hk).1))
      (poly_inj (v.injective.ne hij) (v.injective.ne hik) (v.injective.ne hjk)
        (inj hi).2 (inj hj).2 (inj hk).2)
  · intro i j k hij hik hjk d
    have vanish (l : Fin 5) (h : ¬ ∃ x, T d l = Sum.inl x) : R d.1.val l = R d₀ l := by
      by_contra hn
      exact h ⟨enc l (⟨_, hn⟩, poly d.2 (v l)), dif_neg hn⟩
    by_contra he
    obtain ⟨hi, hj, hk⟩ := (show (¬ ∃ x, T d i = Sum.inl x) ∧
        (¬ ∃ x, T d j = Sum.inl x) ∧ (¬ ∃ x, T d k = Sum.inl x) from
      by simpa only [not_or] using he)
    exact d.1.property (sep i j k hij hik hjk d.1.val d₀ (vanish i hi) (vanish j hj) (vanish k hk))

end
end OAprojection

open OAternary OAprojection in
theorem oa_three_five_projection_inflation (K G F H : Type)
    [Field K] [Field G] [Field F] [Algebra K F] [Field H]
    [Fintype K] [Fintype G] [Fintype F] [Fintype H]
    (odd : (2 : K) ≠ 0) (hg : 5 ≤ Fintype.card G) (hh : 5 ≤ Fintype.card H)
    (hf : Fintype.card F = Fintype.card K * Fintype.card H)
    (base : has_index_one_oa 3 5 (Fintype.card K + 1)) :
    has_index_one_oa 3 5 (Fintype.card G * Fintype.card F + Fintype.card H) := by
  classical
  have le : Fintype.card H ≤ Fintype.card F := by
    rw [hf]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  obtain ⟨u⟩ : Nonempty (Fin 5 ↪ G) := Function.Embedding.nonempty_of_card_le (by simpa)
  obtain ⟨v⟩ : Nonempty (Fin 5 ↪ F) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin]; omega)
  obtain ⟨w⟩ : Nonempty (Fin 5 ↪ H) := Function.Embedding.nonempty_of_card_le (by simpa)
  obtain ⟨S,hS,ord⟩ := oa_three_five_projection_rows K F H odd (by omega) hf
  obtain ⟨D,inst,T,ct,ht,cover⟩ := OAprojection.full F H (Fintype.card K) hf hh base
  let P := G × G × {x : G // ¬x = 0}
  let L := G × {x : G // ¬x = 0}
  let q (a : P) := (a.1, a.2.1, a.2.2.val)
  let l (a : L) := (a.1, a.2.val, (0 : G))
  let c (a : G) := (a, (0 : G), (0 : G))
  let Q (a : P) (i : Fin 5) := poly (q a) (u i)
  let M (a : L) (i : Fin 5) := poly (l a) (u i)
  let C (a : G) (i : Fin 5) := poly (c a) (u i)
  let R (d : F × F × F) (i : Fin 5) : F ⊕ H := Sum.inl (poly d (v i))
  let U (d : H × H × H) (i : Fin 5) : (G × F) ⊕ H := Sum.inr (poly d (w i))
  have quad {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (d : F × F × F) (a b : G × G × G)
      (h : permits (R d) (fun i => poly a (u i)) (fun i => poly b (u i)) i j k) :
      a = b :=
    poly_inj (u.injective.ne hij) (u.injective.ne hik) (u.injective.ne hjk)
      (h.1 ⟨_,rfl⟩) (h.2.1 ⟨_,rfl⟩) (h.2.2 ⟨_,rfl⟩)
  have first : separates (attach Q R) := by
    apply attach_sep
    · intro i j k hij hik hjk d e hi hj hk
      exact poly_inj (v.injective.ne hij) (v.injective.ne hik) (v.injective.ne hjk)
        (Sum.inl.inj hi) (Sum.inl.inj hj) (Sum.inl.inj hk)
    intro i j k hij hik hjk a b d h
    have heq := quad hij hik hjk d (q a) (q b) h
    exact Prod.ext (congrArg (fun x : G × G × G => x.1) heq) (Prod.ext (congrArg (fun x : G × G × G => x.2.1) heq)
      (Subtype.ext (congrArg (fun x : G × G × G => x.2.2) heq)))
  have second : separates (attach M S) := by
    apply attach_sep M S hS
    intro i j k hij hik hjk a b d h
    have heq := align (ord d) u hij hik hjk (d := l a) (e := l b) rfl h
    exact Prod.ext (congrArg (fun x : G × G × G => x.1) heq) (Subtype.ext (congrArg (fun x : G × G × G => x.2.1) heq))
  have third : separates (attach C T) := by
    apply attach_sep C T ht
    intro i j k hij hik hjk a b d h
    rcases cover i j k hij hik hjk d with hi | hj | hk
    · simpa [C,c,poly] using h.1 hi
    · simpa [C,c,poly] using h.2.1 hj
    · simpa [C,c,poly] using h.2.2 hk
  have fourth : separates U := by
    intro i j k hij hik hjk d e hi hj hk
    exact poly_inj (w.injective.ne hij) (w.injective.ne hik) (w.injective.ne hjk)
      (Sum.inr.inj hi) (Sum.inr.inj hj) (Sum.inr.inj hk)
  have last : separates (Sum.elim (attach C T) U) := by
    apply union_sep third fourth
    intro i j k hij hik hjk d e hi hj hk
    rcases cover i j k hij hik hjk d.2 with h | h | h
    · exact no_holes (r := T d.2) (i := i) (a := C d.1 i) (y := poly e (w i)) hi h
    · exact no_holes (r := T d.2) (i := j) (a := C d.1 j) (y := poly e (w j)) hj h
    · exact no_holes (r := T d.2) (i := k) (a := C d.1 k) (y := poly e (w k)) hk h
  have tailSep : separates (Sum.elim (attach M S) (Sum.elim (attach C T) U)) := by
    apply union_sep second last
    rintro i j k hij hik hjk d (e|e) hi hj hk
    · have heq := align (ord d.2) u hij hik hjk (d := l d.1) (e := c e.1) rfl
        (attach_cross M S C T d e hi hj hk)
      exact d.1.2.property (congrArg (fun x : G × G × G => x.2.1) heq)
    · have hn (o : Fin 5) (ho : attach M S d o = U e o) : pos d.2.1 = some o := by
        by_contra h
        exact no_holes (r := S d.2) (i := o) (a := M d.1 o) (y := poly e (w o)) ho (ord d.2 o h)
      exact hij (Option.some.inj ((hn i hi).symm.trans (hn j hj)))
  have total : separates (Sum.elim (attach Q R)
      (Sum.elim (attach M S) (Sum.elim (attach C T) U))) := by
    apply union_sep first tailSep
    rintro i j k hij hik hjk d (e|e|e) hi hj hk
    · have heq := quad hij hik hjk d.2 (q d.1) (l e.1) (attach_cross Q R M S d e hi hj hk)
      exact d.1.2.2.property (congrArg (fun x : G × G × G => x.2.2) heq)
    · have heq := quad hij hik hjk d.2 (q d.1) (c e.1) (attach_cross Q R C T d e hi hj hk)
      exact d.1.2.2.property (congrArg (fun x : G × G × G => x.2.2) heq)
    · exact no_holes (r := R d.2) (i := i) (a := Q d.1 i) (y := poly e (w i)) hi ⟨_,rfl⟩
  apply to_array _ total (by omega) (by simp)
  simp only [P,L,Fintype.card_sum,Fintype.card_prod,Fintype.card_subtype_compl,
    Fintype.card_subtype_eq,spare_card K odd]
  have he : Fintype.card D + Fintype.card H ^ 3 =
      (Fintype.card F + Fintype.card H)^3 := by
    rw [ct, Nat.sub_add_cancel (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)]
  have ha : Fintype.card G - 1 + 1 = Fintype.card G := Nat.sub_add_cancel (by omega)

  zify at hf he ha ⊢
  linear_combination (Fintype.card G : ℤ) * he +
    ((Fintype.card G : ℤ)^2 * (Fintype.card F : ℤ)^3 +
      (Fintype.card G : ℤ) * ((Fintype.card K : ℤ) + 3) *
      (Fintype.card H : ℤ) * (Fintype.card F : ℤ)^2) * ha -
    (Fintype.card G : ℤ) * ((Fintype.card G : ℤ) - 1) * (Fintype.card F : ℤ)^2 * hf
