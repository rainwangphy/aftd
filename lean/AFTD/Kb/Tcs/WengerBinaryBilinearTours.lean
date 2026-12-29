import AFTD.Prelude
import AFTD.Kb.Tcs.AdditiveLayeredCycleLengths

/-!
# wenger_binary_bilinear_tours

Topic: graphs   Node: bc9d4255b145

Provenance: helper lemma. IN-3367, OP-4398. arXiv:2612.38329, Conjecture 1 and Theorems 1.1–1.2. Binary low-dimensional bilinear cells. See bilinear.md and the additive layered tour lemma.

Let F be a finite field of characteristic two, U a finite F-module and A the two-dimensional binary plane. Suppose an additive injection ι from A to F and an additive f from F to U have all ι(a) times f(ι(t)) in the additive subgroup V, and the products z times f(ι(t)) generate U modulo V as z ranges over F. Then there are m,d with m positive, 4m equal to the size of F and 4m times 2^d times the size of V equal to the product of the sizes of F and U. At every scale j≤d there is a cyclic sequence of m·2^j pairs of a level representative and a tail, with unique representatives of the used cosets, no repeated pair modulo ι(A) and V, and each tail increment congruent modulo V to the level increment times f of the old level plus an embedded symbol inside f.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

namespace WGBil
abbrev Z := ZMod 2
abbrev A := Z × Z
abbrev S := Z × Z × Z
abbrev T := Z × Z × Z × Z
def μS (x t : A) : S := (x.1*t.1, x.1*t.2+x.2*t.1, x.2*t.2)
def μT (x t : A) : T := (x.1*t.1, x.2*t.1, x.1*t.2, x.2*t.2)
def μ4 (x t : A) : A := (x.1*t.1+x.2*t.2, x.1*t.2+x.2*t.1+x.2*t.2)
def paths {B : Type} [AddCommGroup B] (μ : A → A → B) (k : ℕ) :=
  ∀ (t : A) (b : B), ∃ x y : ℕ → A × B,
    Set.InjOn x (Set.Iio k) ∧ Set.InjOn y (Set.Iio k) ∧
    x 0 = 0 ∧ y (k-1) = (t,b) ∧
    (∀ i < k, (y i).2 = (x i).2 + μ (x i).1 (y i).1) ∧
    (∀ i, i+1 < k → (y i).2 = (x (i+1)).2 + μ (x (i+1)).1 (y i).1)

def spans {F U : Type*} [Field F] [AddCommGroup U] [Module F U]
    (ι : A →+ F) (f : F →+ U) (V : AddSubgroup U) :=
  ∀ H : AddSubgroup U, V ≤ H → (∀ z : F, ∀ a : A, z • f (ι a) ∈ H) → H = ⊤

def model {F U : Type*} [Field F] [AddCommGroup U] [Module F U]
    (f : F →+ U) {B : Type} [AddCommGroup B] (μ : A → A → B) :=
  ∃ (ι : A →+ F) (j : B →+ U), Function.Injective ι ∧ Function.Injective j ∧
    (∀ a t, j (μ a t) = ι a • f (ι t)) ∧ spans ι f j.range

def graph (F : Type*) [Field F] [CharP F 2] : F →+ F × F where
  toFun t := (t,t^2)
  map_zero' := by simp
  map_add' x y := by simp [CharTwo.add_sq]

end WGBil

namespace WGBil

lemma cancel_offsets {D : Type*} [AddCommGroup D] (m : ℕ)
    (a : ℕ → D) (B : ℕ → AddSubgroup D)
    (gen : ∀ H : AddSubgroup D, (∀ i < m, B i ≤ H) → H = ⊤) :
    ∃ u : ℕ → D, (∀ i < m, u i ∈ B i) ∧
      ∑ i ∈ Finset.range m, (a i + u i) = 0 := by
  let J : AddSubgroup D := {
    carrier := {x | ∃ v : ℕ → D, (∀ i < m, v i ∈ B i) ∧ ∑ i ∈ Finset.range m, v i = x}
    zero_mem' := ⟨fun _ => 0, fun i _ => (B i).zero_mem, by simp⟩
    add_mem' := by
      rintro x y ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
      exact ⟨fun i => u i + v i, fun i hi => (B i).add_mem (hu i hi) (hv i hi),
        by rw [Finset.sum_add_distrib]⟩
    neg_mem' := by
      rintro x ⟨u,hu,rfl⟩
      exact ⟨fun i => -u i, fun i hi => (B i).neg_mem (hu i hi),
        by rw [Finset.sum_neg_distrib]⟩ }
  have top : J = ⊤ := by
    apply gen
    intro i hi x hx
    refine ⟨fun l => if l = i then x else 0, ?_, by simp [hi]⟩
    intro l _
    by_cases h : l = i
    · subst l
      simpa using hx
    · simpa only [if_neg h] using (B l).zero_mem
  have z : -(∑ i ∈ Finset.range m, a i) ∈ J := by simp [top]
  obtain ⟨u, hu, he⟩ := z
  exact ⟨u, hu, by rw [Finset.sum_add_distrib, he, add_neg_cancel]⟩

lemma level_cycle {F : Type*} [AddCommGroup F] [Fintype F]
    (ι : A →+ F) (hi : Function.Injective ι) :
    ∃ (m : ℕ) (r : ℕ → F), 0 < m ∧ m*4 = Fintype.card F ∧
      (∀ i l, i%m = l%m → r i = r l) ∧
      (∀ i l, ∀ a b : A, r i + ι a = r l + ι b → i%m = l%m) ∧
      ∀ z : F, ∃ i < m, z + r 0 - r i ∈ ι.range := by
  classical
  have bij : Function.Bijective ι.rangeRestrict :=
    ⟨fun _ _ h => hi (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩
  have four : Nat.card ι.range = 4 := by
    rw [← Nat.card_congr (Equiv.ofBijective _ bij), Nat.card_eq_fintype_card]
    simp [A, Z]
  let m := Fintype.card (F ⧸ ι.range)
  have hm : 0 < m := Fintype.card_pos
  have num : m * 4 = Fintype.card F := by
    unfold m
    rw [← Nat.card_eq_fintype_card (α := F ⧸ ι.range),
      ← Nat.card_eq_fintype_card (α := F), ← four]
    exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup ι.range).symm
  let ρ := QuotientAddGroup.mk' ι.range
  have kill (x : F) : ρ x = 0 ↔ x ∈ ι.range := QuotientAddGroup.eq_zero_iff x
  let e : Fin m ≃ (F ⧸ ι.range) := (Fintype.equivFin _).symm
  have reps : ∀ i : Fin m, ∃ z : F, ρ z = e i :=
    fun i => QuotientAddGroup.mk'_surjective _ (e i)
  choose rep hrep using reps
  let t (i : ℕ) : Fin m := ⟨i%m, Nat.mod_lt i hm⟩
  let r (i : ℕ) := rep (t i)
  have qr (i : ℕ) : ρ (r i) = e (t i) := hrep _
  refine ⟨m, r, hm, num, ?_, ?_, ?_⟩
  · intro i l h
    have ht : t i = t l := Fin.ext h
    exact congrArg rep ht
  · intro i l a b eq
    have hd : r i - r l ∈ ι.range := by
      refine ⟨b-a, ?_⟩
      rw [map_sub, show r i = r l + ι b - ι a from eq_sub_of_add_eq eq]
      abel
    have he : ρ (r i) = ρ (r l) := sub_eq_zero.mp (by
      rw [← map_sub]
      exact (kill _).mpr hd)
    rw [qr, qr] at he
    exact congrArg Fin.val (e.injective he)
  · intro z
    obtain ⟨i, hi⟩ := e.surjective (ρ (z + r 0))
    have ti : t i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    refine ⟨i.val, i.isLt, (kill _).mp ?_⟩
    rw [map_sub, qr, ti, hi, sub_self]

lemma level_span {F U D : Type*} [Field F] [AddCommGroup U] [Module F U]
    [AddCommGroup D] (ι : A →+ F) (f : F →+ U) (V : AddSubgroup U)
    (inc : ∀ a t, ι a • f (ι t) ∈ V) (span : spans ι f V)
    (π : U →+ D) (onto : Function.Surjective π) (zero : ∀ x ∈ V, π x = 0)
    (m : ℕ) (r : ℕ → F) (cov : ∀ z : F, ∃ i < m, z + r 0 - r i ∈ ι.range)
    (H : AddSubgroup D)
    (h : ∀ i < m, ∀ t : A, π ((r (i+1) - r i) • f (ι t)) ∈ H) :
    H = ⊤ := by
  have sub : V ≤ H.comap π := by
    intro x hx
    change π x ∈ H
    rw [zero x hx]
    exact H.zero_mem
  have whole : H.comap π = ⊤ := by
    apply span _ sub
    intro z a
    obtain ⟨i, hi, b, hb⟩ := cov z
    have diff : ∀ l ≤ m, π ((r l - r 0) • f (ι a)) ∈ H := by
      intro l
      induction l with
      | zero => intro _; simp
      | succ l ih =>
        intro hl
        have hs := H.add_mem (h l (by omega) a) (ih (by omega))
        rw [← map_add, ← add_smul, sub_add_sub_cancel] at hs
        exact hs
    have hb' : π (ι b • f (ι a)) ∈ H := sub (inc b a)
    have hz : z = ι b + (r i - r 0) := by rw [hb]; abel
    change π (z • f (ι a)) ∈ H
    rw [hz, add_smul, map_add]
    exact H.add_mem hb' (diff i hi.le)
  apply top_unique
  intro x _
  obtain ⟨u, rfl⟩ := onto x
  change u ∈ H.comap π
  simp [whole]

end WGBil

set_option maxHeartbeats 1500000 in
open WGBil in

theorem wenger_binary_bilinear_tours {F U : Type*} [Field F] [Fintype F] [CharP F 2]
    [AddCommGroup U] [Module F U] [Fintype U] (ι : A →+ F)
    (hi : Function.Injective ι) (f : F →+ U) (V : AddSubgroup U)
    (inc : ∀ a t, ι a • f (ι t) ∈ V) (span : spans ι f V) :
    ∃ m d : ℕ, 0 < m ∧ m*4 = Fintype.card F ∧
      m * 2^d * (4 * Nat.card V) = Fintype.card F * Fintype.card U ∧
      ∀ j ≤ d, ∃ (r : ℕ → F) (y : ℕ → U), let M := m*2^j;
        r M = r 0 ∧ y M = y 0 ∧
        (∀ i < M, ∀ l < M, ∀ a b : A, r i + ι a = r l + ι b → r i = r l) ∧
        (∀ i < M, ∀ l < M, ∀ a b : A, r i + ι a = r l + ι b → y i - y l ∈ V → i=l) ∧
        ∀ i < M, ∃ t : A, y (i+1) - y i - (r (i+1) - r i) • f (r i + ι t) ∈ V := by
  classical
  obtain ⟨m, r, hm, num, per, sep, cov⟩ := level_cycle ι hi
  let π := QuotientAddGroup.mk' V
  have onto : Function.Surjective π := QuotientAddGroup.mk'_surjective V
  have kill (x : U) : π x = 0 ↔ x ∈ V := QuotientAddGroup.eq_zero_iff x
  have killed (b : U ⧸ V) : (2 : ℕ) • b = 0 := by
    obtain ⟨u, rfl⟩ := onto b
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero F 2,
      zero_smul, map_zero]
  have hp : IsPGroup 2 (Multiplicative (U ⧸ V)) := by
    intro g
    refine ⟨1, ?_⟩
    rw [pow_one]
    apply Multiplicative.ext
    rw [toAdd_pow, toAdd_one]
    exact killed _
  obtain ⟨d, hd⟩ := hp.exists_card_eq
  have size : Nat.card (U ⧸ V) = 2^d :=
    (Nat.card_congr Multiplicative.ofAdd).trans hd
  have count : Fintype.card U = 2^d * Nat.card V := by
    rw [← Nat.card_eq_fintype_card, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup V,
      size]
  let δ (i : ℕ) := r (i+1) - r i
  let T (i : ℕ) : A →+ (U ⧸ V) := {
    toFun := fun t => π (δ i • f (ι t))
    map_zero' := by simp only [map_zero, smul_zero]
    map_add' := by intro a b; simp only [map_add, smul_add] }
  let B (i : ℕ) := (T i).range
  have gen (H : AddSubgroup (U ⧸ V)) (h : ∀ i < m, B i ≤ H) : H = ⊤ := by
    apply level_span ι f V inc span π onto (fun x hx => (kill x).mpr hx) m r cov H
    intro i him t
    exact h i him ⟨t, rfl⟩
  let a (i : ℕ) := π (δ i • f (r i))
  obtain ⟨u, hu, sum0⟩ := cancel_offsets m a B gen
  have rm (i : ℕ) : r (i%m) = r i := per _ _ (Nat.mod_mod _ _)
  have dm (i : ℕ) : δ (i%m) = δ i := by
    unfold δ
    rw [per (i%m+1) (i+1) (Nat.mod_add_mod i m 1), rm]
  choose lift hlift using (show ∀ x : U ⧸ V, ∃ y : U, π y = x from onto)
  refine ⟨m, d, hm, num, ?_, ?_⟩
  · rw [← num, count]
    ac_rfl
  intro j hj
  have bound : 2^j ≤ Nat.card (U ⧸ V) := by
    rw [size]
    exact Nat.pow_le_pow_right (by decide) hj
  obtain ⟨x, cl, step, inj⟩ :=
    additive_layered_cycle_lengths 2 m hm killed (fun i => a i + u i) B gen j bound
      (Or.inr sum0)
  let y (i : ℕ) := lift (x i)
  have qy (i : ℕ) : π (y i) = x i := hlift _
  refine ⟨r, y, ?_, ?_, ?_, ?_, ?_⟩
  · exact per _ _ (by simp)
  · exact congrArg lift cl
  · intro i _ l _ b c eq
    exact per i l (sep i l b c eq)
  · intro i him l hlm b c eq hy
    have he : π (y i) = π (y l) := sub_eq_zero.mp (by
      rw [← map_sub]
      exact (kill _).mpr hy)
    rw [qy, qy] at he
    exact inj him hlm (Prod.ext (sep i l b c eq) he)
  · intro i him
    have h := (B (i%m)).add_mem (step i him) (hu _ (Nat.mod_lt i hm))
    rw [← sub_sub, sub_add_cancel] at h
    obtain ⟨t, ht⟩ := h
    change π (δ (i%m) • f (ι t)) = x (i+1) - x i - π (δ (i%m) • f (r (i%m))) at ht
    rw [dm, rm] at ht
    refine ⟨t, (kill _).mp ?_⟩
    change π (y (i+1) - y i - δ i • f (r i + ι t)) = 0
    rw [map_sub, map_sub, qy, qy, map_add f, smul_add, map_add, ht]
    abel
