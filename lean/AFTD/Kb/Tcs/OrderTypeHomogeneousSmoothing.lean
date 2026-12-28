import AFTD.Prelude
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# order_type_homogeneous_smoothing

Topic: combinatorics   Node: 4587e8c5a5d0

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment and the order-type homogeneous insertion argument.

Repeat points of an order-type homogeneous sequence of length at least d+1 according to any monotone surjection. Each copy may be perturbed within any prescribed open neighborhood to make the resulting sequence order-type homogeneous.
-/

set_option maxHeartbeats 1200000
namespace OrderedSmoothing

open Filter Topology
variable {d n m : ℕ}

noncomputable def liftMatrix (q : Fin m → Fin d → ℝ) (f : Fin (d+1) → Fin m) :
    Matrix (Fin (d+1)) (Fin (d+1)) ℝ := fun i j => Matrix.vecCons 1 (q (f j)) i

noncomputable def minor (s : ℝ) (q : Fin m → Fin d → ℝ) (f : Fin (d+1) → Fin m) :=
  s * (liftMatrix q f).det

theorem weak {q : Fin m → Fin d → ℝ} {s : ℝ}
    (h : ∀ f, StrictMono f → 0 ≤ minor s q f) (f : Fin (d+1) → Fin m) (hf : Monotone f) :
    0 ≤ minor s q f := by
  by_cases hi : Function.Injective f
  · exact h _ (hf.strictMono_of_injective hi)
  unfold Function.Injective at hi
  push Not at hi
  obtain ⟨a,b,hab,hne⟩ := hi
  have he : (liftMatrix q f).det = 0 := Matrix.det_zero_of_column_eq hne (by
    intro i
    simp [liftMatrix, hab])
  simp [minor, he]

noncomputable def slide (q : Fin m → Fin d → ℝ) (a b : Fin m) (u : ℝ) :
    Fin m → Fin d → ℝ :=
  fun x => if x = a then (1-u) • q a + u • q b else q x

theorem sliding (s : ℝ) (q : Fin m → Fin d → ℝ) (a b : Fin m) (u : ℝ)
    (f : Fin (d+1) → Fin m) (hf : StrictMono f) :
    minor s (slide q a b u) f =
      (1-u) * minor s q f + u * minor s q (fun j => if f j = a then b else f j) := by
  by_cases hh : ∃ j, f j = a
  · obtain ⟨j,rfl⟩ := hh
    let A := liftMatrix q f
    let c := Matrix.vecCons (1 : ℝ) (q b)
    have he : liftMatrix (slide q (f j) b u) f =
        A.updateCol j ((1-u) • (fun k => A k j) + u • c) := by
      ext i k
      rw [Matrix.updateCol_apply]
      by_cases hj : k = j
      · subst k
        induction i using Fin.cases with
        | zero => simp [A, c, liftMatrix]
        | succ i => simp [A, c, liftMatrix, slide]
      · simp [A, liftMatrix, slide, hj, hf.injective.ne hj]
    have hb : liftMatrix q (fun i => if f i = f j then b else f i) = A.updateCol j c := by
      ext i k
      by_cases hj : k = j
      · subst k
        simp [A, liftMatrix, c]
      · simp [A, liftMatrix, hj, hf.injective.ne hj]
    unfold minor
    rw [he, hb, Matrix.det_updateCol_add, Matrix.det_updateCol_smul,
      Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]
    dsimp [A]
    ring
  · push Not at hh
    have he : liftMatrix (slide q a b u) f = liftMatrix q f := by
      ext i j
      simp [liftMatrix, slide, hh j]
    have hb : (fun j => if f j = a then b else f j) = f := by
      funext j
      simp [hh j]
    unfold minor
    rw [he, hb]
    ring

theorem propagate {s : ℝ} {q : Fin m → Fin d → ℝ}
    {U : Fin m → Set (Fin d → ℝ)} (ho : ∀ i, IsOpen (U i)) (hq : ∀ i, q i ∈ U i)
    (hn : ∀ f, StrictMono f → 0 ≤ minor s q f)
    (hmax : ∀ z : Fin m → Fin d → ℝ, (∀ i, z i ∈ U i) →
      (∀ f, StrictMono f → 0 ≤ minor s z f) →
      (∀ f, StrictMono f → 0 < minor s q f → 0 < minor s z f) →
      ∀ f, StrictMono f → 0 < minor s z f → 0 < minor s q f)
    (a b : Fin m) (hab : a.val ≤ b.val+1) (hba : b.val ≤ a.val+1)
    (f : Fin (d+1) → Fin m) (hf : StrictMono f)
    (hg : 0 < minor s q (fun i => if f i = a then b else f i)) :
    0 < minor s q f := by
  have hc : Continuous (fun u : ℝ => (1-u) • q a + u • q b) := by fun_prop
  have he : ∀ᶠ u : ℝ in 𝓝[>] 0, (1-u) • q a + u • q b ∈ U a :=
    ((hc.continuousAt.tendsto).eventually ((ho a).eventually_mem
      (by simpa using hq a : (1-(0:ℝ)) • q a + (0:ℝ) • q b ∈ U a))).filter_mono
      nhdsWithin_le_nhds
  have hu1 : ∀ᶠ u : ℝ in 𝓝[>] 0, u < 1 :=
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1) : ∀ᶠ u : ℝ in 𝓝 0, u < 1).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨u, hu, hu', hu''⟩ := (he.and (hu1.and
    (self_mem_nhdsWithin : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u))).exists
  have h0 : 0 < 1-u := sub_pos.mpr hu'
  have hweak (g : Fin (d+1) → Fin m) (h : StrictMono g) :
      0 ≤ minor s q (fun i => if g i = a then b else g i) := by
    apply weak hn
    intro i j hij
    rcases hij.eq_or_lt with rfl|hij
    · exact le_rfl
    have := h hij
    dsimp
    split_ifs <;> omega
  refine hmax (slide q a b u) ?_ ?_ ?_ _ hf ?_
  · intro i
    by_cases hi : i = a
    · subst i
      simpa [slide] using hu
    · simpa [slide, hi] using hq i
  · intro g h
    rw [sliding _ _ _ _ _ _ h]
    exact add_nonneg (mul_nonneg h0.le (hn _ h)) (mul_nonneg hu''.le (hweak g h))
  · intro g h hp
    rw [sliding _ _ _ _ _ _ h]
    exact add_pos_of_pos_of_nonneg (mul_pos h0 hp) (mul_nonneg hu''.le (hweak g h))
  · rw [sliding _ _ _ _ _ _ hf]
    exact add_pos_of_nonneg_of_pos (mul_nonneg h0.le (hn _ hf)) (mul_pos hu'' hg)

theorem connected {k : ℕ} (hkm : k ≤ m) (P : (Fin k → Fin m) → Prop)
    (step : ∀ a b : Fin m, a.val ≤ b.val+1 → b.val ≤ a.val+1 →
      ∀ f : Fin k → Fin m, StrictMono f → P (fun i => if f i = a then b else f i) → P f)
    (f : Fin k → Fin m) (hf : StrictMono f) : P f ↔ P (Fin.castLE hkm) := by
  classical
  by_cases h : ∀ i, (f i).val = i.val
  · rw [show f = Fin.castLE hkm from funext fun i => Fin.ext (h i)]
  let S := Finset.univ.filter (fun i => (f i).val ≠ i.val)
  have hs : S.Nonempty := by
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let j := S.min' hs
  have hj : (f j).val ≠ j.val := (Finset.mem_filter.mp (S.min'_mem hs)).2
  have before (i) (hi : i < j) : (f i).val = i.val := by
    by_contra hh
    exact (not_le.mpr hi) (S.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))
  have hj' : j.val < (f j).val := by
    by_cases h0 : j.val = 0
    · omega
    let i : Fin k := ⟨j.val-1, by omega⟩
    have hi : i < j := by change j.val-1 < j.val; omega
    have hi' := before i hi
    have := hf hi
    change (f i).val = j.val-1 at hi'
    omega
  let b : Fin m := ⟨(f j).val-1, by omega⟩
  have hb : b.val+1 = (f j).val := by dsimp [b]; omega
  let g : Fin k → Fin m := fun i => if i = j then b else f i
  have hg : StrictMono g := by
    intro i l hil
    have hil' := hf hil
    dsimp only [g]
    split_ifs with h1 h2
    · omega
    · subst i; omega
    · subst l
      have := before i hil
      omega
    · exact hil'
  have red : (∑ i, (g i).val) < ∑ i, (f i).val := by
    apply Finset.sum_lt_sum
    · intro i _
      dsimp only [g]
      split_ifs <;> first | subst i; omega | exact le_rfl
    · exact ⟨j, Finset.mem_univ _, by simp [g]; omega⟩
  have fwd : (fun i => if f i = f j then b else f i) = g := by
    funext i
    simp only [hf.injective.eq_iff, g]
  have rev : (fun i => if g i = b then f j else g i) = f := by
    have hgj : g j = b := by simp [g]
    funext i
    simp only [← hgj, hg.injective.eq_iff]
    by_cases hij : i = j <;> simp [g,hij]
  refine Iff.trans ⟨fun hp => step b (f j) (by omega) (by omega) g hg (rev.symm ▸ hp),
    fun hp => step (f j) b (by omega) (by omega) f hf (fwd.symm ▸ hp)⟩ ?_
  exact connected hkm P step g hg
termination_by ∑ i, (f i).val
decreasing_by exact red

end OrderedSmoothing

open OrderedSmoothing

/-- Repeat points of an order-type homogeneous sequence of length at least d+1 according to any monotone surjection. Each copy may be perturbed within any prescribed open neighborhood to make the resulting sequence order-type homogeneous. -/
theorem order_type_homogeneous_smoothing {d n m : ℕ} (hdn : d+1 ≤ n)
    (p : Fin n → Fin d → ℝ) (hp : is_order_type_homogeneous d n p)
    (π : Fin m → Fin n) (hπ : Monotone π) (hsur : Function.Surjective π)
    (U : Fin m → Set (Fin d → ℝ)) (ho : ∀ j, IsOpen (U j))
    (hmem : ∀ j, p (π j) ∈ U j) :
    ∃ q : Fin m → Fin d → ℝ, is_order_type_homogeneous d m q ∧ ∀ j, q j ∈ U j := by
  classical
  have hor : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ f, StrictMono f → 0 < minor s p f := by
    rcases hp with hp|hp
    · refine ⟨1, .inl rfl, fun f hf => ?_⟩
      rw [minor,one_mul]
      exact hp (OrderEmbedding.ofStrictMono f hf)
    · refine ⟨-1, .inr rfl, fun f hf => ?_⟩
      rw [minor,neg_one_mul,neg_pos]
      exact hp (OrderEmbedding.ofStrictMono f hf)
  obtain ⟨s, hs, hpos⟩ := hor
  let W (q : Fin m → Fin d → ℝ) := (∀ i, q i ∈ U i) ∧ ∀ f, StrictMono f → 0 ≤ minor s q f
  let supp (q : Fin m → Fin d → ℝ) := { f | StrictMono f ∧ 0 < minor s q f }
  let A := { T | ∃ q, W q ∧ supp (p ∘ π) ⊆ supp q ∧ T = supp q }
  have hA : A.Nonempty := by
    refine ⟨supp (p ∘ π), p ∘ π, ⟨hmem,?_⟩, Set.Subset.rfl, rfl⟩
    intro f hf
    exact weak (fun g hg => (hpos g hg).le) (π ∘ f) (hπ.comp hf.monotone)
  obtain ⟨T, ⟨q, ⟨hq,hn⟩, hinc,rfl⟩,hm⟩ := (Set.toFinite A).exists_maximal hA
  have hmax : ∀ z : Fin m → Fin d → ℝ, (∀ i, z i ∈ U i) →
      (∀ f, StrictMono f → 0 ≤ minor s z f) →
      (∀ f, StrictMono f → 0 < minor s q f → 0 < minor s z f) →
      ∀ f, StrictMono f → 0 < minor s z f → 0 < minor s q f := by
    intro z hz hz' hh f hf hv
    have hsub : supp q ⊆ supp z := fun g hg => ⟨hg.1, hh g hg.1 hg.2⟩
    have ht : supp z ⊆ supp q := hm ⟨z,⟨hz,hz'⟩,hinc.trans hsub,rfl⟩ hsub
    exact (ht (show f ∈ supp z from ⟨hf,hv⟩)).2
  obtain ⟨σ,hσ⟩ := hsur.hasRightInverse
  have hσ' : StrictMono σ := by
    intro i j hij
    by_contra! h
    have := hπ h
    rw [hσ i,hσ j] at this
    exact hij.not_ge this
  have hdm : d+1 ≤ m := hdn.trans (by
    simpa using Fintype.card_le_of_injective _ hσ'.injective)
  let f₀ := σ ∘ Fin.castLE hdn
  have hf₀ : StrictMono f₀ := hσ'.comp (Fin.strictMono_castLE hdn)
  have he : π ∘ f₀ = Fin.castLE hdn := funext fun i => hσ _
  have base : 0 < minor s q f₀ := by
    have hx : 0 < minor s p (π ∘ f₀) := by rw [he]; exact hpos _ (Fin.strictMono_castLE hdn)
    exact (hinc (show f₀ ∈ supp (p ∘ π) from ⟨hf₀,hx⟩)).2
  have hc := connected hdm (fun f => 0 < minor s q f) (propagate ho hq hn hmax)
  have hall (f : Fin (d+1) ↪o Fin m) : 0 < minor s q f :=
    (hc f f.strictMono).mpr ((hc f₀ hf₀).mp base)
  refine ⟨q, ?_, hq⟩
  rcases hs with rfl|rfl
  · left
    intro f
    have hv := hall f
    rw [minor, one_mul] at hv
    exact hv
  · right
    intro f
    have hv := hall f
    rw [minor, neg_one_mul, neg_pos] at hv
    exact hv
