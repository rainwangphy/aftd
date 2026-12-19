import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter

/-!
# cycle_power_dyadic_eighth_vertex_rules

Topic: combinatorics   Node: 83ac4bff3018

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper for the first shifted vertex next to a full class in cycle_power_dyadic_full_class_right_no_inner_offset. Uses exact dyadic ownership and ordinary coverage without any vertex count.

Put G = 2^j ≥ 2. In a tight, exactly and fully covered dyadic class model of width 8G use vertices relative to p. A pair v < w of distance less than 8G with w ≥ 8G and w−v < 8G has a root of nonnegative relative index. The parent rules and owner uniqueness at scales G, 2G and 4G hold in vertex coordinates.
-/

theorem cycle_power_dyadic_eighth_vertex_rules (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (G : ℕ) (hG : G = 2^j) (hg : 2 ≤ G) :
    let X := fun r v : ℕ => x (p + (r : ℤ)) (v-r) = true
    (∀ v w, v < w → w < v+8*G → 8*G ≤ w →
      ∃ q, q ≤ v ∧ w < q+8*G ∧ X q v ∧ X q w) ∧
    (∀ q, X q (q+8*G-1)) ∧
    ∀ K, K = G ∨ K = 2*G ∨ K = 4*G →
    (∀ q v w, q ≤ v → v < q+K → w+K = v+8*G → 2*v < 2*q+K → X q w → X q v) ∧
    (∀ q v w, q ≤ v → v < q+K → w+K = v+8*G → 2*q+K ≤ 2*v → X q v → X q w) ∧
    (∀ q t v w, q ≤ v → t ≤ v → v < q+K → v < t+K → w+K = v+8*G →
      X q v → X q w → X t v → X t w → q = t) := by
  have eD : (2:ℕ)^(j+3) = 8*G := by rw [hG]; ring
  have ej : 1 ≤ j := by
    by_contra! h
    have he : j = 0 := by omega
    rw [he] at hG
    norm_num at hG
    omega
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro v w hv hw hd
    obtain ⟨b,hb,h1,h2⟩ := hcover (w-v) (by omega) (by omega) (p+(v:ℤ))
    refine ⟨v-b, by omega, by omega, ?_, ?_⟩
    · rwa [show p + ((v-b : ℕ):ℤ) = p + (v:ℤ) - (b:ℤ) by omega,
        show v-(v-b) = b by omega]
    · rwa [show p + ((v-b : ℕ):ℤ) = p + (v:ℤ) - (b:ℤ) by omega,
        show w-(v-b) = b+(w-v) by omega]
  · intro q
    have ht := hexact 0 (by omega) (p+(q:ℤ))
    simp at ht
    rw [show q+8*G-1-q=2^(j+3)-1 by omega]
    exact ht.2
  · intro K hK
    obtain ⟨i,hi,hi',ei⟩ : ∃ i : ℕ, 1 ≤ i ∧ i < j+3 ∧ K = 2^i := by
      rcases hK with he | he | he
      · exact ⟨j,ej,by omega,he.trans hG⟩
      · exact ⟨j+1,by omega,by omega,by rw [he,hG]; ring⟩
      · exact ⟨j+2,by omega,by omega,by rw [he,hG]; ring⟩
    have ehalf : K = 2*2^(i-1) := by
      rw [ei, ← pow_succ', Nat.sub_add_cancel hi]
    have pr := fun q => cycle_power_dyadic_tight_class_parent (j+3) i hi hi'
      (x (p+(q:ℕ))) (htight _)
    refine ⟨?_,?_,?_⟩
    · intro q v w hq hb hw hl hx
      exact (pr q (v-q) (by omega)).1 (by omega)
        (by rwa [show v-q + 2^(j+3) - 2^i = w-q by omega])
    · intro q v w hq hb hw hl hx
      rw [show w-q = v-q + 2^(j+3) - 2^i by omega]
      exact (pr q (v-q) (by omega)).2 (by omega) hx
    · intro q t v w hq ht hb hc hw h1 h2 h3 h4
      have := rt1h_own (j+3) x hexact i hi' (p+q) (p+t) (v-q) (w-q) (v-t) (w-t)
        (by omega) (by omega) (by omega) (by omega) (by omega) h1 h2 h3 h4
      omega
