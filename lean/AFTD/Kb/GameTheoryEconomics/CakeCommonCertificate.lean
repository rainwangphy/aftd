import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeIntervalCover

/-!
# cake_common_certificate

Topic: fair_division   Node: 2aabc4579e98

Provenance: original. Related work: Original certificate characterization for the general cost curve left open in Grenfell, The first query saving in envy-free cake cutting, https://hexagonmath.org/pdf/2612.03429v1, §§1, 6, 10. Here outputs are finite interval partitions. Follow-up to cake_finite_query_game_criterion.

For natural n and T and real ε, label agents by Fin n, cells by Fin m, and queries by Fin t. There exist t ≤ T queries and m cells with 1 ≤ m ≤ t+1, owners o for the cells, natural weights w (possibly zero), and for every query h an agent who h and natural endpoints lo h < hi h ≤ m. Let W be the sum of w. It satisfies 1 ≤ W ≤ (T+2)! times ((T+2)^2)^(T+2). Every integer b with 0 < b < m occurs as some hi h. Before query h call 0, m and the hi endpoints of strictly earlier queries known. Require lo h known. If hi h is not known, require a cake_interval_cover for row who h using queries strictly before h, with demand the indicator of cells before lo h and real bound W minus the total weight on [lo h,hi h). Finally for all agents i,j require a cake_interval_cover for row i using all t queries, with demand on each cell the indicator of owner j minus the indicator of owner i and real bound ε times W. All intervals here are half-open ranges of natural cell indices. In both tests use cake_interval_cover who lo hi w i r d u, passing the common weights w explicitly. This bounds the unnormalized w-weighted cost of a cover of the integer demand d on Fin m by u in ℝ. The row i lies in Fin n. The natural cutoff r is h.val for the feasibility test and t for the final comparisons. Both endpoint maps go from Fin t to ℕ. Compute the interval sum for the real bound by casting each weight to ℝ.
-/

def cake_common_certificate (n T : ℕ) (ε : ℝ) : Prop := ∃ (t m : ℕ), t ≤ T ∧ 1 ≤ m ∧ m ≤ t+1 ∧
    ∃ (o : Fin m → Fin n) (w : Fin m → ℕ) (who : Fin t → Fin n) (lo hi : Fin t → ℕ),
      let W := ∑ l, w l
      let known := fun (h : Fin t) (b : ℕ) =>
        b = 0 ∨ b = m ∨ ∃ a : Fin t, a < h ∧ hi a = b
      1 ≤ W ∧ W ≤ Nat.factorial (T+2) * ((T+2)^2)^(T+2) ∧
      (∀ b, 0 < b → b < m → ∃ h, hi h = b) ∧
      (∀ h, lo h < hi h ∧ hi h ≤ m ∧ known h (lo h) ∧
        (¬known h (hi h) → cake_interval_cover who lo hi w (who h) h.val
          (fun l => if l.val < lo h then 1 else 0)
          ((W : ℝ) - ∑ l : Fin m, if lo h ≤ l.val ∧ l.val < hi h then (w l : ℝ) else 0))) ∧
      ∀ i j, cake_interval_cover who lo hi w i t
        (fun l => (if o l = j then 1 else 0) - (if o l = i then 1 else 0)) (ε * W)
