import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerExactPairUnique

/-!
# cycle_power_dyadic_full_class_top_rank_owner

Topic: combinatorics   Node: 10c10ad55667

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer equivalence covers of the cycle power induce. Proved here (RT-1, 2026-12-01); no claim about the open problem itself.

Let D = 2^(k+2), H = 2^(k+1). In a Boolean class model x with exact top-rank coverage (every pair at distance H lies in exactly one class), if the class at q contains offsets b and b + H (b < H) and the left end q + b equals p0 + e with e < H and the class at p0 full, then q = p0.
-/

theorem cycle_power_dyadic_full_class_top_rank_owner (k : ℕ) (x : ℤ → ℕ → Bool)
    (hexact : ∀ i < k+2, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(k+2)-2^i)).toNat) = 1)
    (q p0 : ℤ) (b e : ℕ) (hb : b < 2^(k+1)) (he : e < 2^(k+1))
    (hq0 : x q b = true) (hq1 : x q (b + 2^(k+2) - 2^(k+1)) = true)
    (hfull : ∀ a < 2^(k+2), x p0 a = true) (hv : q + b = p0 + e) : q = p0 := by
  have e2 : (2:ℕ)^(k+2) = 2 * 2^(k+1) := by ring
  have := cycle_power_exact_pair_unique (2^(k+2)) (2^(k+1)) x (hexact (k+1) (by omega)) (q + b) b e hb he
    (by rw [show q + (b:ℤ) - b = q by ring]; exact hq0)
    (by rw [show q + (b:ℤ) - b = q by ring]; exact hq1)
    (by rw [hv, show p0 + (e:ℤ) - e = p0 by ring]; exact hfull _ (by omega))
    (by rw [hv, show p0 + (e:ℤ) - e = p0 by ring]; exact hfull _ (by omega))
  subst this; omega
