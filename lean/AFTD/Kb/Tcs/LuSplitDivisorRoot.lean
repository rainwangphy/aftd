import AFTD.Prelude
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuLayerGrowth

/-!
# lu_split_divisor_root

Topic: graphs   Node: 7dae49751120

Provenance: helper lemma. Helper for OP-3475, Conjecture 1 of arXiv:2612.15984. Prescribing two leading windows in the split prime construction.

If each monic prime divisor of a monic D has two distinct reduced solutions of H(n,K) modulo it with K nonzero, then D admits a reduced solution too. For two distinct roots Y,Z mod p, the derivative X^(n%2)(X^(n/2)−2Y) equals X^(n%2)(Z−Y) mod p, a unit. Correct one power at a time and combine coprime factors with LUPoly.rho_mul.
-/

set_option maxHeartbeats 1200000
open LUCount

open Polynomial LUPoly in
theorem lu_split_divisor_root {F : Type} [Field F] [Finite F] {K : F} {n : ℕ}
    (hk : K ≠ 0) {D : F[X]} (hd : D.Monic)
    (split : ∀ p : F[X], p.Monic → Irreducible p → p ∣ D → 2 ≤ (solutions n K p).card) :
    (solutions n K D).Nonempty := by
  classical
  induction D using WellFounded.induction (measure (natDegree (R:=F))).wf with
  | h D ih =>
  by_cases hx : IsUnit D
  · rw [hd.eq_one_of_isUnit hx]
    exact ⟨0,(mem_sol one_ne_zero).mpr ⟨by simp,one_dvd _⟩⟩
  obtain ⟨p,pm,pi,E,rfl⟩ := exists_monic_irreducible_factor D hx
  have em := pm.of_mul_monic_left hd
  have lt : E.natDegree < (p*E).natDegree := by
    rw [natDegree_mul pm.ne_zero em.ne_zero]
    have := pi.natDegree_pos
    omega
  obtain ⟨Y,hY⟩ := ih E lt em (fun q hq hi h => split q hq hi (h.trans (dvd_mul_left _ _)))
  have hy := ((mem_sol em.ne_zero).mp hY).2
  have two := split p pm pi (dvd_mul_right _ _)
  by_cases pe : p ∣ E
  · have py := pe.trans hy
    have ex : ∃ Z ∈ solutions n K p, ¬ p ∣ Z-Y := by
      by_contra! no
      have h : (solutions n K p).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro Z hz U hu
        exact short_eq pm.ne_zero ((mem_sol pm.ne_zero).mp hz).1
          ((mem_sol pm.ne_zero).mp hu).1 (by simpa using dvd_sub (no Z hz) (no U hu))
      omega
    obtain ⟨Z,hz,z⟩ := ex
    have px : ¬ p ∣ X^(n%2) := by
      intro h
      have c : p ∣ C K := (dvd_sub_right
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h Y) (X^(n/2)-Y))).mp py
      exact pi.not_isUnit (isUnit_of_dvd_unit c ((isUnit_iff_ne_zero.mpr hk).map C))
    have eq := dvd_sub ((mem_sol pm.ne_zero).mp hz).2 py
    rw [H_sub] at eq
    have v := (pi.prime.dvd_or_dvd eq).resolve_left
      (fun h => z ((pi.prime.dvd_or_dvd h).resolve_left px))
    let L : F[X] := X^(n%2)*(X^(n/2)-Y-Y)
    have pl : ¬ p ∣ L := by
      intro l
      apply z
      convert dvd_sub ((pi.prime.dvd_or_dvd l).resolve_left px) v using 1
      ring
    obtain ⟨a,b,h⟩ := pi.coprime_iff_not_dvd.mpr pl
    obtain ⟨W,hw⟩ := hy
    obtain ⟨J,hj⟩ := pe
    let U := Y-E*(b*W)
    have pu : p*E ∣ H n K U := by
      refine ⟨a*W-X^(n%2)*J*(b*W)^2,?_⟩
      unfold U
      dsimp [L] at h
      unfold H at hw ⊢
      linear_combination hw - E*W*h - X^(n%2)*E*(b*W)^2*hj
    exact ⟨U%(p*E),(mem_sol hd.ne_zero).mpr ⟨EuclideanDomain.mod_lt _ hd.ne_zero,
      H_dvd pu (dvd_sub_comm.mp (LUPoly.rem _ _))⟩⟩
  obtain ⟨Z,hZ⟩ := Finset.card_pos.mp (show 0 < (solutions n K p).card by omega)
  obtain ⟨U,hu,hv,_⟩ := crt pm.ne_zero em.ne_zero (pi.coprime_iff_not_dvd.mpr pe)
    ((mem_sol pm.ne_zero).mp hZ).2 hy
  exact ⟨U,(mem_sol hd.ne_zero).mpr ⟨hu,hv⟩⟩
