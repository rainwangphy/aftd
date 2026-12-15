import AFTD.Prelude

/-!
# op3583_dim24_shift3

Topic: combinatorics   Node: beac95c6c249

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

The degree 8 polynomial obtained after 3 shifts of the order eleven angular polynomial in dimension 24, with a positive factor removed, is nonnegative on [−1,1].
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem op3583_dim24_shift3 (u : ℝ) (hu : |u| ≤ 1) :
    0 ≤ 1425 + 5376*u + 49816*u^2 - 87552*u^3 - 1098480*u^4 - 382464*u^5 + 8678592*u^6 + 12180480*u^7 + 8732672*u^8 := by
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  have hv : 0 ≤ 1425 + 5376*u + 49816*u^2 - 87552*u^3 - 1098480*u^4 - 382464*u^5 + 8678592*u^6 + 12180480*u^7 + 8732672*u^8 := by
    rcases le_total u 0 with hL4|hR4
    · rcases le_total u (-1/2) with hL6|hR6
      · have h₁ : 0 ≤ u-(-1) := by linarith
        have h₂ : 0 ≤ (-1/2)-u := by linarith
        rw [show 1425 + 5376*u + 49816*u^2 - 87552*u^3 - 1098480*u^4 - 382464*u^5 + 8678592*u^6 + 12180480*u^7 + 8732672*u^8 = 1189935360*((-1/2)-u)^8 + 5097738240*(u-(-1))*((-1/2)-u)^7 + 9818767872*(u-(-1))^2*((-1/2)-u)^6 + 10950790144*(u-(-1))^3*((-1/2)-u)^5 + 7653203200*(u-(-1))^4*((-1/2)-u)^4 + 3410262016*(u-(-1))^5*((-1/2)-u)^3 + 943983360*(u-(-1))^6*((-1/2)-u)^2 + 148603392*(u-(-1))^7*((-1/2)-u) + 10236672*(u-(-1))^8 by ring]
        positivity
      · have h₁ : 0 ≤ u-(-1/2) := by linarith
        have h₂ : 0 ≤ 0-u := by linarith
        rw [show 1425 + 5376*u + 49816*u^2 - 87552*u^3 - 1098480*u^4 - 382464*u^5 + 8678592*u^6 + 12180480*u^7 + 8732672*u^8 = 10236672*(0-u)^8 + 15183360*(u-(-1/2))*(0-u)^7 + 10043136*(u-(-1/2))^2*(0-u)^6 + 20882432*(u-(-1/2))^3*(0-u)^5 + 45707520*(u-(-1/2))^4*(0-u)^4 + 27909120*(u-(-1/2))^5*(0-u)^3 + 8585728*(u-(-1/2))^6*(0-u)^2 + 2230272*(u-(-1/2))^7*(0-u) + 364800*(u-(-1/2))^8 by ring]
        positivity
    · rcases le_total u (1/2) with hL6|hR6
      · rcases le_total u (1/4) with hL8|hR8
        · have h₁ : 0 ≤ u-0 := by linarith
          have h₂ : 0 ≤ (1/4)-u := by linarith
          rw [show 1425 + 5376*u + 49816*u^2 - 87552*u^3 - 1098480*u^4 - 382464*u^5 + 8678592*u^6 + 12180480*u^7 + 8732672*u^8 = 93388800*((1/4)-u)^8 + 835190784*(u-0)*((1/4)-u)^7 + 3435495424*(u-0)^2*((1/4)-u)^6 + 8214085632*(u-0)^3*((1/4)-u)^5 + 11951247360*(u-0)^4*((1/4)-u)^4 + 10347659264*(u-0)^5*((1/4)-u)^3 + 5006896128*(u-0)^6*((1/4)-u)^2 + 1267845120*(u-0)^7*((1/4)-u) + 186485760*(u-0)^8 by ring]
          positivity
        · have h₁ : 0 ≤ u-(1/4) := by linarith
          have h₂ : 0 ≤ (1/2)-u := by linarith
          rw [show 1425 + 5376*u + 49816*u^2 - 87552*u^3 - 1098480*u^4 - 382464*u^5 + 8678592*u^6 + 12180480*u^7 + 8732672*u^8 = 186485760*((1/2)-u)^8 + 1715927040*(u-(1/4))*((1/2)-u)^7 + 8143469568*(u-(1/4))^2*((1/2)-u)^6 + 26781724672*(u-(1/4))^3*((1/2)-u)^5 + 62755840000*(u-(1/4))^4*((1/2)-u)^4 + 98782117888*(u-(1/4))^5*((1/2)-u)^3 + 97013809152*(u-(1/4))^6*((1/2)-u)^2 + 53255798784*(u-(1/4))^7*((1/2)-u) + 12444696576*(u-(1/4))^8 by ring]
          positivity
      · have h₁ : 0 ≤ u-(1/2) := by linarith
        have h₂ : 0 ≤ 1-u := by linarith
        rw [show 1425 + 5376*u + 49816*u^2 - 87552*u^3 - 1098480*u^4 - 382464*u^5 + 8678592*u^6 + 12180480*u^7 + 8732672*u^8 = 48612096*(1-u)^8 + 750629376*(u-(1/2))*(1-u)^7 + 5028809472*(u-(1/2))^2*(1-u)^6 + 19064166400*(u-(1/2))^3*(1-u)^5 + 44709633280*(u-(1/2))^4*(1-u)^4 + 66429144064*(u-(1/2))^5*(1-u)^3 + 61090988544*(u-(1/2))^6*(1-u)^2 + 31813816320*(u-(1/2))^7*(1-u) + 7188445440*(u-(1/2))^8 by ring]
        positivity
  exact hv
