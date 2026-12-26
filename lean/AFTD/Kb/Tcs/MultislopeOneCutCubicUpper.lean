import AFTD.Prelude
import AFTD.Kb.Tcs.MultislopeLogGridSchedule
import AFTD.Kb.Tcs.MultislopeOneCutPhaseBound
import AFTD.Kb.Tcs.MultislopeSparsePhaseCount
import AFTD.Kb.Tcs.MultislopeBiddingCubicCertificate
import AFTD.Kb.Tcs.MultislopeOfflineCostPos
import AFTD.Kb.Tcs.MultislopeRandomBound
import AFTD.Kb.Tcs.MultislopeOfflineCost
import AFTD.Kb.Tcs.MultislopeScheduleCost
import AFTD.Kb.Tcs.MultislopeMenu
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# multislope_one_cut_cubic_upper

Topic: online_algorithms   Node: 402ce24f82be

Provenance: helper lemma. Helper for randomized_multislope_ski_rental_cubic_gap (OP-3625), arXiv:2612.13287 §7. The rate was also obtained in Theorem 1.4 of https://research.luminaryoddities.org/LO-2026-0497/v/1 (doi:10.5281/zenodo.25029969). This proof follows the AFTD OP-3377 technique note of 2026-12-14 and its randomized extension.

For each n≥1 and each multislope menu with n upgrades, a finite schedule mixture achieves ratio exp(1)−10^(−7)/n^(2/3) simultaneously for all positive horizons.
-/

namespace SkiMixture
open Finset

lemma realize {n : ℕ} {b l : ℕ → ℝ} {R : ℝ} {α : Type} [Fintype α]
    (W : α → ℝ) (t : α → ℕ → ℝ) (hw : ∀ i, 0 ≤ W i)
    (hpos : 0 < ∑ i, W i)
    (hc : ∀ T : ℝ, 0 < T → (∑ i, W i * multislope_schedule_cost n b l (t i) T) ≤
      (∑ i, W i) * R * multislope_offline_cost n b l T) :
    multislope_random_bound n b l R := by
  let f := (Fintype.equivFin α).symm
  let Z := ∑ i, W i
  refine ⟨_, fun i => W (f i) / Z, fun i => t (f i), fun _ => div_nonneg (hw _) hpos.le, ?_, ?_⟩
  · rw [← sum_div, Equiv.sum_comp f W]
    exact div_self hpos.ne'
  intro T hT
  simp only [div_mul_eq_mul_div, ← sum_div]
  rw [Equiv.sum_comp f (fun j => W j * multislope_schedule_cost n b l (t j) T)]
  exact (div_le_iff₀ hpos).mpr (by linarith only [hc T hT])

lemma combine {M n : ℕ} (hM : 0 < M) {b l : ℕ → ℝ} {R : ℝ} (S : Finset ℤ)
    (t : Fin M → ℕ → ℝ) (v : S → Fin M → ℕ → ℝ)
    (h : ∀ T : ℝ, 0 < T →
      ((S.card:ℝ)+1) * (∑ i, multislope_schedule_cost n b l (t i) T) +
        (∑ s : S, ∑ i, multislope_schedule_cost n b l (v s i) T) ≤
        (2*(S.card:ℝ)+1) * M * R * multislope_offline_cost n b l T) :
    multislope_random_bound n b l R := by
  let w : Option S → ℝ := fun o => o.elim ((S.card:ℝ)+1) (fun _ => 1)
  let u : Option S → Fin M → ℕ → ℝ := fun o => o.elim t v
  have val : (∑ a : Option S × Fin M, w a.1) = (2*(S.card:ℝ)+1)*M := by
    rw [Fintype.sum_prod_type, Fintype.sum_option]
    simp [w]
    ring
  refine realize (fun a : Option S × Fin M => w a.1) (fun a => u a.1 a.2) ?_ ?_ ?_
  · rintro ⟨_|s, i⟩ <;> simp [w] ; positivity
  · rw [val]
    positivity
  intro T hT
  rw [val, Fintype.sum_prod_type, Fintype.sum_option]
  simpa [u, w, mul_sum] using h T hT

lemma count {n J : ℕ} {U : ℝ} (hu : 1 ≤ U) (hc : U^3 = n) (hJ : U^2 ≤ J)
    (S : Finset ℤ) (hs : S.card * J ≤ 2*(n+1)) : 2*(S.card:ℝ)+1 ≤ 9*U := by
  have hn : 1 ≤ U^3 := one_le_pow₀ hu
  have h₁ : (S.card:ℝ)*J ≤ 2*((n:ℝ)+1) := by exact_mod_cast hs
  have h₂ := mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg (α := ℝ) S.card)
  have hu' : 0 < U := by linarith
  have h₃ : (S.card:ℝ) ≤ 4*U := by
    apply le_of_mul_le_mul_right _ (show 0 < U^2 by positivity)
    linarith only [h₁,h₂,hc,hn]
  linarith

lemma budget {M : ℕ} {U : ℝ} (hu : 1 ≤ U)
    (hl : 100000000*U^2 ≤ (M:ℝ)) (hh : (M:ℝ) ≤ 200000000*U^2)
    (S : Finset ℤ) (hs : 2*(S.card:ℝ)+1 ≤ 9*U) (j : ℤ) :
    (2*(S.card:ℝ)+1) * (10*(1/(10000*U))^2 + 10/(M:ℝ) + (1/10000000)/U^2) ≤
      ((S.card:ℝ)+1) * (if j ∈ S then 0 else 2500/(M:ℝ)) +
        ∑ s : S, (if j = s.val then (1/(10000*U))/10 else 0) := by
  have hU : 0 < U := by linarith
  have hM : 0 < (M:ℝ) := (show 0 < 100000000*U^2 by positivity).trans_le hl
  have h₀ : 10/(M:ℝ) ≤ 10/(100000000*U^2) := by gcongr
  have h₁ : 10*(1/(10000*U))^2 + 10/(M:ℝ) + (1/10000000)/U^2 ≤
      3/(10000000*U^2) := by
    refine le_trans (add_le_add_left (add_le_add_right h₀ _) _) ?_
    field_simp
    norm_num
  refine le_trans (mul_le_mul_of_nonneg_left h₁ (by positivity)) ?_
  by_cases hj : j ∈ S
  · rw [if_pos hj, mul_zero, zero_add]
    refine le_trans ?_ (single_le_sum
      (f := fun s : S => if j = s.val then (1/(10000*U))/10 else 0)
      (fun s _ => by split <;> positivity) (mem_univ (⟨j,hj⟩ : S)))
    rw [if_pos rfl]
    refine le_trans (mul_le_mul_of_nonneg_right hs (by positivity)) ?_
    field_simp
    nlinarith
  rw [if_neg hj]
  refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg (fun _ _ => by split <;> positivity)))
  have h₂ : 2500/(200000000*U^2) ≤ 2500/(M:ℝ) := by gcongr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (by positivity))
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) S.card]

lemma assemble {S : Finset ℤ} {M : ℕ} {X R E B a : ℝ} (hx : 0 ≤ X)
    (q g : S → ℝ) (h : (2*(S.card:ℝ)+1)*E ≤ ((S.card:ℝ)+1)*B + ∑ s, g s)
    (ha : a ≤ (M:ℝ)*X*(R+E-B)) (hq : ∀ s, q s ≤ (M:ℝ)*X*(R+E-g s)) :
    ((S.card:ℝ)+1)*a + (∑ s, q s) ≤ (2*(S.card:ℝ)+1)*M*R*X := by
  have agg := sum_le_sum (s := univ) (fun s _ => hq s)
  simp only [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_coe,
    nsmul_eq_mul] at agg
  have ha' := mul_le_mul_of_nonneg_left ha (show 0 ≤ (S.card:ℝ)+1 by positivity)
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (M:ℝ)*X by positivity)
  linarith only [agg, ha', h']

end SkiMixture

namespace SkiMixture
open SkiPhase SkiBins Finset Real

lemma saving {x d y : ℝ} (h : max x d ≤ y) :
    max (exp x) (exp d) + (y - max x d)*exp x ≤ exp y := by
  let z := max x d
  have h₀ : max (exp x) (exp d) = exp z := exp_strictMono.monotone.map_max.symm
  rw [h₀]
  have hm := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (le_max_left x d))
    (sub_nonneg.mpr h)
  have hn := mul_le_mul_of_nonneg_right (add_one_le_exp (y-z)) (exp_pos z).le
  rw [← exp_add, sub_add_cancel] at hn
  dsimp only [z] at *
  linarith only [hm, hn]

lemma gain {M : ℕ} (_hM : 0 < M) {x : ℝ} {D : Finset ℝ}
    {p c y : Fin M → ℝ} (hy : ∀ i, x < y i)
    (hc : ∀ i, ∃ d : ℝ, (d ∈ D ∨ d ≤ x) ∧ d ≤ y i ∧
      c i ≤ p i + max (exp x) (exp d) - exp (y i))
    (G : Finset (Fin M))
    (hg : ∀ i ∈ G, ∀ d : ℝ, (d ∈ D ∨ d ≤ x) → d ≤ y i →
      max x d + 10000/(M:ℝ) ≤ y i) :
    (∑ i, c i) + G.card * (10000/(M:ℝ)*exp x) ≤ ∑ i, p i := by
  have h : ∀ i : Fin M, 0 ≤ p i - c i ∧ (i ∈ G → 10000/(M:ℝ)*exp x ≤ p i - c i) := by
    intro i
    obtain ⟨d,hd,hdy,hi⟩ := hc i
    have hmd := max_le (hy i).le hdy
    have hu := saving hmd
    refine ⟨by linarith only [hi,hu,mul_nonneg (sub_nonneg.mpr hmd) (exp_pos x).le], fun hgi => ?_⟩
    have hm := mul_le_mul_of_nonneg_right (hg i hgi d hd hdy) (exp_pos x).le
    linarith only [hi, hu, hm]
  have h₁ : ∑ _ ∈ G, (10000/(M:ℝ)*exp x) ≤ ∑ i, (p i - c i) :=
    le_trans (sum_le_sum (fun i hi => (h i).2 hi))
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (h i).1))
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h₁
  linarith only [h₁]

lemma average {M n : ℕ} {b l : ℕ → ℝ} (hm : multislope_menu n b l)
    {D : Finset ℝ}
    (clock : ∀ f p : ℤ → ℝ, StrictMono f →
      (∀ x : ℝ, ∃ k : ℤ, f k ≤ x ∧ x < f (k+1)) →
      (∀ k, 0 ≤ p k) → (∀ k, p k + exp (f (k+1)) ≤ p (k+1)) →
      ∃ t : ℕ → ℝ, ∀ T : ℝ, 0 < T → ∀ k : ℤ,
      f k ≤ log (multislope_offline_cost n b l T) →
      log (multislope_offline_cost n b l T) < f (k+1) →
      ∃ d : ℝ, (d ∈ D ∨ d ≤ log (multislope_offline_cost n b l T)) ∧
        d ≤ f (k+1) ∧ multislope_schedule_cost n b l t T ≤
          p k + max (multislope_offline_cost n b l T) (exp d))
    (hM : 0 < M) (s δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1/100)
    (B : ℝ → ℝ)
    (bonus : ∀ (x : ℝ) (k : Fin M → ℤ),
      (∀ i, grid M s δ i (k i) ≤ x ∧ x < grid M s δ i (k i+1)) →
      ∃ G : Finset (Fin M), (M:ℝ) * B x ≤ G.card * (10000/(M:ℝ)) ∧
        ∀ i ∈ G, ∀ d : ℝ, (d ∈ D ∨ d ≤ x) → d ≤ grid M s δ i (k i+1) →
        max x d + 10000/(M:ℝ) ≤ grid M s δ i (k i+1)) :
    ∃ t : Fin M → ℕ → ℝ, ∀ T : ℝ, 0 < T →
      let X := multislope_offline_cost n b l T
      (∑ i, multislope_schedule_cost n b l (t i) T) ≤ (M:ℝ)*X*
        (exp 1 + 10*δ^2 + 10/M - (if s ≤ log X ∧ log X < s+1 then δ/10 else 0) - B (log X)) := by
  obtain ⟨p, hmon, hc, hp, hs, ha⟩ := phase hM s δ h₀ h₁
  choose t ht using fun i => clock _ _ (hmon i) (hc i) (hp i) (hs i)
  refine ⟨t, ?_⟩
  intro T hT X
  have hX : 0 < X := multislope_offline_cost_pos _ _ _ hm _ hT
  choose k hk using fun i => hc i (log X)
  obtain ⟨G,hg,hgood⟩ := bonus _ _ hk
  have hcost (i : Fin M) : ∃ d : ℝ, (d ∈ D ∨ d ≤ log X) ∧ d ≤ grid M s δ i (k i+1) ∧
      multislope_schedule_cost n b l (t i) T ≤ p i (k i+1) + max (exp (log X)) (exp d) -
        exp (grid M s δ i (k i+1)) := by
    obtain ⟨d,hd,hd',hu⟩ := ht i T hT (k i) (hk i).1 (hk i).2
    refine ⟨d,hd,hd',?_⟩
    rw [exp_log hX]
    change _ ≤ p i (k i) + max X (exp d) at hu
    linarith only [hs i (k i),hu]
  have hsave := SkiMixture.gain hM (fun i => (hk i).2) hcost G hgood
  have hphase := ha (log X) k hk
  rw [exp_log hX] at hsave hphase
  linarith only [hsave, hphase, mul_le_mul_of_nonneg_right hg hX.le]

end SkiMixture

theorem multislope_one_cut_cubic_upper {n : ℕ} (hn : 1 ≤ n) {b l : ℕ → ℝ}
    (hm : multislope_menu n b l) :
    multislope_random_bound n b l (Real.exp 1 - (1/10000000) / (n:ℝ) ^ ((2:ℝ)/3)) := by
  open SkiMixture SkiBins Finset Real in
    obtain ⟨D,hD,clock⟩ := SkiClock.schedule hn hm
    obtain ⟨U,hu,hc,hpow⟩ := SkiDual.root_grid hn
    have hU : 0 < U := by linarith
    let J := ⌈U^2⌉₊
    have hj : U^2 ≤ (J:ℝ) := Nat.le_ceil _
    have hj' : (J:ℝ) ≤ 2*U^2 := by
      have : (J:ℝ) < U^2 + 1 := Nat.ceil_lt_add_one (by positivity)
      nlinarith
    have hJ : 0 < J := Nat.cast_pos (α := ℝ) |>.mp ((sq_pos_of_pos hU).trans_le hj)
    let M := 100000000 * J
    have hM : 0 < M := by unfold M; positivity
    have hl : 100000000*U^2 ≤ (M:ℝ) := by unfold M; push_cast; gcongr
    have hh : (M:ℝ) ≤ 200000000*U^2 := by unfold M; push_cast; linarith only [hj']
    obtain ⟨S, hS, hsp⟩ := SkiBins.cover D J hJ
    have hs := SkiMixture.count hu hc hj S (hS.trans (Nat.mul_le_mul_left _ hD))
    let δ := 1/(10000*U)
    have hd : 0 ≤ δ := by unfold δ; positivity
    have hd' : δ ≤ 1/100 := by unfold δ; gcongr; linarith
    let B := fun x : ℝ => if ⌊x⌋ ∈ S then 0 else 2500/(M:ℝ)
    obtain ⟨t, ht⟩ := average hm clock hM 0 0 le_rfl (by norm_num) B (by
      intro x k hk
      by_cases hx : ⌊x⌋ ∈ S
      · refine ⟨∅, by simp [B,hx], by simp⟩
      obtain ⟨G,hg,hgood⟩ := survivors hJ (rfl : M = 100000000*J) D x (hsp _ hx) k hk
      refine ⟨G,?_,hgood⟩
      have hg' : (M:ℝ) ≤ 4*G.card := by exact_mod_cast hg
      simp only [B, if_neg hx]
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity))
    choose v hv using fun s : S => average hm clock hM (s.val : ℝ) δ hd hd' (fun _ => 0)
      (fun x k hk => ⟨∅, by simp, by simp⟩)
    rw [← hpow]
    apply combine hM S t v
    intro T hT
    let X := multislope_offline_cost n b l T
    let x := log X
    let E := 10*δ^2 + 10/(M:ℝ) + (1/10000000)/U^2
    let R := exp 1 - (1/10000000)/U^2
    let g := fun s : S => if ⌊x⌋ = s.val then δ/10 else 0
    have he : R+E = exp 1 + 10*δ^2 + 10/(M:ℝ) := by unfold R E; ring
    refine assemble (S := S) (M := M) (X := X) (R := R) (E := E) (B := B x)
      (multislope_offline_cost_pos _ _ _ hm _ hT).le
      (fun s => ∑ i, multislope_schedule_cost n b l (v s i) T) g (budget hu hl hh S hs ⌊x⌋) ?_ ?_
    · rw [he]
      have h := ht T hT
      simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_div, ite_self, sub_zero] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _)
        (multislope_offline_cost_pos _ _ _ hm _ hT).le))
      change exp 1 + 10/(M:ℝ) - B x ≤ exp 1 + 10*δ^2 + 10/(M:ℝ) - B x
      linarith [sq_nonneg δ]
    intro s
    rw [he]
    have h := hv s T hT
    change _ ≤ (M:ℝ)*X*(exp 1 + 10*δ^2 + 10/(M:ℝ) -
      (if (s.val:ℝ) ≤ x ∧ x < (s.val:ℝ)+1 then δ/10 else 0) - 0) at h
    simp only [sub_zero, ← Int.floor_eq_iff] at h
    exact h
