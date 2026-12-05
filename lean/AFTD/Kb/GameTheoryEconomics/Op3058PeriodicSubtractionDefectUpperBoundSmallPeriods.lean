import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NatSubtractionPPositions
import AFTD.Kb.GameTheoryEconomics.NatSubtractionDiff
import AFTD.Kb.GameTheoryEconomics.NatSubtractionGameFamily
import AFTD.Kb.GameTheoryEconomics.NatSubtractionDefect

/-!
# op_3058_periodic_subtraction_defect_upper_bound_small_periods

Topic: combinatorial_games   Node: 0c4ff3a3f199

Provenance: formalization of a published result. Source: arXiv:2612.03786

For every period p between 2 and 4 inclusive, any p-periodic P-position set W containing 0 that admits a least move set S has empty defect set (cardinality 0).
-/

open Classical

theorem op_3058_small_step_iff (S : Set ℕ) (x : ℕ) :
    nat_subtraction_p_positions S x ↔
      ∀ s ∈ S, s ≠ 0 → ∀ y : ℕ, x = y + s → ¬ nat_subtraction_p_positions S y := by
  conv_lhs => rw [nat_subtraction_p_positions]

theorem op_3058_small_p_no_move (S : Set ℕ) {x s : ℕ} (hx : nat_subtraction_p_positions S x)
    (hs : s ∈ S) (hs0 : s ≠ 0) (hle : s ≤ x) :
    ¬ nat_subtraction_p_positions S (x - s) := by
  rw [op_3058_small_step_iff] at hx
  exact hx s hs hs0 (x - s) (by omega)

theorem op_3058_small_n_move (S : Set ℕ) {x : ℕ} (hx : ¬ nat_subtraction_p_positions S x) :
    ∃ s ∈ S, s ≠ 0 ∧ s ≤ x ∧ nat_subtraction_p_positions S (x - s) := by
  rw [op_3058_small_step_iff] at hx
  push Not at hx
  obtain ⟨s, hs, hs0, y, hxy, hpy⟩ := hx
  refine ⟨s, hs, hs0, by omega, ?_⟩
  rwa [show x - s = y by omega]

theorem op_3058_small_family_mem (W S : Set ℕ)
    (hS : IsLeast (nat_subtraction_game_family W) S) :
    0 ∉ S ∧ ∀ x, nat_subtraction_p_positions S x ↔ x ∈ W := hS.1

theorem op_3058_small_W_subset_diff (W : Set ℕ) (h0 : 0 ∈ W) :
    W ⊆ nat_subtraction_diff W W := by
  intro x hx
  exact ⟨x, hx, 0, h0, by ring⟩

theorem op_3058_small_S_subset_compl (W S : Set ℕ) (h0 : 0 ∈ W)
    (hS : IsLeast (nat_subtraction_game_family W) S) :
    S ⊆ (nat_subtraction_diff W W)ᶜ := by
  obtain ⟨hS0, hPiff⟩ := op_3058_small_family_mem W S hS
  intro s hs
  rw [Set.mem_compl_iff]
  rintro ⟨a, haW, b, hbW, hab⟩
  have hs0 : s ≠ 0 := fun h => hS0 (h ▸ hs)
  have haP : nat_subtraction_p_positions S a := (hPiff a).2 haW
  have hbP : nat_subtraction_p_positions S b := (hPiff b).2 hbW
  have hle : s ≤ a := by omega
  have h := op_3058_small_p_no_move S haP hs hs0 hle
  rw [show a - s = b by omega] at h
  exact h hbP

theorem op_3058_small_minimal_move (W S : Set ℕ) (h0 : 0 ∈ W)
    (hS : IsLeast (nat_subtraction_game_family W) S) {s : ℕ} (hs : s ∈ S) :
    ∃ x, x ∉ W ∧ s ≤ x ∧ x - s ∈ W ∧ (∀ t ∈ S, t ≠ s → t ≤ x → x - t ∉ W) := by
  obtain ⟨hS0, hPiff⟩ := op_3058_small_family_mem W S hS
  set S' : Set ℕ := S \ {s} with hS'def
  have hS'sub : S' ⊆ S := fun t ht => ht.1
  have hS'0 : 0 ∉ S' := fun h => hS0 h.1
  have hPne : ¬ (∀ z, nat_subtraction_p_positions S' z ↔ z ∈ W) := by
    intro hiff
    have hfam : S' ∈ nat_subtraction_game_family W := ⟨hS'0, hiff⟩
    have hsub : S ⊆ S' := hS.2 hfam
    have hmem : s ∈ S' := hsub hs
    exact hmem.2 (by simp)
  have hA : ∃ z, nat_subtraction_p_positions S' z ∧ z ∉ W := by
    by_contra hcon
    push Not at hcon
    apply hPne
    intro z
    constructor
    · intro hz; exact hcon z hz
    · intro hzW
      by_contra hzP
      obtain ⟨t, ht, ht0, htle, hztP⟩ := op_3058_small_n_move S' hzP
      have hztW : z - t ∉ W := by
        have hp : nat_subtraction_p_positions S z := (hPiff z).2 hzW
        have hnp := op_3058_small_p_no_move S hp (hS'sub ht) ht0 htle
        exact fun hc => hnp ((hPiff (z - t)).2 hc)
      exact hztW (hcon (z - t) hztP)
  set A : Set ℕ := {z | nat_subtraction_p_positions S' z ∧ z ∉ W} with hAdef
  have hAne : ∃ z, z ∈ A := by
    obtain ⟨z, hz1, hz2⟩ := hA; exact ⟨z, hz1, hz2⟩
  set zmin := Nat.find hAne with hzmin_def
  have hzminA : zmin ∈ A := Nat.find_spec hAne
  have hzminP : nat_subtraction_p_positions S' zmin := hzminA.1
  have hzminW : zmin ∉ W := hzminA.2
  have hzmin_min : ∀ y < zmin, y ∉ A := fun y hy => Nat.find_min hAne hy
  have hzN : ¬ nat_subtraction_p_positions S zmin := fun h => hzminW ((hPiff zmin).1 h)
  obtain ⟨t, ht, ht0, htle, hztP⟩ := op_3058_small_n_move S hzN
  have hztW : zmin - t ∈ W := (hPiff (zmin - t)).1 hztP
  have ht_eq : t = s := by
    by_contra hts
    have ht' : t ∈ S' := ⟨ht, hts⟩
    have hzt_notP' : ¬ nat_subtraction_p_positions S' (zmin - t) :=
      op_3058_small_p_no_move S' hzminP ht' ht0 htle
    obtain ⟨t', ht', ht0', ht'le, hzt'tP'⟩ := op_3058_small_n_move S' hzt_notP'
    have hztW' : nat_subtraction_p_positions S (zmin - t) := (hPiff _).2 hztW
    have hzt't_notW : (zmin - t) - t' ∉ W := by
      have hnp := op_3058_small_p_no_move S hztW' ht'.1 ht0' ht'le
      exact fun hc => hnp ((hPiff _).2 hc)
    have hmem : (zmin - t) - t' ∈ A := ⟨hzt'tP', hzt't_notW⟩
    have hlt : (zmin - t) - t' < zmin := by omega
    exact hzmin_min _ hlt hmem
  refine ⟨zmin, hzminW, by omega, ?_, ?_⟩
  · rw [← ht_eq]; exact hztW
  · intro u hu hne hle
    have hu0 : u ≠ 0 := fun h => hS0 (h ▸ hu)
    by_contra hc
    have hu' : u ∈ S' := ⟨hu, hne⟩
    have hzuW : nat_subtraction_p_positions S (zmin - u) := (hPiff _).2 hc
    have hzu_notP' : ¬ nat_subtraction_p_positions S' (zmin - u) :=
      op_3058_small_p_no_move S' hzminP hu' hu0 hle
    obtain ⟨u', hu', hu0', hu'le, hzuu'P'⟩ := op_3058_small_n_move S' hzu_notP'
    have hzuu'_notW : (zmin - u) - u' ∉ W := by
      have hnp := op_3058_small_p_no_move S hzuW hu'.1 hu0' hu'le
      exact fun hc' => hnp ((hPiff _).2 hc')
    have hmem : (zmin - u) - u' ∈ A := ⟨hzuu'P', hzuu'_notW⟩
    have hlt : (zmin - u) - u' < zmin := by omega
    exact hzmin_min _ hlt hmem

theorem op_3058_small_defect_iff (W S : Set ℕ) (w : ℕ) :
    w ∈ nat_subtraction_defect W S ↔
      0 < w ∧ w ∈ W ∧ ∃ s ∈ S, ∃ m ∉ nat_subtraction_diff W W, s = w + m := by
  rw [show nat_subtraction_defect W S = {w | w ∈ nat_subtraction_diff S (nat_subtraction_diff W W)ᶜ ∩ W ∧ 0 < w} from rfl]
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
  rw [show ∀ x, x ∈ nat_subtraction_diff S (nat_subtraction_diff W W)ᶜ ↔
      ∃ s ∈ S, ∃ m ∉ nat_subtraction_diff W W, s = x + m from fun x => Iff.rfl]
  constructor
  · rintro ⟨⟨⟨s, hs, m, hm, hsm⟩, hw⟩, hpos⟩
    exact ⟨hpos, hw, s, hs, m, hm, hsm⟩
  · rintro ⟨hpos, hw, s, hs, m, hm, hsm⟩
    exact ⟨⟨⟨s, hs, m, hm, hsm⟩, hw⟩, hpos⟩

theorem op_3058_small_rho_exists (W : Set ℕ) (h0 : 0 ∈ W) (hne : W ≠ Set.univ) :
    ∃ ρ, 0 < ρ ∧ ρ ∉ W ∧ (∀ y, 0 < y → y ∉ W → ρ ≤ y) := by
  have hex : ∃ y, 0 < y ∧ y ∉ W := by
    by_contra h
    push Not at h
    apply hne
    ext x
    constructor
    · intro _; exact Set.mem_univ x
    · intro _
      by_contra hx
      rcases Nat.eq_zero_or_pos x with hx0 | hxpos
      · rw [hx0] at hx; exact hx h0
      · exact absurd (h x hxpos) hx
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro y hy hyW
  exact Nat.find_min' hex ⟨hy, hyW⟩

theorem op_3058_small_rho_lt_period (W : Set ℕ) (p : ℕ) (hp : 0 < p) (h0 : 0 ∈ W)
    (hne : W ≠ Set.univ) (hper : Function.Periodic (fun x => x ∈ W) p)
    {ρ : ℕ} (hρ : ∀ y, 0 < y → y ∉ W → ρ ≤ y) : ρ < p := by
  obtain ⟨y, hyW⟩ : ∃ y, y ∉ W := by
    by_contra h; push Not at h; exact hne (by ext x; exact ⟨fun _ => trivial, fun _ => h x⟩)
  have hmod : y % p ∈ W ↔ y ∈ W := Iff.of_eq (hper.map_mod_nat y)
  have hyr : y % p ∉ W := fun h => hyW (hmod.mp h)
  have hyrlt : y % p < p := Nat.mod_lt _ hp
  have hyr0 : y % p ≠ 0 := by intro h; rw [h] at hyr; exact hyr h0
  have := hρ (y % p) (Nat.pos_of_ne_zero hyr0) hyr
  omega

theorem op_3058_small_moves_ge_rho (W S : Set ℕ) (h0 : 0 ∈ W)
    (hS : IsLeast (nat_subtraction_game_family W) S)
    {ρ : ℕ} (hρ : ∀ y, 0 < y → y ∉ W → ρ ≤ y) :
    ∀ s ∈ S, ρ ≤ s := by
  obtain ⟨hS0, hPiff⟩ := op_3058_small_family_mem W S hS
  intro s hs
  have hsC : s ∉ W := by
    intro hw
    have h1 : s ∈ (nat_subtraction_diff W W)ᶜ := op_3058_small_S_subset_compl W S h0 hS hs
    exact h1 (op_3058_small_W_subset_diff W h0 hw)
  rcases Nat.eq_zero_or_pos s with h | h
  · exact absurd (h ▸ hs) hS0
  · exact hρ s h hsC

theorem op_3058_small_rho_mem_S (W S : Set ℕ) (h0 : 0 ∈ W)
    (hS : IsLeast (nat_subtraction_game_family W) S)
    {ρ : ℕ} (hρpos : 0 < ρ) (hρnotW : ρ ∉ W)
    (hge : ∀ s ∈ S, ρ ≤ s) : ρ ∈ S := by
  obtain ⟨hS0, hPiff⟩ := op_3058_small_family_mem W S hS
  have hρN : ¬ nat_subtraction_p_positions S ρ := fun hp => hρnotW ((hPiff ρ).1 hp)
  obtain ⟨t, ht, ht0, htle, htP⟩ := op_3058_small_n_move S hρN
  have hge' := hge t ht
  have hts : t = ρ := by omega
  rwa [hts] at ht

theorem op_3058_small_defect_move_ne_rho (W S : Set ℕ) (h0 : 0 ∈ W)
    (hS : IsLeast (nat_subtraction_game_family W) S)
    {ρ w s m : ℕ} (hρpos : 0 < ρ) (hsmall : ∀ y, 0 < y → y < ρ → y ∈ W)
    (hwpos : 0 < w) (hsS : s ∈ S) (hmD : m ∉ nat_subtraction_diff W W)
    (hsw : s = w + m) : s ≠ ρ := by
  intro hsr
  have h0D : (0:ℕ) ∈ nat_subtraction_diff W W := op_3058_small_W_subset_diff W h0 h0
  have hm0 : m ≠ 0 := fun h => hmD (h ▸ h0D)
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
  have hw : w = ρ - m := by omega
  have hlt : w < ρ := by omega
  have hmW : m ∈ W := hsmall m hmpos (by omega)
  exact hmD (op_3058_small_W_subset_diff W h0 hmW)

/-- Zero defect for periods 2, 3, and 4. -/
theorem op_3058_periodic_subtraction_defect_upper_bound_small_periods (p : ℕ) (hp2 : 2 ≤ p) (hp4 : p ≤ 4)
    (W : Set ℕ) (h0 : 0 ∈ W) (hper : Function.Periodic (fun x => x ∈ W) p)
    (S : Set ℕ) (hS : IsLeast (nat_subtraction_game_family W) S) :
    Set.ncard (nat_subtraction_defect W S) = 0 := by
  have hempty : nat_subtraction_defect W S = ∅ := by
    ext w
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hwdef
    rw [op_3058_small_defect_iff] at hwdef
    obtain ⟨hwpos, hwW, s, hsS, m, hmD, hsw⟩ := hwdef
    obtain ⟨hS0, hPiff⟩ := op_3058_small_family_mem W S hS
    have hWD := op_3058_small_W_subset_diff W h0
    have hSC := op_3058_small_S_subset_compl W S h0 hS
    have h0D : (0:ℕ) ∈ nat_subtraction_diff W W := hWD h0
    have hm0 : m ≠ 0 := fun h => hmD (h ▸ h0D)
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    by_cases hWuniv : W = Set.univ
    · have hsu : s ∈ W := by rw [hWuniv]; exact Set.mem_univ s
      exact (hSC hsS) ⟨s, hsu, 0, h0, by ring⟩
    · obtain ⟨ρ, hρpos, hρnotW, hρmin⟩ := op_3058_small_rho_exists W h0 hWuniv
      have hρlt : ρ < p := op_3058_small_rho_lt_period W p (by omega) h0 hWuniv hper hρmin
      have hmod : ∀ x, x % p ∈ W ↔ x ∈ W := fun x => Iff.of_eq (hper.map_mod_nat x)
      have hsmall : ∀ y, 0 < y → y < ρ → y ∈ W := by
        intro y hy hyρ
        by_contra hyW
        have := hρmin y hy hyW
        omega
      have hmoves_ge : ∀ s ∈ S, ρ ≤ s := op_3058_small_moves_ge_rho W S h0 hS hρmin
      have hρS : ρ ∈ S := op_3058_small_rho_mem_S W S h0 hS hρpos hρnotW hmoves_ge
      have hs_ne_ρ : s ≠ ρ :=
        op_3058_small_defect_move_ne_rho W S h0 hS hρpos hsmall hwpos hsS hmD hsw
      obtain ⟨z, hznotW, hzge, hzsW, hzother⟩ := op_3058_small_minimal_move W S h0 hS hsS
      have hzmodnot : z % p ∉ W := fun h => hznotW ((hmod z).mp h)
      interval_cases p
      · have hρ1 : ρ = 1 := by omega
        have h1notW : 1 ∉ W := hρ1 ▸ hρnotW
        have h1S : 1 ∈ S := hρ1 ▸ hρS
        have hres2 : ∀ r, r < 2 → (r ∈ W ↔ r = 0) := by
          intro r hr; interval_cases r
          · simp [h0]
          · simp [h1notW]
        have hw2 : w % 2 = 0 := (hres2 _ (Nat.mod_lt w (by norm_num))).mp ((hmod w).mpr hwW)
        have hsge3 : 3 ≤ s := by omega
        have hzge3 : 3 ≤ z := by omega
        have hz1notW : z - 1 ∉ W := hzother 1 h1S (by omega) (by omega)
        have hz1modnot : (z - 1) % 2 ∉ W := fun h => hz1notW ((hmod (z-1)).mp h)
        have hz2 : z % 2 = 1 := by
          have hlt : z % 2 < 2 := Nat.mod_lt z (by norm_num)
          have hne : z % 2 ≠ 0 := fun h => hzmodnot (h ▸ h0)
          omega
        have hz1mod : (z - 1) % 2 = 0 := by omega
        exact hz1modnot (by rw [hz1mod]; exact h0)
      · have hρcases : ρ = 1 ∨ ρ = 2 := by omega
        rcases hρcases with hρ | hρ
        · have h1notW : 1 ∉ W := hρ ▸ hρnotW
          have h1S : 1 ∈ S := hρ ▸ hρS
          have h2notW : 2 ∉ W := by
            intro h2W
            have h3W : 3 ∈ W := by
              have hh : (0 + 3 : ℕ) ∈ W := (Iff.of_eq (hper 0)).mpr h0
              simpa using hh
            exact (hSC h1S) ⟨3, h3W, 2, h2W, by norm_num⟩
          have h2S : 2 ∈ S := by
            have h2N : ¬ nat_subtraction_p_positions S 2 := fun hp => h2notW ((hPiff 2).1 hp)
            obtain ⟨t, ht, ht0, htle, htP⟩ := op_3058_small_n_move S h2N
            have htW : 2 - t ∈ W := (hPiff (2 - t)).1 htP
            have : t = 1 ∨ t = 2 := by omega
            rcases this with h | h
            · rw [h] at htW; norm_num at htW; exact absurd htW h1notW
            · exact h ▸ ht
          have hres3 : ∀ r, r < 3 → (r ∈ W ↔ r = 0) := by
            intro r hr; interval_cases r
            · simp [h0]
            · simp [h1notW]
            · simp [h2notW]
          have hw3 : w % 3 = 0 := (hres3 _ (Nat.mod_lt w (by norm_num))).mp ((hmod w).mpr hwW)
          have hwge3 : 3 ≤ w := Nat.le_of_dvd hwpos (Nat.dvd_of_mod_eq_zero hw3)
          have hsge4 : 4 ≤ s := by omega
          have hzge4 : 4 ≤ z := by omega
          have hz1notW : z - 1 ∉ W := hzother 1 h1S (by omega) (by omega)
          have hz2notW : z - 2 ∉ W := hzother 2 h2S (by omega) (by omega)
          have hz1modnot : (z - 1) % 3 ∉ W := fun h => hz1notW ((hmod (z-1)).mp h)
          have hz2modnot : (z - 2) % 3 ∉ W := fun h => hz2notW ((hmod (z-2)).mp h)
          have hz0 : z % 3 ≠ 0 := fun h => hzmodnot (h ▸ h0)
          have hz1 : (z - 1) % 3 ≠ 0 := fun h => hz1modnot (h ▸ h0)
          have hz2 : (z - 2) % 3 ≠ 0 := fun h => hz2modnot (h ▸ h0)
          have hlt : z % 3 < 3 := Nat.mod_lt z (by norm_num)
          omega
        · have h1W : 1 ∈ W := hsmall 1 (by omega) (by omega)
          have h2S : 2 ∈ S := hρ ▸ hρS
          have h3W : 3 ∈ W := by
            have hh : (0 + 3 : ℕ) ∈ W := (Iff.of_eq (hper 0)).mpr h0
            simpa using hh
          exact (hSC h2S) ⟨3, h3W, 1, h1W, by norm_num⟩
      · have hρcases : ρ = 1 ∨ ρ = 2 ∨ ρ = 3 := by omega
        rcases hρcases with hρ | hρ | hρ
        · have h1notW : 1 ∉ W := hρ ▸ hρnotW
          have h1S : 1 ∈ S := hρ ▸ hρS
          have h3notW : 3 ∉ W := by
            intro h3W
            have h4W : 4 ∈ W := by
              have hh : (0 + 4 : ℕ) ∈ W := (Iff.of_eq (hper 0)).mpr h0
              simpa using hh
            exact (hSC h1S) ⟨4, h4W, 3, h3W, by norm_num⟩
          by_cases h2W : 2 ∈ W
          · have hres4 : ∀ r, r < 4 → (r ∈ W ↔ r = 0 ∨ r = 2) := by
              intro r hr; interval_cases r
              · simp [h0]
              · simp [h1notW]
              · simp [h2W]
              · simp [h3notW]
            have hwlt : w % 4 < 4 := Nat.mod_lt w (by norm_num)
            have hwmodmem : w % 4 ∈ W := (hmod w).mpr hwW
            have hwge2 : 2 ≤ w := by
              rcases (hres4 _ hwlt).mp hwmodmem with h | h <;> omega
            have hsge2 : 2 ≤ s := by omega
            have hzge2 : 2 ≤ z := by omega
            have hz1notW : z - 1 ∉ W := hzother 1 h1S (by omega) (by omega)
            have hz1modnot : (z - 1) % 4 ∉ W := fun h => hz1notW ((hmod (z-1)).mp h)
            have hz0 : z % 4 ≠ 0 := fun h => hzmodnot (h ▸ h0)
            have hz2 : z % 4 ≠ 2 := fun h => hzmodnot (h ▸ h2W)
            have hz10 : (z - 1) % 4 ≠ 0 := fun h => hz1modnot (h ▸ h0)
            have hz12 : (z - 1) % 4 ≠ 2 := fun h => hz1modnot (h ▸ h2W)
            have hlt : z % 4 < 4 := Nat.mod_lt z (by norm_num)
            omega
          · have hres4 : ∀ r, r < 4 → (r ∈ W ↔ r = 0) := by
              intro r hr; interval_cases r
              · simp [h0]
              · simp [h1notW]
              · simp [h2W]
              · simp [h3notW]
            have hwlt : w % 4 < 4 := Nat.mod_lt w (by norm_num)
            have hw4 : w % 4 = 0 := (hres4 _ hwlt).mp ((hmod w).mpr hwW)
            have hwge4 : 4 ≤ w := Nat.le_of_dvd hwpos (Nat.dvd_of_mod_eq_zero hw4)
            have hsge5 : 5 ≤ s := by omega
            have hzge5 : 5 ≤ z := by omega
            have h2S : 2 ∈ S := by
              have h2N : ¬ nat_subtraction_p_positions S 2 := fun hp => h2W ((hPiff 2).1 hp)
              obtain ⟨t, ht, ht0, htle, htP⟩ := op_3058_small_n_move S h2N
              have htW : 2 - t ∈ W := (hPiff (2 - t)).1 htP
              have : t = 1 ∨ t = 2 := by omega
              rcases this with h | h
              · rw [h] at htW; norm_num at htW; exact absurd htW h1notW
              · exact h ▸ ht
            have h3S : 3 ∈ S := by
              have h3N : ¬ nat_subtraction_p_positions S 3 := fun hp => h3notW ((hPiff 3).1 hp)
              obtain ⟨t, ht, ht0, htle, htP⟩ := op_3058_small_n_move S h3N
              have htW : 3 - t ∈ W := (hPiff (3 - t)).1 htP
              have : t = 1 ∨ t = 2 ∨ t = 3 := by omega
              rcases this with h | h | h
              · rw [h] at htW; norm_num at htW; exact absurd htW h2W
              · rw [h] at htW; norm_num at htW; exact absurd htW h1notW
              · exact h ▸ ht
            have hz1notW : z - 1 ∉ W := hzother 1 h1S (by omega) (by omega)
            have hz2notW : z - 2 ∉ W := hzother 2 h2S (by omega) (by omega)
            have hz3notW : z - 3 ∉ W := hzother 3 h3S (by omega) (by omega)
            have hz1modnot : (z - 1) % 4 ∉ W := fun h => hz1notW ((hmod (z-1)).mp h)
            have hz2modnot : (z - 2) % 4 ∉ W := fun h => hz2notW ((hmod (z-2)).mp h)
            have hz3modnot : (z - 3) % 4 ∉ W := fun h => hz3notW ((hmod (z-3)).mp h)
            have hz0 : z % 4 ≠ 0 := fun h => hzmodnot (h ▸ h0)
            have hz1 : (z - 1) % 4 ≠ 0 := fun h => hz1modnot (h ▸ h0)
            have hz2 : (z - 2) % 4 ≠ 0 := fun h => hz2modnot (h ▸ h0)
            have hz3 : (z - 3) % 4 ≠ 0 := fun h => hz3modnot (h ▸ h0)
            have hlt : z % 4 < 4 := Nat.mod_lt z (by norm_num)
            omega
        · have h1W : 1 ∈ W := hsmall 1 (by omega) (by omega)
          have h2S : 2 ∈ S := hρ ▸ hρS
          have hsge3 : 3 ≤ s := by omega
          have hzge3 : 3 ≤ z := by omega
          have hz2notW : z - 2 ∉ W := hzother 2 h2S (by omega) (by omega)
          have hz2modnot : (z - 2) % 4 ∉ W := fun h => hz2notW ((hmod (z-2)).mp h)
          have hz0 : z % 4 ≠ 0 := fun h => hzmodnot (h ▸ h0)
          have hz1 : z % 4 ≠ 1 := fun h => hzmodnot (h ▸ h1W)
          have hz20 : (z - 2) % 4 ≠ 0 := fun h => hz2modnot (h ▸ h0)
          have hz21 : (z - 2) % 4 ≠ 1 := fun h => hz2modnot (h ▸ h1W)
          have hlt : z % 4 < 4 := Nat.mod_lt z (by norm_num)
          omega
        · have h1W : 1 ∈ W := hsmall 1 (by omega) (by omega)
          have h2W : 2 ∈ W := hsmall 2 (by omega) (by omega)
          have h3S : 3 ∈ S := hρ ▸ hρS
          have h5W : 5 ∈ W := by
            have hh : (1 + 4 : ℕ) ∈ W := (Iff.of_eq (hper 1)).mpr h1W
            simpa using hh
          exact (hSC h3S) ⟨5, h5W, 2, h2W, by norm_num⟩
  rw [hempty]
  exact Set.ncard_empty ℕ
