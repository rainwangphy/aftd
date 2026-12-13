import AFTD.Prelude
import AFTD.Kb.Tcs.MigrationJobs
import AFTD.Kb.Tcs.MigrationJobSize
import AFTD.Kb.Tcs.MigrationT
import AFTD.Kb.Tcs.MigrationBeforeCount
import AFTD.Kb.Tcs.MigrationJobUnits
import AFTD.Kb.Tcs.MigrationLevelOffset
import AFTD.Kb.Tcs.MigrationJobOffset
import AFTD.Kb.Tcs.MigrationOneBigJobPerMachine
import AFTD.Kb.Tcs.MigrationLevelBudget
import AFTD.Kb.Tcs.MigrationNormalFormUnitsOffsets
import AFTD.Kb.Tcs.MigrationJobExtra
import AFTD.Kb.Tcs.MigrationLevelUnits
import AFTD.Kb.Tcs.MigrationJobsMemIff
import AFTD.Kb.Tcs.MigrationPhi
import AFTD.Kb.Tcs.MigrationJobsLevelLe
import AFTD.Kb.Tcs.MigrationJobsSumByReferenceLevel
import AFTD.Kb.Tcs.G

/-!
# migration_before_arrival_normal_form

Topic: online_algorithms   Node: 2d197eddf428

Provenance: helper lemma. arXiv:2612.11324 (An Exponential Lower Bound on the Migration Factor for Online Makespan Minimization), Lemma 7 (structure part).

Encoding: a job of the instance I is a triple (t, l, c) of natural numbers: t = 0 is a copy of the single a_l, t = 1 a copy of the triple b_l, t = 2 a copy of the big job g_l, and c numbers the copies. An assignment is a function ℕ × ℕ × ℕ → Fin (2 ^ k - 1) (only its values on migration_jobs k matter; the machines are Fin (2 ^ k - 1)); the load of machine M is the sum of migration_job_size k job over the jobs of migration_jobs k sent to M. Let k ≥ 2 and let σ be an assignment in which every machine has load at most migration_T k. Let M be a machine, and let (2, i, c) be a big job of migration_jobs k with σ (2, i, c) = M (so M is a level-i machine). Then for all t l : ℕ the number of jobs (t', l', c') of migration_jobs k with σ job = M, t' = t and l' = l equals migration_before_count k i t l: besides g_i, an inner machine (i < k) holds exactly one single a_{i-1} and two triples b_{i+1}, and a leaf (i = k) exactly one single a_{k-1} and two singles a_k.
-/

theorem in1956b_fiber_total {m : ℕ} (J : Finset (ℕ × ℕ × ℕ)) (σ : ℕ × ℕ × ℕ → Fin m) (F : ℕ × ℕ × ℕ → ℕ) :
    ∑ N : Fin m, ∑ job ∈ J.filter (fun job => σ job = N), F job = ∑ job ∈ J, F job :=
  Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) F

theorem in1956b_big_as_ite {m : ℕ} (J : Finset (ℕ × ℕ × ℕ)) (σ : ℕ × ℕ × ℕ → Fin m) (N : Fin m) (F : ℕ × ℕ × ℕ → ℕ) :
    ∑ job ∈ J.filter (fun job => σ job = N ∧ job.1 = 2), F job =
      ∑ job ∈ J.filter (fun job => σ job = N), (if job.1 = 2 then F job else 0) := by
  rw [← Finset.sum_filter, Finset.filter_filter]

theorem in1956b_extra_total (j : ℕ) :
    ∑ job ∈ migration_jobs (j + 1), migration_job_extra job =
      ∑ job ∈ migration_jobs (j + 1), (if job.1 = 2 then (if job.2.1 = j + 1 then 0 else 2) else 0) := by
  have e1 := migration_jobs_sum_by_reference_level (fun t (_ : ℕ) => if t = 1 then 1 else 0) j
  have e2 := migration_jobs_sum_by_reference_level (fun t l => if t = 2 then (if l = j + 1 then 0 else 2) else 0) j
  refine (Eq.trans (b := _) e1 ?_).trans e2.symm
  simp +decide only [↓reduceIte]
  congr 1
  · refine Finset.sum_congr rfl (fun l hl => ?_)
    have hl' := Finset.mem_range.mp hl
    rw [if_neg (by omega)]

theorem in1956b_extra_le_units (job : ℕ × ℕ × ℕ) : 3 * migration_job_extra job ≤ migration_job_units job := by
  unfold migration_job_extra migration_job_units
  split_ifs <;> omega

theorem in1956b_triple_count (k : ℕ) (hk : 2 ≤ k)
    (σ : ℕ × ℕ × ℕ → Fin (2 ^ k - 1))
    (hσ : ∀ M : Fin (2 ^ k - 1), ∑ job ∈ (migration_jobs k).filter (fun job => σ job = M), migration_job_size k job ≤ migration_T k)
    (M : Fin (2 ^ k - 1)) :
    ∑ job ∈ (migration_jobs k).filter (fun job => σ job = M), migration_job_extra job =
      ∑ job ∈ (migration_jobs k).filter (fun job => σ job = M ∧ job.1 = 2), (if job.2.1 = k then 0 else 2) := by
  classical
  have hσw : ∀ M : Fin (2 ^ k - 1), ∑ job ∈ (migration_jobs k).filter (fun job => σ job = M), migration_job_size k job ≤ migration_T k + 1 :=
    fun M => le_trans (hσ M) (Nat.le_succ _)
  have hone := migration_one_big_job_per_machine k hk σ hσw
  have nf := migration_normal_form_units_offsets k hk σ hσw
  have hle : ∀ N : Fin (2 ^ k - 1),
      ∑ job ∈ (migration_jobs k).filter (fun job => σ job = N), migration_job_extra job ≤
        ∑ job ∈ (migration_jobs k).filter (fun job => σ job = N ∧ job.1 = 2), (if job.2.1 = k then 0 else 2) := by
    intro N
    obtain ⟨hU, -, hE⟩ := nf N
    have h3 : 3 * ∑ job ∈ (migration_jobs k).filter (fun job => σ job = N), migration_job_extra job ≤
        ∑ job ∈ (migration_jobs k).filter (fun job => σ job = N), migration_job_units job := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun job _ => in1956b_extra_le_units job)
    have h4 := hσ N
    obtain ⟨g, hg⟩ := Finset.card_eq_one.mp (hone N)
    obtain ⟨t, l, c⟩ := g
    rw [hg, Finset.sum_singleton] at hU hE ⊢
    unfold migration_level_units at hU
    unfold migration_level_budget at hE
    dsimp only at hU hE ⊢
    split_ifs at hU hE ⊢ <;> omega
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hsum : ∑ N : Fin (2 ^ (j + 1) - 1), ∑ job ∈ (migration_jobs (j + 1)).filter (fun job => σ job = N), migration_job_extra job =
      ∑ N : Fin (2 ^ (j + 1) - 1), ∑ job ∈ (migration_jobs (j + 1)).filter (fun job => σ job = N ∧ job.1 = 2), (if job.2.1 = j + 1 then 0 else 2) := by
    rw [in1956b_fiber_total, in1956b_extra_total, ← in1956b_fiber_total _ σ]
    exact Finset.sum_congr rfl (fun N _ => (in1956b_big_as_ite _ σ N (fun job => if job.2.1 = j + 1 then 0 else 2)).symm)
  exact (Finset.sum_eq_sum_iff_of_le (fun N _ => hle N)).mp hsum M (Finset.mem_univ M)

theorem in1956b_sum_extra (F : Finset (ℕ × ℕ × ℕ)) :
    ∑ job ∈ F, migration_job_extra job = (F.filter (fun job => job.1 = 1)).card :=
  (Finset.card_filter (fun job : ℕ × ℕ × ℕ => job.1 = 1) F).symm

theorem in1956b_sum_units (F : Finset (ℕ × ℕ × ℕ)) :
    ∑ job ∈ F, migration_job_units job =
      (F.filter (fun job => job.1 = 0)).card + 3 * (F.filter (fun job => job.1 = 1)).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun job _ => ?_)
  unfold migration_job_units
  split_ifs <;> omega

theorem in1956b_sum_offset (F : Finset (ℕ × ℕ × ℕ)) :
    ∑ job ∈ F, migration_job_offset job =
      ∑ job ∈ F.filter (fun job => job.1 = 0), migration_phi job.2.1 +
        ∑ job ∈ F.filter (fun job => job.1 = 1), (migration_phi (job.2.1 - 1) + 2 * migration_phi job.2.1) := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun job _ => ?_)
  unfold migration_job_offset
  split_ifs <;> omega

theorem in1956b_big_singleton (k : ℕ) (hk : 2 ≤ k) (σ : ℕ × ℕ × ℕ → Fin (2 ^ k - 1))
    (hσ : ∀ M : Fin (2 ^ k - 1), ∑ job ∈ (migration_jobs k).filter (fun job => σ job = M), migration_job_size k job ≤ migration_T k + 1)
    (N : Fin (2 ^ k - 1)) (i c : ℕ) (hg : (2, i, c) ∈ migration_jobs k) (hN : σ (2, i, c) = N) :
    (migration_jobs k).filter (fun job => σ job = N ∧ job.1 = 2) = {(2, i, c)} := by
  obtain ⟨g, hg'⟩ := Finset.card_eq_one.mp (migration_one_big_job_per_machine k hk σ hσ N)
  have h : ((2 : ℕ), i, c) ∈ (migration_jobs k).filter (fun job => σ job = N ∧ job.1 = 2) :=
    Finset.mem_filter.mpr ⟨hg, hN, rfl⟩
  rw [hg'] at h ⊢
  have e := Finset.mem_singleton.mp h
  rw [← e]

theorem in1956b_big_level_unique (k : ℕ) (hk : 2 ≤ k) (σ : ℕ × ℕ × ℕ → Fin (2 ^ k - 1))
    (hσ : ∀ M : Fin (2 ^ k - 1), ∑ job ∈ (migration_jobs k).filter (fun job => σ job = M), migration_job_size k job ≤ migration_T k + 1)
    (g g' : ℕ × ℕ × ℕ) (hg : g ∈ migration_jobs k) (hg' : g' ∈ migration_jobs k) (h2 : g.1 = 2) (h2' : g'.1 = 2)
    (h : σ g = σ g') : g = g' := by
  have hc := migration_one_big_job_per_machine k hk σ hσ (σ g')
  exact Finset.card_le_one.mp (le_of_eq hc) g (Finset.mem_filter.mpr ⟨hg, h, h2⟩) g' (Finset.mem_filter.mpr ⟨hg', rfl, h2'⟩)

theorem in1956b_machine_facts (k : ℕ) (hk : 2 ≤ k) (σ : ℕ × ℕ × ℕ → Fin (2 ^ k - 1))
    (hσ : ∀ M : Fin (2 ^ k - 1), ∑ job ∈ (migration_jobs k).filter (fun job => σ job = M), migration_job_size k job ≤ migration_T k)
    (N : Fin (2 ^ k - 1)) (i c : ℕ) (hg : (2, i, c) ∈ migration_jobs k) (hN : σ (2, i, c) = N) :
    ((migration_jobs k).filter (fun job => σ job = N ∧ job.1 = 1)).card = (if i = k then 0 else 2) ∧
    ((migration_jobs k).filter (fun job => σ job = N ∧ job.1 = 0)).card = (if i = k then 3 else 1) ∧
    ∑ job ∈ (migration_jobs k).filter (fun job => σ job = N ∧ job.1 = 0), migration_phi job.2.1 +
      ∑ job ∈ (migration_jobs k).filter (fun job => σ job = N ∧ job.1 = 1), (migration_phi (job.2.1 - 1) + 2 * migration_phi job.2.1) =
        migration_level_offset k i := by
  have hσw : ∀ M : Fin (2 ^ k - 1), ∑ job ∈ (migration_jobs k).filter (fun job => σ job = M), migration_job_size k job ≤ migration_T k + 1 :=
    fun M => le_trans (hσ M) (Nat.le_succ _)
  have hB := in1956b_big_singleton k hk σ hσw N i c hg hN
  have hE := in1956b_triple_count k hk σ hσ N
  obtain ⟨hU, hO, -⟩ := migration_normal_form_units_offsets k hk σ hσw N
  rw [hB, Finset.sum_singleton] at hE hU hO
  dsimp only at hE hU hO
  rw [in1956b_sum_extra, Finset.filter_filter] at hE
  rw [in1956b_sum_units, Finset.filter_filter, Finset.filter_filter] at hU
  rw [in1956b_sum_offset, Finset.filter_filter, Finset.filter_filter] at hO
  refine ⟨hE, ?_, hO⟩
  unfold migration_level_units at hU
  split_ifs at hU hE ⊢ <;> omega

theorem in1956b_type_card (J : Finset (ℕ × ℕ × ℕ)) (t l n : ℕ) (h : ∀ c, (t, l, c) ∈ J ↔ c < n) :
    (J.filter (fun job => job.1 = t ∧ job.2.1 = l)).card = n := by
  have hset : J.filter (fun job => job.1 = t ∧ job.2.1 = l) = (Finset.range n).image (fun c => (t, l, c)) := by
    ext ⟨t', l', c'⟩
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨hm, rfl, rfl⟩
      exact ⟨c', (h c').mp hm, rfl, rfl, rfl⟩
    · rintro ⟨c, hc, rfl, rfl, rfl⟩
      exact ⟨(h c).mpr hc, rfl, rfl⟩
  rw [hset, Finset.card_image_of_injective _ (by
    intro a b hab
    simpa using hab), Finset.card_range]

theorem in1956b_exhaust {m : ℕ} (σ : ℕ × ℕ × ℕ → Fin m) (A B : Finset (ℕ × ℕ × ℕ)) (c : ℕ)
    (hinj : ∀ g ∈ B, ∀ g' ∈ B, σ g = σ g' → g = g')
    (hc : ∀ g ∈ B, (A.filter (fun a => σ a = σ g)).card = c) (hcard : A.card = c * B.card) :
    ∀ a ∈ A, ∃ g ∈ B, σ g = σ a := by
  classical
  intro a ha
  have hfib : ∀ N ∈ B.image σ, ((A.filter (fun a => σ a ∈ B.image σ)).filter (fun a => σ a = N)).card = c := by
    intro N hN
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hN
    rw [← hc g hg]
    congr 1
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx, -⟩, h⟩
      exact ⟨hx, h⟩
    · rintro ⟨hx, h⟩
      exact ⟨⟨hx, by rw [h]; exact Finset.mem_image_of_mem σ hg⟩, h⟩
  have hcardA' : (A.filter (fun a => σ a ∈ B.image σ)).card = c * B.card := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := σ) (s := A.filter (fun a => σ a ∈ B.image σ)) (t := B.image σ)
      (fun x hx => (Finset.mem_filter.mp hx).2)
    rw [h1, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
      Finset.card_image_of_injOn (fun g hg g' hg' h => hinj g hg g' hg' h), mul_comm]
  have hA' : A.filter (fun a => σ a ∈ B.image σ) = A :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hcard, hcardA'])
  rw [← hA'] at ha
  obtain ⟨g, hg, h⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha).2
  exact ⟨g, hg, h⟩

theorem in1956b_phi_lt (a b : ℕ) (h : a < b) : migration_phi a < migration_phi b := by
  unfold migration_phi; omega

theorem in1956b_phi_le (a b : ℕ) (h : a ≤ b) : migration_phi a ≤ migration_phi b := by
  unfold migration_phi; omega

theorem in1956b_offset_rigid (n j l l' : ℕ) (hj : n ≤ j) (hl : n + 2 ≤ l) (hl' : n + 2 ≤ l')
    (h : migration_phi j + (migration_phi (l - 1) + 2 * migration_phi l + (migration_phi (l' - 1) + 2 * migration_phi l')) =
      migration_phi (n + 1 - 1) + 2 * migration_phi (n + 1) + 4 * migration_phi (n + 1 + 1)) :
    j = n ∧ l = n + 2 ∧ l' = n + 2 := by
  rw [show n + 1 - 1 = n from by omega, show n + 1 + 1 = n + 2 from rfl] at h
  have h1 := in1956b_phi_le n j hj
  have h2 := in1956b_phi_le (n + 1) (l - 1) (by omega)
  have h3 := in1956b_phi_le (n + 2) l hl
  have h4 := in1956b_phi_le (n + 1) (l' - 1) (by omega)
  have h5 := in1956b_phi_le (n + 2) l' hl'
  refine ⟨?_, ?_, ?_⟩
  · by_contra hne
    have := in1956b_phi_lt n j (by omega)
    omega
  · by_contra hne
    have := in1956b_phi_lt (n + 2) l (by omega)
    omega
  · by_contra hne
    have := in1956b_phi_lt (n + 2) l' (by omega)
    omega

def in1956b_P (k : ℕ) (σ : ℕ × ℕ × ℕ → Fin (2 ^ k - 1)) (n : ℕ) : Prop :=
  ∀ (N : Fin (2 ^ k - 1)) (i c : ℕ), (2, i, c) ∈ migration_jobs k → σ (2, i, c) = N → i ≤ n → i < k →
    (∀ job ∈ migration_jobs k, σ job = N → job.1 = 0 → job.2.1 = i - 1) ∧
    (∀ job ∈ migration_jobs k, σ job = N → job.1 = 1 → job.2.1 = i + 1)

theorem in1956b_exhaust_level (k : ℕ) (hk : 2 ≤ k) (σ : ℕ × ℕ × ℕ → Fin (2 ^ k - 1))
    (hσ : ∀ M : Fin (2 ^ k - 1), ∑ job ∈ (migration_jobs k).filter (fun job => σ job = M), migration_job_size k job ≤ migration_T k + 1)
    (t lev i' cnt : ℕ) (hi1 : 1 ≤ i') (hik : i' ≤ k)
    (hA : ∀ c, (t, lev, c) ∈ migration_jobs k ↔ c < cnt * 2 ^ (i' - 1))
    (hfib : ∀ c', (2, i', c') ∈ migration_jobs k →
      (((migration_jobs k).filter (fun job => job.1 = t ∧ job.2.1 = lev)).filter (fun a => σ a = σ (2, i', c'))).card = cnt)
    (a : ℕ × ℕ × ℕ) (ha : a ∈ migration_jobs k) (hat : a.1 = t) (hal : a.2.1 = lev) :
    ∃ c', (2, i', c') ∈ migration_jobs k ∧ σ (2, i', c') = σ a := by
  have hB : ∀ c, (2, i', c) ∈ migration_jobs k ↔ c < 2 ^ (i' - 1) := by
    intro c; rw [migration_jobs_mem_iff]
    constructor
    · rintro (h | h | h)
      · omega
      · omega
      · exact h.2.2.2
    · intro h; exact Or.inr (Or.inr ⟨rfl, hi1, hik, h⟩)
  obtain ⟨g, hg, hσg⟩ := in1956b_exhaust σ ((migration_jobs k).filter (fun job => job.1 = t ∧ job.2.1 = lev))
    ((migration_jobs k).filter (fun job => job.1 = 2 ∧ job.2.1 = i')) cnt
    (fun g hg g' hg' h => in1956b_big_level_unique k hk σ hσ g g' (Finset.mem_filter.mp hg).1 (Finset.mem_filter.mp hg').1
      (Finset.mem_filter.mp hg).2.1 (Finset.mem_filter.mp hg').2.1 h)
    (by
      rintro ⟨t', l', c'⟩ hg
      rw [Finset.mem_filter] at hg
      obtain ⟨hgJ, ht, hl⟩ := hg
      dsimp only at ht hl
      subst ht hl
      exact hfib c' hgJ)
    (by rw [in1956b_type_card _ t lev _ hA, in1956b_type_card _ 2 i' _ hB])
    a (Finset.mem_filter.mpr ⟨ha, hat, hal⟩)
  obtain ⟨t', l', c'⟩ := g
  rw [Finset.mem_filter] at hg
  obtain ⟨hgJ, ht, hl⟩ := hg
  dsimp only at ht hl
  subst ht hl
  exact ⟨c', hgJ, hσg⟩

theorem in1956b_single_exh (k : ℕ) (hk : 2 ≤ k) (σ : ℕ × ℕ × ℕ → Fin (2 ^ k - 1))
    (hσ : ∀ M : Fin (2 ^ k - 1), ∑ job ∈ (migration_jobs k).filter (fun job => σ job = M), migration_job_size k job ≤ migration_T k)
    (n : ℕ) (hP : in1956b_P k σ n) (j : ℕ) (hjn : j + 1 ≤ n) (hjk : j + 1 < k)
    (s : ℕ × ℕ × ℕ) (hs : s ∈ migration_jobs k) (hs0 : s.1 = 0) (hsl : s.2.1 = j) :
    ∃ c', (2, j + 1, c') ∈ migration_jobs k ∧ σ (2, j + 1, c') = σ s := by
  have hσw : ∀ M : Fin (2 ^ k - 1), ∑ job ∈ (migration_jobs k).filter (fun job => σ job = M), migration_job_size k job ≤ migration_T k + 1 :=
    fun M => le_trans (hσ M) (Nat.le_succ _)
  refine in1956b_exhaust_level k hk σ hσw 0 j (j + 1) 1 (by omega) (by omega) ?_ ?_ s hs hs0 hsl
  · intro c; rw [migration_jobs_mem_iff]
    have e : 1 * 2 ^ (j + 1 - 1) = 2 ^ j := by rw [Nat.add_sub_cancel, one_mul]
    rw [e]
    constructor
    · rintro (h | h | h)
      · exact h.2.2
      · omega
      · omega
    · intro h; exact Or.inl ⟨rfl, by omega, h⟩
  · intro c' hc'
    have hPn := hP (σ (2, j + 1, c')) (j + 1) c' hc' rfl hjn hjk
    have hmf := (in1956b_machine_facts k hk σ hσ (σ (2, j + 1, c')) (j + 1) c' hc' rfl).2.1
    rw [if_neg (by omega)] at hmf
    refine (congrArg Finset.card ?_).trans hmf
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx, h0, -⟩, hσx⟩
      exact ⟨hx, hσx, h0⟩
    · rintro ⟨hx, hσx, h0⟩
      exact ⟨⟨hx, h0, by have := hPn.1 x hx hσx h0; omega⟩, hσx⟩

theorem in1956b_triple_exh (k : ℕ) (hk : 2 ≤ k) (σ : ℕ × ℕ × ℕ → Fin (2 ^ k - 1))
    (hσ : ∀ M : Fin (2 ^ k - 1), ∑ job ∈ (migration_jobs k).filter (fun job => σ job = M), migration_job_size k job ≤ migration_T k)
    (n : ℕ) (hP : in1956b_P k σ n) (l0 : ℕ) (hln : l0 + 1 ≤ n) (hlk : l0 + 1 < k)
    (x : ℕ × ℕ × ℕ) (hx : x ∈ migration_jobs k) (hx1 : x.1 = 1) (hxl : x.2.1 = l0 + 2) :
    ∃ c', (2, l0 + 1, c') ∈ migration_jobs k ∧ σ (2, l0 + 1, c') = σ x := by
  have hσw : ∀ M : Fin (2 ^ k - 1), ∑ job ∈ (migration_jobs k).filter (fun job => σ job = M), migration_job_size k job ≤ migration_T k + 1 :=
    fun M => le_trans (hσ M) (Nat.le_succ _)
  refine in1956b_exhaust_level k hk σ hσw 1 (l0 + 2) (l0 + 1) 2 (by omega) (by omega) ?_ ?_ x hx hx1 hxl
  · intro c; rw [migration_jobs_mem_iff]
    have e : 2 ^ (l0 + 2 - 1) = 2 * 2 ^ (l0 + 1 - 1) := by
      rw [show l0 + 2 - 1 = l0 + 1 from by omega, Nat.add_sub_cancel, pow_succ, mul_comm]
    rw [← e]
    constructor
    · rintro (h | h | h)
      · omega
      · exact h.2.2.2
      · omega
    · intro h; exact Or.inr (Or.inl ⟨rfl, by omega, by omega, h⟩)
  · intro c' hc'
    have hPn := hP (σ (2, l0 + 1, c')) (l0 + 1) c' hc' rfl hln hlk
    have hmf := (in1956b_machine_facts k hk σ hσ (σ (2, l0 + 1, c')) (l0 + 1) c' hc' rfl).1
    rw [if_neg (by omega)] at hmf
    refine (congrArg Finset.card ?_).trans hmf
    ext y
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hy, h1, -⟩, hσy⟩
      exact ⟨hy, hσy, h1⟩
    · rintro ⟨hy, hσy, h1⟩
      exact ⟨⟨hy, h1, by have := hPn.2 y hy hσy h1; omega⟩, hσy⟩

theorem in1956b_P_all (k : ℕ) (hk : 2 ≤ k) (σ : ℕ × ℕ × ℕ → Fin (2 ^ k - 1))
    (hσ : ∀ M : Fin (2 ^ k - 1), ∑ job ∈ (migration_jobs k).filter (fun job => σ job = M), migration_job_size k job ≤ migration_T k) :
    ∀ n, in1956b_P k σ n := by
  have hσw : ∀ M : Fin (2 ^ k - 1), ∑ job ∈ (migration_jobs k).filter (fun job => σ job = M), migration_job_size k job ≤ migration_T k + 1 :=
    fun M => le_trans (hσ M) (Nat.le_succ _)
  intro n
  induction n with
  | zero =>
    intro N i c hg hN hi hik
    rw [migration_jobs_mem_iff] at hg
    omega
  | succ n ih =>
    intro N i c hg hN hi hik
    by_cases hin : i ≤ n
    · exact ih N i c hg hN hin hik
    obtain rfl : i = n + 1 := by omega
    obtain ⟨hTr, hSg, hOff⟩ := in1956b_machine_facts k hk σ hσ N (n + 1) c hg hN
    rw [if_neg (by omega)] at hTr hSg
    obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hSg
    obtain ⟨b, b', hbb, hb⟩ := Finset.card_eq_two.mp hTr
    rw [hs, hb, Finset.sum_singleton, Finset.sum_pair hbb] at hOff
    have hsm : s ∈ (migration_jobs k).filter (fun job => σ job = N ∧ job.1 = 0) := by
      rw [hs]; exact Finset.mem_singleton_self s
    have hbm : b ∈ (migration_jobs k).filter (fun job => σ job = N ∧ job.1 = 1) := by
      rw [hb]; exact Finset.mem_insert_self _ _
    have hbm' : b' ∈ (migration_jobs k).filter (fun job => σ job = N ∧ job.1 = 1) := by
      rw [hb]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [Finset.mem_filter] at hsm hbm hbm'
    have hA : n ≤ s.2.1 := by
      by_contra hcon
      obtain ⟨c', hc'J, hc'σ⟩ := in1956b_single_exh k hk σ hσ n ih s.2.1 (by omega) (by omega) s hsm.1 hsm.2.2 rfl
      have e := in1956b_big_level_unique k hk σ hσw (2, s.2.1 + 1, c') (2, n + 1, c) hc'J hg rfl rfl
        (hc'σ.trans (hsm.2.1.trans hN.symm))
      have e2 := congrArg (fun x : ℕ × ℕ × ℕ => x.2.1) e
      dsimp only at e2
      omega
    have hB : ∀ x, x ∈ migration_jobs k → σ x = N → x.1 = 1 → n + 2 ≤ x.2.1 := by
      intro x hx hxN hx1
      by_contra hcon
      have hx2 : 2 ≤ x.2.1 := by
        obtain ⟨t, l, cc⟩ := x
        rw [migration_jobs_mem_iff] at hx
        dsimp only at hx1 ⊢
        omega
      obtain ⟨l0, hl0⟩ : ∃ l0, x.2.1 = l0 + 2 := ⟨x.2.1 - 2, by omega⟩
      obtain ⟨c', hc'J, hc'σ⟩ := in1956b_triple_exh k hk σ hσ n ih l0 (by omega) (by omega) x hx hx1 hl0
      have e := in1956b_big_level_unique k hk σ hσw (2, l0 + 1, c') (2, n + 1, c) hc'J hg rfl rfl
        (hc'σ.trans (hxN.trans hN.symm))
      have e2 := congrArg (fun x : ℕ × ℕ × ℕ => x.2.1) e
      dsimp only at e2
      omega
    unfold migration_level_offset at hOff
    rw [if_neg (by omega)] at hOff
    obtain ⟨k1, k2, k3⟩ := in1956b_offset_rigid n s.2.1 b.2.1 b'.2.1 hA (hB b hbm.1 hbm.2.1 hbm.2.2)
      (hB b' hbm'.1 hbm'.2.1 hbm'.2.2) hOff
    constructor
    · intro job hJ hjN h0
      have hm : job ∈ (migration_jobs k).filter (fun job => σ job = N ∧ job.1 = 0) :=
        Finset.mem_filter.mpr ⟨hJ, hjN, h0⟩
      rw [hs, Finset.mem_singleton] at hm
      rw [hm]; omega
    · intro job hJ hjN h1
      have hm : job ∈ (migration_jobs k).filter (fun job => σ job = N ∧ job.1 = 1) :=
        Finset.mem_filter.mpr ⟨hJ, hjN, h1⟩
      rw [hb, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> omega

/-- Lemma 7: every assignment of I with makespan ≤ T has, on each level-i machine, exactly the jobs of the row of S in Table 3. -/
theorem migration_before_arrival_normal_form (k : ℕ) (hk : 2 ≤ k)
    (σ : ℕ × ℕ × ℕ → Fin (2 ^ k - 1))
    (hσ : ∀ M : Fin (2 ^ k - 1), ∑ job ∈ (migration_jobs k).filter (fun job => σ job = M), migration_job_size k job ≤ migration_T k)
    (M : Fin (2 ^ k - 1)) (i c : ℕ) (hg : (2, i, c) ∈ migration_jobs k) (hM : σ (2, i, c) = M) (t l : ℕ) :
    ((migration_jobs k).filter (fun job => σ job = M ∧ job.1 = t ∧ job.2.1 = l)).card = migration_before_count k i t l := by
  have hσw : ∀ M : Fin (2 ^ k - 1), ∑ job ∈ (migration_jobs k).filter (fun job => σ job = M), migration_job_size k job ≤ migration_T k + 1 :=
    fun M => le_trans (hσ M) (Nat.le_succ _)
  have hB := in1956b_big_singleton k hk σ hσw M i c hg hM
  have hC2 : ((migration_jobs k).filter (fun job => σ job = M ∧ job.1 = 2 ∧ job.2.1 = i)).card = 1 := by
    have e : (migration_jobs k).filter (fun job => σ job = M ∧ job.1 = 2 ∧ job.2.1 = i) = {(2, i, c)} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hxM, h2, -⟩
        have hm : x ∈ (migration_jobs k).filter (fun job => σ job = M ∧ job.1 = 2) := Finset.mem_filter.mpr ⟨hx, hxM, h2⟩
        rw [hB] at hm
        exact Finset.mem_singleton.mp hm
      · rintro rfl
        exact ⟨hg, hM, rfl, rfl⟩
    rw [e, Finset.card_singleton]
  have ht3 : ∀ x ∈ migration_jobs k, x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 := by
    rintro ⟨t', l', c'⟩ hx
    rw [migration_jobs_mem_iff] at hx
    rcases hx with h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h.1)
  have hbig : ∀ x ∈ migration_jobs k, σ x = M → x.1 = 2 → x.2.1 = i := by
    intro x hx hxM h2
    have hm : x ∈ (migration_jobs k).filter (fun job => σ job = M ∧ job.1 = 2) := Finset.mem_filter.mpr ⟨hx, hxM, h2⟩
    rw [hB, Finset.mem_singleton] at hm
    rw [hm]
  obtain ⟨hTr, hSg, hOff⟩ := in1956b_machine_facts k hk σ hσ M i c hg hM
  by_cases hik : i = k
  · rw [if_pos hik] at hTr hSg
    have hTr0 := Finset.card_eq_zero.mp hTr
    rw [hTr0, Finset.sum_empty, add_zero] at hOff
    unfold migration_level_offset at hOff
    rw [if_pos hik] at hOff
    have hlev : ∀ x ∈ migration_jobs k, σ x = M → x.1 = 0 → x.2.1 = k - 1 ∨ x.2.1 = k := by
      intro x hx hxM h0
      have hle : x.2.1 ≤ k := by
        obtain ⟨t', l', c'⟩ := x
        exact migration_jobs_level_le k t' l' c' hx
      by_contra hcon
      rw [not_or] at hcon
      have hlt : x.2.1 + 1 < k := by omega
      obtain ⟨c', hc'J, hc'σ⟩ := in1956b_single_exh k hk σ hσ (k - 1) (in1956b_P_all k hk σ hσ (k - 1)) x.2.1
        (by omega) hlt x hx h0 rfl
      have e := in1956b_big_level_unique k hk σ hσw (2, x.2.1 + 1, c') (2, i, c) hc'J hg rfl rfl
        (hc'σ.trans (hxM.trans hM.symm))
      have e2 := congrArg (fun x : ℕ × ℕ × ℕ => x.2.1) e
      dsimp only at e2
      omega
    have hdpos := in1956b_phi_lt (k - 1) k (by omega)
    obtain ⟨d, hd⟩ : ∃ d, migration_phi k = migration_phi (k - 1) + d :=
      ⟨migration_phi k - migration_phi (k - 1), by omega⟩
    have hpt : ∀ x ∈ (migration_jobs k).filter (fun job => σ job = M ∧ job.1 = 0),
        migration_phi x.2.1 = migration_phi (k - 1) + (if x.2.1 = k then d else 0) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rcases hlev x hx.1 hx.2.1 hx.2.2 with h | h
      · rw [h, if_neg (by omega), add_zero]
      · rw [h, if_pos rfl, hd]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hSg, ← Finset.sum_filter,
      Finset.sum_const, smul_eq_mul, Finset.filter_filter] at hOff
    have hn2 : ((migration_jobs k).filter (fun a => (σ a = M ∧ a.1 = 0) ∧ a.2.1 = k)).card = 2 := by
      rw [hd] at hOff hdpos
      exact Nat.eq_of_mul_eq_mul_right (show 0 < d by omega) (by omega)
    have hC0k : ((migration_jobs k).filter (fun job => σ job = M ∧ job.1 = 0 ∧ job.2.1 = k)).card = 2 := by
      exact (congrArg Finset.card (Finset.filter_congr (fun x _ => ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩))).trans hn2
    have hC0k1 : ((migration_jobs k).filter (fun job => σ job = M ∧ job.1 = 0 ∧ job.2.1 = k - 1)).card = 1 := by
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := (migration_jobs k).filter (fun job => σ job = M ∧ job.1 = 0)) (fun a => a.2.1 = k)
      rw [Finset.filter_filter, Finset.filter_filter, hn2, hSg] at hsplit
      have e : (migration_jobs k).filter (fun a => (σ a = M ∧ a.1 = 0) ∧ ¬ a.2.1 = k) =
          (migration_jobs k).filter (fun job => σ job = M ∧ job.1 = 0 ∧ job.2.1 = k - 1) :=
        Finset.filter_congr (fun x hx => ⟨fun h => ⟨h.1.1, h.1.2, (hlev x hx h.1.1 h.1.2).resolve_right h.2⟩,
          fun h => ⟨⟨h.1, h.2.1⟩, by rw [h.2.2]; omega⟩⟩)
      rw [e] at hsplit
      omega
    have char : ∀ x ∈ migration_jobs k, σ x = M →
        (x.1 = 2 ∧ x.2.1 = k) ∨ (x.1 = 0 ∧ x.2.1 = k - 1) ∨ (x.1 = 0 ∧ x.2.1 = k) := by
      intro x hx hxM
      rcases ht3 x hx with h0 | h1 | h2
      · rcases hlev x hx hxM h0 with h | h
        · exact Or.inr (Or.inl ⟨h0, h⟩)
        · exact Or.inr (Or.inr ⟨h0, h⟩)
      · have hm : x ∈ (migration_jobs k).filter (fun job => σ job = M ∧ job.1 = 1) := Finset.mem_filter.mpr ⟨hx, hxM, h1⟩
        rw [hTr0] at hm
        exact absurd hm (Finset.notMem_empty _)
      · exact Or.inl ⟨h2, (hbig x hx hxM h2).trans hik⟩
    rw [hik] at hC2 ⊢
    by_cases h2 : t = 2 ∧ l = k
    · rw [h2.1, h2.2, hC2]
      unfold migration_before_count
      rw [if_pos ⟨rfl, rfl⟩]
    by_cases h0 : t = 0 ∧ l = k - 1
    · rw [h0.1, h0.2, hC0k1]
      unfold migration_before_count
      rw [if_neg (by simp), if_pos rfl, if_pos ⟨rfl, rfl⟩]
    by_cases h1 : t = 0 ∧ l = k
    · rw [h1.1, h1.2, hC0k]
      unfold migration_before_count
      rw [if_neg (by simp), if_pos rfl, if_neg (by intro h; omega), if_pos ⟨rfl, rfl⟩]
    · have hempty : (migration_jobs k).filter (fun job => σ job = M ∧ job.1 = t ∧ job.2.1 = l) = ∅ :=
        Finset.filter_eq_empty_iff.mpr (by
          intro x hx ⟨hxM, hxt, hxl⟩
          rcases char x hx hxM with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · exact h2 ⟨hxt.symm.trans a, hxl.symm.trans b⟩
          · exact h0 ⟨hxt.symm.trans a, hxl.symm.trans b⟩
          · exact h1 ⟨hxt.symm.trans a, hxl.symm.trans b⟩)
      rw [hempty, Finset.card_empty]
      unfold migration_before_count
      rw [if_neg h2, if_pos rfl, if_neg h0, if_neg h1]
  · have hilt : i < k := lt_of_le_of_ne (migration_jobs_level_le k 2 i c hg) hik
    have hP := in1956b_P_all k hk σ hσ i M i c hg hM le_rfl hilt
    rw [if_neg hik] at hTr hSg
    have char : ∀ x ∈ migration_jobs k, σ x = M →
        (x.1 = 2 ∧ x.2.1 = i) ∨ (x.1 = 0 ∧ x.2.1 = i - 1) ∨ (x.1 = 1 ∧ x.2.1 = i + 1) := by
      intro x hx hxM
      rcases ht3 x hx with h0 | h1 | h2
      · exact Or.inr (Or.inl ⟨h0, hP.1 x hx hxM h0⟩)
      · exact Or.inr (Or.inr ⟨h1, hP.2 x hx hxM h1⟩)
      · exact Or.inl ⟨h2, hbig x hx hxM h2⟩
    by_cases h2 : t = 2 ∧ l = i
    · rw [h2.1, h2.2, hC2]
      unfold migration_before_count
      rw [if_pos ⟨rfl, rfl⟩]
    by_cases h0 : t = 0 ∧ l = i - 1
    · rw [h0.1, h0.2, Finset.filter_congr (fun x hx => (⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hP.1 x hx h.1 h.2⟩⟩ :
        (σ x = M ∧ x.1 = 0 ∧ x.2.1 = i - 1) ↔ (σ x = M ∧ x.1 = 0))), hSg]
      unfold migration_before_count
      rw [if_neg (by simp), if_neg hik, if_pos ⟨rfl, rfl⟩]
    by_cases h1 : t = 1 ∧ l = i + 1
    · rw [h1.1, h1.2, Finset.filter_congr (fun x hx => (⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hP.2 x hx h.1 h.2⟩⟩ :
        (σ x = M ∧ x.1 = 1 ∧ x.2.1 = i + 1) ↔ (σ x = M ∧ x.1 = 1))), hTr]
      unfold migration_before_count
      rw [if_neg (by simp), if_neg hik, if_neg (by simp), if_pos ⟨rfl, rfl⟩]
    · have hempty : (migration_jobs k).filter (fun job => σ job = M ∧ job.1 = t ∧ job.2.1 = l) = ∅ :=
        Finset.filter_eq_empty_iff.mpr (by
          intro x hx ⟨hxM, hxt, hxl⟩
          rcases char x hx hxM with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · exact h2 ⟨hxt.symm.trans a, hxl.symm.trans b⟩
          · exact h0 ⟨hxt.symm.trans a, hxl.symm.trans b⟩
          · exact h1 ⟨hxt.symm.trans a, hxl.symm.trans b⟩)
      rw [hempty, Finset.card_empty]
      unfold migration_before_count
      rw [if_neg h2, if_neg hik, if_neg h0, if_neg h1]
