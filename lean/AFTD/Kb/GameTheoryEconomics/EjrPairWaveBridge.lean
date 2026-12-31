import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrSharedSuffices
import AFTD.Kb.GameTheoryEconomics.EjrCampSlots
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_pair_wave_bridge

Topic: social_choice   Node: 9691863f6a7b

Provenance: helper lemma. IN-3681, OP-22. All-prefix approval rankings, arXiv:2007.01795 §7.1 Question 2. Compare the open question and restricted domains in arXiv:2612.35194 pp. 2, 13 and 19. Experiments 96651, 96662, 96670 and 96671 check the successive matching construction, including the correction near a triangle. Use the exact budget from ejr_ranking_iff_shared after the failure of local funding in not_ejr_camp_pair_funding.

For any positive electorate and any approval profile A in which every candidate is supported by at most two distinct ballot types, EJRWave.goodCaps holds for the pair multiplicities EJRWave.caps A, the sum over types in EJRWave.Atom A of their sizes EJRWave.counts A equals the voter count n, and EJRWave.solve for these sizes, multiplicities and n implies EJRShared.plan A.
-/

namespace EJRWave
open Finset
variable {α : Type} [Fintype α] [DecidableEq α]
abbrev Edge (α : Type) := Finset α
abbrev Load (α : Type) := Finset α → ℕ
def hits (x : Load α) (v : α) : ℕ := ∑ e : Edge α, if v ∈ e then x e else 0
def mass (w : α → ℕ) (e : Edge α) : ℕ := ∑ v ∈ e, w v
def goodCaps (C : Load α) : Prop := ∀ e, 0 < C e → e.card = 2
def fits (w : α → ℕ) (C : Load α) (N k : ℕ) (x : Load α) : Prop :=
  (∀ e, x e ≤ C e) ∧
  (∀ e, 0 < C e → ∃ v ∈ e, min (C e) (k * mass w e / N) ≤ hits x v) ∧
  (∑ v : α, (hits x v + 2 * (k * w v / N - hits x v))) ≤ 2 * k + 1
def solve (w : α → ℕ) (C : Load α) (N : ℕ) : Prop :=
  ∃ x : ℕ → Load α, Monotone x ∧ ∀ k, fits w C N k (x k)
def closeWeights (w : α → ℕ) (C : Load α) (N M p : ℕ) : Prop :=
  0 < p ∧ (∀ e, C e ≤ p) ∧ (∀ v, w v ≤ M) ∧
  (p+1) * (Fintype.card α * M - N) < 4 * M ∧ p * (Fintype.card α * M - N) < 3 * M
end EJRWave

namespace EJRWave
open Finset EJRShared
variable {n m : ℕ}

abbrev Atom (A : Fin n → Finset (Fin m)) := ↥(classes A)

def counts (A : Fin n → Finset (Fin m)) (v : Atom A) : ℕ := (voters A v.val).card

def ballotAt (A : Fin n → Finset (Fin m)) (i : Fin n) : Atom A :=
  ⟨A i, mem_image_of_mem A (mem_univ i)⟩

def backing (A : Fin n → Finset (Fin m)) (c : Fin m) : Edge (Atom A) :=
  (univ.filter fun i => c ∈ A i).image (ballotAt A)

def pool (A : Fin n → Finset (Fin m)) (e : Edge (Atom A)) : Finset (Fin m) :=
  (publicSet A).filter fun c => e.card = 2 ∧ backing A c = e

def caps (A : Fin n → Finset (Fin m)) : Load (Atom A) :=
  fun e => (pool A e).card

lemma caps_good (A : Fin n → Finset (Fin m)) : goodCaps (caps A) := by
  intro e h
  obtain ⟨c, hc⟩ := card_pos.mp (show 0 < (pool A e).card from h)
  exact (mem_filter.mp hc).2.1

lemma counts_sum (A : Fin n → Finset (Fin m)) : (∑ v : Atom A, counts A v) = n := by
  calc
    _ = ∑ V ∈ classes A, (voters A V).card :=
      sum_coe_sort (classes A) (fun V => (voters A V).card)
    _ = (univ : Finset (Fin n)).card := (card_eq_sum_card_image A univ).symm
    _ = n := by simp

lemma backing_card (A : Fin n → Finset (Fin m)) (c : Fin m) :
    (backing A c).card = ((univ.filter fun i => c ∈ A i).image A).card := by
  have inj : Function.Injective (fun v : Atom A => v.val) := Subtype.val_injective
  rw [← card_image_of_injective (backing A c) inj]
  simp only [backing, image_image, Function.comp_def, ballotAt]

lemma mixed_of_wave (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    (two : ∀ c : Fin m, ((univ.filter fun i => c ∈ A i).image A).card ≤ 2)
    {k : ℕ} {x : Load (Atom A)} {W : Finset (Fin m)} (hf : fits (counts A) (caps A) n k x)
    (pay : ∀ v : Atom A, hits x v ≤ (v.val ∩ W).card) : mixed A k W := by
  intro l hl G coh diff
  obtain ⟨i, hi, j, hj, ne⟩ := diff
  let e := G.image (ballotAt A)
  have hG : 1 < e.card := by
    refine one_lt_card.mpr ⟨ballotAt A i, mem_image_of_mem _ hi, ballotAt A j,
      mem_image_of_mem _ hj, ?_⟩
    exact fun h => ne (congrArg (fun v : Atom A => v.val) h)
  have lo : l ≤ caps A e := by
    change l ≤ (pool A e).card
    refine coh.2.trans (card_le_card ?_)
    intro c hc
    have hall := (mem_filter.mp hc).2
    have subp : e ⊆ backing A c := by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
      exact mem_image_of_mem (ballotAt A) (mem_filter.mpr ⟨mem_univ a, hall a ha⟩)
    have sm : (backing A c).card ≤ 2 := (backing_card A c).le.trans (two c)
    have le := card_le_card subp
    have h2 : e.card = 2 := by omega
    have eq : e = backing A c := eq_of_subset_of_card_le subp (by omega)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ c, i, j, ne, hall i hi, hall j hj⟩,
      h2, eq.symm⟩
  have gm : G.card ≤ mass (counts A) e := by
    have sub : G ⊆ e.biUnion (fun v => voters A v.val) := by
      intro a ha
      exact mem_biUnion.mpr ⟨ballotAt A a, mem_image_of_mem _ ha,
        mem_filter.mpr ⟨mem_univ a, rfl⟩⟩
    exact (card_le_card sub).trans card_biUnion_le
  have lq : l ≤ k * mass (counts A) e / n := by
    apply (Nat.le_div_iff_mul_le hn).mpr
    rw [Nat.mul_comm k]
    exact coh.1.trans (Nat.mul_le_mul_right k gm)
  obtain ⟨v, hv, b⟩ := hf.2.1 e (hl.trans lo)
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
  exact ⟨a, ha, ((le_min lo lq).trans b).trans (pay (ballotAt A a))⟩

lemma wave_total {α : Type} [Fintype α] [DecidableEq α] {C x : Load α}
    (good : goodCaps C) (bound : ∀ e, x e ≤ C e) :
    (∑ v : α, hits x v) = 2 * ∑ e : Edge α, x e := by
  unfold hits
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro e _
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  by_cases h : 0 < x e
  · rw [good e (h.trans_le (bound e))]; norm_num
  · have z : x e = 0 := by omega
    rw [z, mul_zero, mul_zero]

lemma cost_of_wave (A : Fin n → Finset (Fin m))
    {k : ℕ} {x : Load (Atom A)} {W : Finset (Fin m)} (hf : fits (counts A) (caps A) n k x)
    (pay : ∀ v : Atom A, hits x v ≤ (v.val ∩ W).card)
    (size : W.card ≤ ∑ e : Edge (Atom A), x e) : cost A k W ≤ k := by
  have deficit : (∑ V ∈ classes A, (need A V k - (V ∩ W).card)) ≤
      ∑ v : Atom A, (k * counts A v / n - hits x v) := by
    rw [← sum_coe_sort (classes A) (fun V => need A V k - (V ∩ W).card)]
    apply sum_le_sum
    intro v _
    have hle : need A v.val k ≤ k * counts A v / n := by
      rw [Nat.mul_comm k]
      exact min_le_left _ _
    exact tsub_le_tsub hle (pay v)
  have budget := hf.2.2
  rw [sum_add_distrib, ← mul_sum, wave_total (caps_good A) hf.1] at budget
  unfold cost
  omega

lemma wave_slots (A : Fin n → Finset (Fin m)) (x : ℕ → Load (Atom A)) (hx : Monotone x)
    (hf : ∀ k, fits (counts A) (caps A) n k (x k)) (e : Edge (Atom A)) :
    ∃ D : ℕ → Finset (Fin m), Monotone D ∧ ∀ k ≤ m,
      D k ⊆ pool A e ∧ (D k).card = x k e := by
  obtain ⟨D, dm, ds⟩ := ejr_camp_slots (fun k => x k e) (fun _ _ h => hx h e)
    (fun _ => ∅) (pool A e) (fun _ _ _ => le_rfl)
  refine ⟨D, dm, ?_⟩
  intro k hk
  obtain ⟨sub, lo, hi⟩ := ds k hk
  have bd : x k e ≤ (pool A e).card := (hf k).1 e
  rw [min_eq_left bd] at lo
  exact ⟨sub, le_antisymm (by simpa using hi) lo⟩

lemma wave_hits (A : Fin n → Finset (Fin m)) (x : Load (Atom A))
    (D : Edge (Atom A) → Finset (Fin m))
    (sub : ∀ e, D e ⊆ pool A e) (cnt : ∀ e, (D e).card = x e) (v : Atom A) :
    hits x v ≤ (v.val ∩ univ.biUnion D).card := by
  let S := (univ : Finset (Edge (Atom A))).filter fun e => v ∈ e
  have dis : (S : Set (Edge (Atom A))).PairwiseDisjoint D := by
    intro e _ f _ ne
    refine disjoint_left.mpr ?_
    intro c ce cf
    exact ne (((mem_filter.mp (sub e ce)).2.2).symm.trans (mem_filter.mp (sub f cf)).2.2)
  have inside : S.biUnion D ⊆ v.val ∩ univ.biUnion D := by
    intro c hc
    obtain ⟨e, he, d⟩ := mem_biUnion.mp hc
    refine mem_inter.mpr ⟨?_, mem_biUnion.mpr ⟨e, mem_univ _, d⟩⟩
    have vh : v ∈ backing A c := by
      rw [(mem_filter.mp (sub e d)).2.2]
      exact (mem_filter.mp he).2
    obtain ⟨a, ha, rfl⟩ := mem_image.mp vh
    exact (mem_filter.mp ha).2
  calc
    hits x v = ∑ e ∈ S, x e := by rw [hits, ← sum_filter]
    _ = ∑ e ∈ S, (D e).card := sum_congr rfl fun e _ => (cnt e).symm
    _ = (S.biUnion D).card := (card_biUnion dis).symm
    _ ≤ _ := card_le_card inside

end EJRWave

open Finset EJRWave

theorem ejr_pair_wave_bridge {n m : ℕ} (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    (two : ∀ c : Fin m, ((univ.filter fun i => c ∈ A i).image A).card ≤ 2) :
    EJRWave.goodCaps (EJRWave.caps A) ∧
    (∑ v : EJRWave.Atom A, EJRWave.counts A v) = n ∧
    (EJRWave.solve (EJRWave.counts A) (EJRWave.caps A) n → EJRShared.plan A) := by
  classical
  refine ⟨caps_good A, counts_sum A, ?_⟩
  rintro ⟨x, hx, hf⟩
  choose D dm ds using wave_slots A x hx hf
  let P (k : ℕ) := (univ : Finset (Edge (Atom A))).biUnion fun e => D e k
  refine ⟨P, ?_, ?_⟩
  · intro j k jk c hc
    obtain ⟨e, he, d⟩ := mem_biUnion.mp hc
    exact mem_biUnion.mpr ⟨e, he, dm e jk d⟩
  intro k hk
  have sub (e) : D e k ⊆ pool A e := (ds e k hk).1
  have cnt (e) : (D e k).card = x k e := (ds e k hk).2
  have pay : ∀ v : Atom A, hits (x k) v ≤ (v.val ∩ P k).card :=
    wave_hits A (x k) (fun e => D e k) sub cnt
  have size : (P k).card ≤ ∑ e : Edge (Atom A), x k e := by
    calc
      _ ≤ ∑ e : Edge (Atom A), (D e k).card := card_biUnion_le
      _ = _ := sum_congr rfl fun e _ => cnt e
  refine ⟨?_, mixed_of_wave A hn two (hf k) pay, cost_of_wave A (hf k) pay size⟩
  intro c hc
  obtain ⟨e, _, d⟩ := mem_biUnion.mp hc
  exact (mem_filter.mp (sub e d)).1
