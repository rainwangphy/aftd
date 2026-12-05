import AFTD.Prelude
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight

/-!
# uniform_transversal_weight_injective_relabel

Topic: combinatorics   Node: f0c33052e7a1

Provenance: helper lemma. Relabeling lemma for support decomposition toward arXiv:2612.00371v1, Conjecture 8.2.

Injectively renaming the colors of every row preserves the minimal-transversal weight, for every finite family and weight parameter.
-/

def uniform_transversal_weight_injective_relabel_pre
    {V W : Type*} [Fintype V] [DecidableEq W] (f : V → W) (T' : Finset W) : Finset V :=
  Finset.univ.filter (fun v => f v ∈ T')

theorem uniform_transversal_weight_injective_relabel_mem_pre
    {V W : Type*} [Fintype V] [DecidableEq W] (f : V → W) (T' : Finset W) (v : V) :
    v ∈ uniform_transversal_weight_injective_relabel_pre f T' ↔ f v ∈ T' := by
  simp [uniform_transversal_weight_injective_relabel_pre]

theorem uniform_transversal_weight_injective_relabel_image_pre_subset
    {V W : Type*} [Fintype V] [DecidableEq W] (f : V → W) (T' : Finset W) :
    (uniform_transversal_weight_injective_relabel_pre f T').image f ⊆ T' := by
  intro w hw
  rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
  rw [uniform_transversal_weight_injective_relabel_mem_pre] at hv
  exact hv

theorem uniform_transversal_weight_injective_relabel_hits_pre
    {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    (F : Finset (Finset V)) (f : V → W) (T' : Finset W)
    (h : ∀ B ∈ F.image (fun E => E.image f), (T' ∩ B).Nonempty) :
    ∀ B ∈ F, ((uniform_transversal_weight_injective_relabel_pre f T') ∩ B).Nonempty := by
  intro B hB
  have h1 := h (B.image f) (Finset.mem_image_of_mem _ hB)
  rcases h1 with ⟨w, hw⟩
  rw [Finset.mem_inter] at hw
  rcases Finset.mem_image.mp hw.2 with ⟨v, hv, rfl⟩
  refine ⟨v, ?_⟩
  rw [Finset.mem_inter, uniform_transversal_weight_injective_relabel_mem_pre]
  exact ⟨hw.1, hv⟩

theorem uniform_transversal_weight_injective_relabel_image_hits_iff
    {V W : Type*} [DecidableEq V] [DecidableEq W]
    (F : Finset (Finset V)) (f : V → W) (hf : Function.Injective f) (T : Finset V) :
    (∀ B ∈ F.image (fun E => E.image f), (T.image f ∩ B).Nonempty) ↔
      (∀ B ∈ F, (T ∩ B).Nonempty) := by
  constructor
  · intro h B hB
    have h1 := h (B.image f) (Finset.mem_image_of_mem _ hB)
    rw [← Finset.image_inter _ _ hf] at h1
    rwa [Finset.image_nonempty] at h1
  · intro h B hB
    rcases Finset.mem_image.mp hB with ⟨B₀, hB₀, rfl⟩
    rw [← Finset.image_inter _ _ hf, Finset.image_nonempty]
    exact h B₀ hB₀

theorem uniform_transversal_weight_injective_relabel_pre_ssubset
    {V W : Type*} [Fintype V] [DecidableEq W]
    (f : V → W) (hf : Function.Injective f) {T : Finset V} {U' : Finset W}
    (h : U' ⊂ T.image f) :
    uniform_transversal_weight_injective_relabel_pre f U' ⊂ T := by
  have hsub : uniform_transversal_weight_injective_relabel_pre f U' ⊆ T := by
    intro v hv
    rw [uniform_transversal_weight_injective_relabel_mem_pre] at hv
    have := h.subset hv
    rcases Finset.mem_image.mp this with ⟨x, hx, hfx⟩
    exact (hf hfx) ▸ hx
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
  intro heq
  have h_img : T.image f ⊆ U' := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
    have hv_pre : v ∈ uniform_transversal_weight_injective_relabel_pre f U' := heq ▸ hv
    rwa [uniform_transversal_weight_injective_relabel_mem_pre] at hv_pre
  exact h.not_subset h_img

theorem uniform_transversal_weight_injective_relabel_image_pre_eq
    {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    (F : Finset (Finset V)) (f : V → W) (hf : Function.Injective f) (T' : Finset W)
    (h_hits : ∀ B ∈ F.image (fun E => E.image f), (T' ∩ B).Nonempty)
    (h_min : ∀ U' ⊂ T', ¬ ∀ B ∈ F.image (fun E => E.image f), (U' ∩ B).Nonempty) :
    (uniform_transversal_weight_injective_relabel_pre f T').image f = T' := by
  have hsub := uniform_transversal_weight_injective_relabel_image_pre_subset f T'
  by_contra hne
  have hssub := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
  have h_hits_pre := uniform_transversal_weight_injective_relabel_hits_pre F f T' h_hits
  have h_hits_img := (uniform_transversal_weight_injective_relabel_image_hits_iff F f hf _).mpr h_hits_pre
  exact h_min _ hssub h_hits_img

theorem uniform_transversal_weight_injective_relabel
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (s : ℕ) (F : Finset (Finset V)) (f : V → W) (hf : Function.Injective f) :
    uniform_minimal_transversal_weight s (F.image (fun E => E.image f)) =
      uniform_minimal_transversal_weight s F := by
  dsimp [uniform_minimal_transversal_weight]
  symm
  apply Finset.sum_bij (fun T _ => T.image f)
  · intro T hT
    rw [Finset.mem_filter] at hT ⊢
    rcases hT with ⟨-, h_hits, h_min⟩
    refine ⟨Finset.mem_univ _, (uniform_transversal_weight_injective_relabel_image_hits_iff F f hf T).mpr h_hits, ?_⟩
    intro U' hU' hU'_hits
    have h_ssub := uniform_transversal_weight_injective_relabel_pre_ssubset f hf hU'
    have h_pre_hits := uniform_transversal_weight_injective_relabel_hits_pre F f U' hU'_hits
    exact h_min (uniform_transversal_weight_injective_relabel_pre f U') h_ssub h_pre_hits
  · intro T₁ _ T₂ _ hEq
    exact Finset.image_injective hf hEq
  · intro T' hT'
    rw [Finset.mem_filter] at hT'
    rcases hT' with ⟨-, h_hits, h_min⟩
    refine ⟨uniform_transversal_weight_injective_relabel_pre f T', ?_,
      uniform_transversal_weight_injective_relabel_image_pre_eq F f hf T' h_hits h_min⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, uniform_transversal_weight_injective_relabel_hits_pre F f T' h_hits, ?_⟩
    intro U hU hU_hits
    have hU_img_hits := (uniform_transversal_weight_injective_relabel_image_hits_iff F f hf U).mpr hU_hits
    have hU_ssub : U.image f ⊂ T' := by
      rw [← uniform_transversal_weight_injective_relabel_image_pre_eq F f hf T' h_hits h_min]
      rwa [Finset.image_ssubset_image hf]
    exact h_min (U.image f) hU_ssub hU_img_hits
  · intro T _
    rw [Finset.card_image_of_injective T hf]
