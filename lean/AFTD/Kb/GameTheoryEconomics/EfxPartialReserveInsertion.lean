import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxSlotAccepts

/-!
# efx_partial_reserve_insertion

Topic: fair_division   Node: ea2dbbb67194

Provenance: helper lemma. OP-7, IN-3640. Insertion step for the terminal partition of the partial replacement barrier. Compare the vacancy and witness definitions in arXiv:2612.45371, Sections 3 and 4.

For nonnegative additive values take disjoint slots X, a set F of reserved indices and e in F. Every row outside F covers every one-good deletion from all slots with its own bundle. For every choice z in F there is a permutation fixing the complement of F and sending e to z, under which each row of F other than e receives at least its floor and covers every deletion from the original slots. Then there are disjoint subbundles Y of X, unchanged on F, and a permutation p such that every assigned row covers every deletion from Y. Each row of F other than e is assigned within F at its floor or higher. Each remaining row, including e, either is different from e and gets its own original bundle unchanged, or values its assignment at least as much as every original bundle of F.
-/

set_option maxHeartbeats 1600000
namespace EfxPeel
open Finset
variable {n m : ℕ}
abbrev Menu (n m : ℕ) := Fin n → Finset (Fin m)
variable (u : Fin n → Fin m → ℝ) (X : Menu n m) (F : Finset (Fin n)) (e : Fin n)
abbrev v (i : Fin n) := additive_valuation (u i)
def fits (i : Fin n) (B : Finset (Fin m)) (Y : Menu n m) :=
  ∀ j, ∀ g ∈ Y j, v u i ((Y j).erase g) ≤ v u i B
def held (i : Fin n) (B : Finset (Fin m)) :=
  (i ≠ e ∧ B = X i) ∨ (∀ j ∈ F, v u i (X j) ≤ v u i B)
def ok (Y : Menu n m) (p : Equiv.Perm (Fin n)) :=
  (∀ j, Y j ⊆ X j) ∧ (∀ j ∈ F, Y j = X j) ∧
  (∀ j ∈ F, j ≠ e → p j = j) ∧
  ∀ i, p i ∉ F → fits u i (Y (p i)) Y ∧ held u X F e i (Y (p i))
lemma mono (hu : ∀ i g, 0 ≤ u i g) {Y Z : Menu n m} {i B} (h : fits u i B Y)
    (s : ∀ j, Z j ⊆ Y j) : fits u i B Z := by
  intro j g hg
  exact le_trans (sum_le_sum_of_subset_of_nonneg (erase_subset_erase g (s j))
    (fun k _ _ => hu i k)) (h j g (s j hg))

lemma reduce (hu : ∀ i g, 0 ≤ u i g) (Y : Menu n m) (p : Equiv.Perm (Fin n))
    (hy : ok u X F e Y p) (b : Fin n) (hb : p b = e) (he : e ∈ F)
    (z : Fin n) (hz : z ∈ F) (best : ∀ j ∈ F, v u b (X j) ≤ v u b (X z))
    (bad : ¬ fits u b (X z) Y) :
    ∃ (Z : Menu n m) (q : Equiv.Perm (Fin n)), ok u X F e Z q ∧ (∑ j, (Z j).card) < ∑ j, (Y j).card := by
  classical
  unfold fits at bad
  push Not at bad
  obtain ⟨j,g,hg,lt⟩ := bad
  let D := univ.filter fun a : Fin n × Fin m => a.2 ∈ Y a.1
  obtain ⟨⟨r,x⟩,mem,opt⟩ := D.exists_max_image
    (fun a => v u b ((Y a.1).erase a.2)) ⟨(j,g),mem_filter.mpr ⟨mem_univ _,hg⟩⟩
  have hx : x ∈ Y r := (mem_filter.mp mem).2
  have fit : fits u b ((Y r).erase x) Y :=
    fun k t ht => opt (k,t) (mem_filter.mpr ⟨mem_univ _,ht⟩)
  have gain : v u b (X z) < v u b ((Y r).erase x) := lt.trans_le (fit _ _ hg)
  have hr : r ∉ F := by
    intro h
    have le : v u b ((Y r).erase x) ≤ v u b (Y r) :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun k _ _ => hu b k)
    rw [hy.2.1 r h] at le gain
    exact (not_lt_of_ge (le.trans (best r h))) gain
  let Z := Function.update Y r ((Y r).erase x)
  let q := p.trans (Equiv.swap e r)
  have atR : Z r = (Y r).erase x := Function.update_self _ _ _
  have away (k) (hk : k ≠ r) : Z k = Y k := Function.update_of_ne hk _ _
  have sub (k) : Z k ⊆ Y k := by
    by_cases h : k = r
    · subst k; rw [atR]; exact erase_subset _ _
    rw [away _ h]
  have fixed (k) (hk : k ∈ F) : k ≠ r := fun h => hr (h ▸ hk)
  refine ⟨Z,q,⟨fun k => (sub k).trans (hy.1 k),fun k hk =>
    (away k (fixed k hk)).trans (hy.2.1 k hk),?_,?_⟩,?_⟩
  · intro k hk h
    exact show Equiv.swap e r (p k) = k by
      rw [hy.2.2.1 k hk h,Equiv.swap_apply_of_ne_of_ne h (fixed k hk)]
  · intro i hi
    by_cases h : p i = e
    · have ib := p.injective (h.trans hb.symm)
      subst i
      have eq : q b = r := by simp [q,hb]
      rw [eq,atR]
      exact ⟨mono u hu fit sub,Or.inr (fun k hk => (best _ hk).trans gain.le)⟩
    have nr : p i ≠ r := by
      intro H
      apply hi
      simpa [q,H] using he
    have eq : q i = p i := Equiv.swap_apply_of_ne_of_ne h nr
    rw [eq] at hi ⊢
    rw [away _ nr]
    obtain ⟨fit',held'⟩ := hy.2.2.2 i hi
    exact ⟨mono u hu fit' sub,held'⟩
  · exact sum_lt_sum (fun k _ => card_le_card (sub k))
      ⟨r,mem_univ _,by rw [atR];exact card_erase_lt_of_mem hx⟩
end EfxPeel
open Finset EfxPeel

theorem efx_partial_reserve_insertion {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (X : Fin n → Finset (Fin m)) (hd : is_partial_allocation X)
    (F : Finset (Fin n)) (e : Fin n) (he : e ∈ F) (f : Fin n → ℝ)
    (hs : ∀ i, i ∉ F → ∀ j, ∀ g ∈ X j,
      additive_valuation (u i) ((X j).erase g) ≤ additive_valuation (u i) (X i))
    (hF : ∀ z ∈ F, ∃ q : Equiv.Perm (Fin n), q e = z ∧ (∀ j, j ∉ F → q j = j) ∧
      ∀ i ∈ F, i ≠ e → efx_slot_accepts u f X Finset.univ i (X (q i))) :
    ∃ (Y : Fin n → Finset (Fin m)) (p : Equiv.Perm (Fin n)),
      is_partial_allocation Y ∧ (∀ j, Y j ⊆ X j) ∧ (∀ j ∈ F, Y j = X j) ∧
      (∀ i j, ∀ g ∈ Y j, additive_valuation (u i) ((Y j).erase g) ≤
        additive_valuation (u i) (Y (p i))) ∧
      (∀ i ∈ F, i ≠ e → p i ∈ F ∧ f i ≤ additive_valuation (u i) (Y (p i))) ∧
      ∀ i, i ∉ F ∨ i = e → (i ≠ e ∧ Y (p i) = X i) ∨
        ∀ j ∈ F, additive_valuation (u i) (X j) ≤ additive_valuation (u i) (Y (p i)) := by
  classical
  let S := univ.filter fun Y => ∃ p, ok u X F e Y p
  have init : X ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _,Equiv.refl _,fun _ => Subset.refl _,fun _ _ => rfl,
      fun _ _ _ => rfl,fun i h => ⟨hs _ h,Or.inl ⟨?_,rfl⟩⟩⟩
    exact fun eq => h (eq.symm ▸ he)
  obtain ⟨Y,mem,opt⟩ := S.exists_min_image (fun Y => ∑ j, (Y j).card) ⟨X,init⟩
  obtain ⟨p,hp⟩ := (mem_filter.mp mem).2
  let b := p.symm e
  have hb : p b = e := p.apply_symm_apply _
  obtain ⟨z,hz,best⟩ := F.exists_max_image (fun j => v u b (X j)) ⟨e,he⟩
  have fit : fits u b (X z) Y := by
    by_contra bad
    obtain ⟨Z,q,hq,lt⟩ := reduce u X F e hu Y p hp b hb he z hz best bad
    exact not_lt_of_ge (opt Z (mem_filter.mpr ⟨mem_univ _,q,hq⟩)) lt
  obtain ⟨q,hq,fix,matchQ⟩ := hF z hz
  have preserve (j) (hj : j ∈ F) : q j ∈ F := by
    by_contra hn
    have h : q j = j := q.injective (fix _ hn)
    exact hn (h.symm ▸ hj)
  let r := p.trans q
  have assigned (i) (hi : i ∈ F) (ne : i ≠ e) : r i = q i := by
    simp only [r,Equiv.trans_apply,hp.2.2.1 i hi ne]
  have data (i) (hi : i ∉ F ∨ i = e) : fits u i (Y (r i)) Y ∧ held u X F e i (Y (r i)) := by
    by_cases h : p i ∈ F
    · have eq : p i = e := by
        by_contra hn
        have back : p i = i := p.injective (hp.2.2.1 (p i) h hn)
        rcases hi with out|rfl
        · exact out (back ▸ h)
        exact hn back
      have ib := p.injective (eq.trans hb.symm)
      subst i
      have rb : r b = z := by simp [r,hb,hq]
      rw [rb,hp.2.1 _ hz]
      exact ⟨fit,Or.inr best⟩
    have eq : r i = p i := fix _ h
    rw [eq]
    exact hp.2.2.2 _ h
  refine ⟨Y,r,fun i j ne => (hd _ _ ne).mono (hp.1 i) (hp.1 j),hp.1,hp.2.1,?_,?_,
    fun i h => (data i h).2⟩
  · intro i
    by_cases h : i ∉ F ∨ i = e
    · exact (data i h).1
    push Not at h
    rw [assigned _ h.1 h.2,hp.2.1 _ (preserve _ h.1)]
    exact mono u hu (fun j => (matchQ _ h.1 h.2).2 j (mem_univ _)) hp.1
  intro i hi ne
  rw [assigned i hi ne,hp.2.1 _ (preserve _ hi)]
  exact ⟨preserve _ hi,(matchQ i hi ne).1⟩
