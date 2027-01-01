import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxPartialReserveInsertion
import AFTD.Kb.GameTheoryEconomics.EfxSlotAccepts
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_injective_reserve_insertion

Topic: fair_division   Node: 16eb3c726f36

Provenance: original. Related work: OP-7, IN-3744. Strengthen efx_partial_reserve_insertion by protecting a distinct good per agent. This allows simultaneous singleton floors on return cycles of free pairs. Compare arXiv:2612.45371, Section 3, and experiment 98315.

For natural numbers n,m let every agent value each good by a nonnegative real number with additive bundle values. Let X be a disjoint partial allocation to n indices, F a subset of the indices, e a member of F, and c a real floor for each agent. Assume every agent i outside F values her assigned bundle at least as much as any bundle of X after any single deletion, including her own bundle. For every z in F suppose there exists a permutation q of the n indices fixing all indices outside F and sending e to z such that for each i in F other than e, bundle X(q(i)) reaches floor c(i) for i and is worth at least every one-good deletion of every bundle in X to i. Fix an injection f from agents into goods. Suppose each agent outside F receives at least her value for her designated good f(i) in X. Then there is a disjoint partial allocation Y in which all agents cover all single deletions at all indices including their own. Every i in F other than e receives at least c(i). Every i outside F and also e receives at least her value for f(i), and additionally either i differs from e and keeps X(i) unchanged or i receives at least as much as she values each original bundle X(j) with j in F.
-/

set_option maxHeartbeats 1600000
namespace EfxTargetPeel
open Finset EfxPeel
variable {n m : ℕ}
variable (u : Fin n → Fin m → ℝ) (X : Menu n m) (F : Finset (Fin n)) (e : Fin n)
variable (f : Fin n → Fin m)

def good (Y : Menu n m) (p : Equiv.Perm (Fin n)) :=
  ok u X F e Y p ∧ ∀ i, p i ∉ F → u i (f i) ≤ v u i (Y (p i))

def locked (Y : Menu n m) (p : Equiv.Perm (Fin n)) :=
  univ.filter fun i => p i ∉ F ∧ Y (p i) = {f i}

lemma reduce (hu : ∀ i g, 0 ≤ u i g) (Y : Menu n m) (p : Equiv.Perm (Fin n))
    (hy : good u X F e f Y p) (b : Fin n) (hb : p b = e) (he : e ∈ F)
    (z : Fin n) (best : ∀ j ∈ F, v u b (X j) ≤ v u b (X z))
    (j : Fin n) (g : Fin m) (hg : g ∈ Y j)
    (lt : v u b (X z) < v u b ((Y j).erase g))
    (pay : u b (f b) ≤ v u b ((Y j).erase g)) :
    ∃ (Z : Menu n m) (q : Equiv.Perm (Fin n)),
      good u X F e f Z q ∧ (∑ k, (Z k).card) < ∑ k, (Y k).card := by
  classical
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
    rw [hy.1.2.1 r h] at le gain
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
  have data (i) (hi : q i ∉ F) : (fits u i (Z (q i)) Z ∧ held u X F e i (Z (q i))) ∧
      u i (f i) ≤ v u i (Z (q i)) := by
    by_cases h : p i = e
    · have ib := p.injective (h.trans hb.symm)
      subst i
      have eq : q b = r := by simp [q,hb]
      rw [eq,atR]
      exact ⟨⟨mono u hu fit sub,Or.inr (fun k hk => (best _ hk).trans gain.le)⟩,
        pay.trans (fit _ _ hg)⟩
    have nr : p i ≠ r := by
      intro H
      apply hi
      simpa [q,H] using he
    have eq : q i = p i := Equiv.swap_apply_of_ne_of_ne h nr
    rw [eq] at hi ⊢
    rw [away _ nr]
    obtain ⟨fit',held'⟩ := hy.1.2.2.2 i hi
    exact ⟨⟨mono u hu fit' sub,held'⟩,hy.2 i hi⟩
  refine ⟨Z,q,⟨⟨fun k => (sub k).trans (hy.1.1 k),fun k hk =>
    (away k (fixed k hk)).trans (hy.1.2.1 k hk),?_,fun i h => (data i h).1⟩,
    fun i h => (data i h).2⟩,?_⟩
  · intro k hk h
    exact show Equiv.swap e r (p k) = k by
      rw [hy.1.2.2.1 k hk h,Equiv.swap_apply_of_ne_of_ne h (fixed k hk)]
  · exact sum_lt_sum (fun k _ => card_le_card (sub k))
      ⟨r,mem_univ _,by rw [atR];exact card_erase_lt_of_mem hx⟩

lemma force (hf : Function.Injective f) (Y : Menu n m) (p : Equiv.Perm (Fin n))
    (hy : good u X F e f Y p) (b : Fin n) (hb : p b = e) (he : e ∈ F)
    (r : Fin n) (hr : r ∉ F) (single : Y r = {f b})
    (fit : fits u b (Y r) Y) (best : ∀ j ∈ F, v u b (X j) ≤ v u b (Y r)) :
    ∃ q : Equiv.Perm (Fin n), good u X F e f Y q ∧
      (locked F f Y p).card < (locked F f Y q).card := by
  let q := p.trans (Equiv.swap e r)
  have qb : q b = r := by simp [q,hb]
  have fixed (k) (hk : k ∈ F) : k ≠ r := fun h => hr (h ▸ hk)
  have data (i) (hi : q i ∉ F) : (fits u i (Y (q i)) Y ∧ held u X F e i (Y (q i))) ∧
      u i (f i) ≤ v u i (Y (q i)) := by
    by_cases h : p i = e
    · have ib := p.injective (h.trans hb.symm)
      subst i
      rw [qb]
      exact ⟨⟨fit, Or.inr best⟩, by simp [single, v, additive_valuation]⟩
    have nr : p i ≠ r := by
      intro H
      apply hi
      simpa [q,H] using he
    have eq : q i = p i := Equiv.swap_apply_of_ne_of_ne h nr
    rw [eq] at hi ⊢
    exact ⟨hy.1.2.2.2 i hi,hy.2 i hi⟩
  refine ⟨q,⟨⟨hy.1.1, hy.1.2.1, ?_, fun i hi => (data i hi).1⟩,
    fun i hi => (data i hi).2⟩, ?_⟩
  · intro k hk h
    exact show Equiv.swap e r (p k) = k by
      rw [hy.1.2.2.1 k hk h,Equiv.swap_apply_of_ne_of_ne h (fixed k hk)]
  apply card_lt_card
  constructor
  · intro i hi
    obtain ⟨_, out, eq⟩ := mem_filter.mp hi
    have ne : p i ≠ e := fun h => out (h.symm ▸ he)
    have nr : p i ≠ r := by
      intro h
      rw [h, single] at eq
      have ib := hf (Finset.singleton_inj.mp eq)
      subst i
      exact ne hb
    have keep : q i = p i := Equiv.swap_apply_of_ne_of_ne ne nr
    exact mem_filter.mpr ⟨mem_univ _, by rw [keep]; exact ⟨out,eq⟩⟩
  · intro sub
    have new : b ∈ locked F f Y q :=
      mem_filter.mpr ⟨mem_univ _, by rw [qb]; exact ⟨hr,single⟩⟩
    exact (mem_filter.mp (sub new)).2.1 (hb.symm ▸ he)

lemma select (hu : ∀ i g, 0 ≤ u i g) (he : e ∈ F) (hf : Function.Injective f)
    (hs : ∀ i, i ∉ F → fits u i (X i) X)
    (hpay : ∀ i, i ∉ F → u i (f i) ≤ v u i (X i)) :
    ∃ (Y : Menu n m) (p : Equiv.Perm (Fin n)) (b z : Fin n) (B : Finset (Fin m)),
      ok u X F e Y p ∧ (∀ i, p i ∉ F → u i (f i) ≤ v u i (Y (p i))) ∧
      p b = e ∧ z ∈ F ∧ fits u b B Y ∧ u b (f b) ≤ v u b B ∧
      (∀ j ∈ F, v u b (X j) ≤ v u b B) ∧
      (B = Y z ∨ (B = {f b} ∧ ∀ j, f b ∉ Y j)) := by
  classical
  let S := univ.filter fun Y => ∃ p, good u X F e f Y p
  have init : X ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _,Equiv.refl _,⟨fun _ => Subset.refl _,
      fun _ _ => rfl,fun _ _ _ => rfl,fun i h => ⟨hs _ h,Or.inl ⟨?_,rfl⟩⟩⟩,hpay⟩
    exact fun eq => h (eq.symm ▸ he)
  obtain ⟨Y,mem,opt⟩ := S.exists_min_image (fun Y => ∑ j, (Y j).card) ⟨X,init⟩
  obtain ⟨p₀,h₀⟩ := (mem_filter.mp mem).2
  let P := univ.filter fun p => good u X F e f Y p
  obtain ⟨p,pm,more⟩ := P.exists_max_image (fun p => (locked F f Y p).card)
    ⟨p₀, mem_filter.mpr ⟨mem_univ _,h₀⟩⟩
  have hp : good u X F e f Y p := (mem_filter.mp pm).2
  let b := p.symm e
  have hb : p b = e := p.apply_symm_apply _
  obtain ⟨z,hz,best⟩ := F.exists_max_image (fun j => v u b (X j)) ⟨e,he⟩
  have bound (j) (x) (hx : x ∈ Y j) (lt : v u b (X z) < v u b ((Y j).erase x)) :
      v u b ((Y j).erase x) < u b (f b) := by
    by_contra! pay
    obtain ⟨Z,q,hq,shrink⟩ := reduce u X F e f hu Y p hp b hb he z best j x hx lt pay
    exact (opt Z (mem_filter.mpr ⟨mem_univ _,q,hq⟩)).not_gt shrink
  by_cases high : u b (f b) ≤ v u b (X z)
  · refine ⟨Y,p,b,z,X z,hp.1,hp.2,hb,hz,?_,high,best,Or.inl (hp.1.2.1 z hz).symm⟩
    intro j x hx
    by_contra! lt
    exact (bound j x hx lt).not_ge (high.trans lt.le)
  have low := lt_of_not_ge high
  have cheap (j) (x) (hx : x ∈ Y j) : v u b ((Y j).erase x) < u b (f b) := by
    rcases le_or_gt (v u b ((Y j).erase x)) (v u b (X z)) with h | h
    · exact h.trans_lt low
    exact bound _ _ hx h
  have cost : v u b {f b} = u b (f b) := by simp [v,additive_valuation]
  have fit : fits u b {f b} Y := by
    intro j x hx
    rw [cost]; exact (cheap j x hx).le
  have big (j) (hj : j ∈ F) : v u b (X j) ≤ v u b {f b} := by
    rw [cost]; exact (best _ hj).trans low.le
  refine ⟨Y,p,b,z,{f b},hp.1,hp.2,hb,hz,fit,cost.ge,big,Or.inr ⟨rfl,?_⟩⟩
  intro r h
  have single : Y r = {f b} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨h,?_⟩
    intro x hx
    by_contra ne
    have sub : ({f b} : Finset (Fin m)) ⊆ (Y r).erase x :=
      singleton_subset_iff.mpr (mem_erase.mpr ⟨Ne.symm ne,h⟩)
    have le : v u b {f b} ≤ v u b ((Y r).erase x) :=
      sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => hu b k)
    rw [cost] at le
    exact (cheap r x hx).not_ge le
  have out : r ∉ F := by
    intro hr
    have le := best r hr
    rw [← hp.1.2.1 _ hr,single,cost] at le
    exact high le
  have fit' : fits u b (Y r) Y := single.symm ▸ fit
  have big' : ∀ j ∈ F, v u b (X j) ≤ v u b (Y r) := single.symm ▸ big
  obtain ⟨q,hq,inc⟩ := force u X F e f hf Y p hp b hb he r out single fit' big'
  exact (more q (mem_filter.mpr ⟨mem_univ _,hq⟩)).not_gt inc

end EfxTargetPeel

open Finset EfxPeel

theorem efx_injective_reserve_insertion {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (X : Fin n → Finset (Fin m)) (hd : is_partial_allocation X)
    (F : Finset (Fin n)) (e : Fin n) (he : e ∈ F) (c : Fin n → ℝ)
    (hs : ∀ i, i ∉ F → ∀ j, ∀ g ∈ X j,
      additive_valuation (u i) ((X j).erase g) ≤ additive_valuation (u i) (X i))
    (hF : ∀ z ∈ F, ∃ q : Equiv.Perm (Fin n), q e = z ∧ (∀ j, j ∉ F → q j = j) ∧
      ∀ i ∈ F, i ≠ e → efx_slot_accepts u c X Finset.univ i (X (q i)))
    (f : Fin n → Fin m) (hf : Function.Injective f)
    (hpay : ∀ i, i ∉ F → u i (f i) ≤ additive_valuation (u i) (X i)) :
    ∃ Y : Fin n → Finset (Fin m), is_partial_allocation Y ∧
      (∀ i j, ∀ g ∈ Y j, additive_valuation (u i) ((Y j).erase g) ≤
        additive_valuation (u i) (Y i)) ∧
      (∀ i ∈ F, i ≠ e → c i ≤ additive_valuation (u i) (Y i)) ∧
      ∀ i, i ∉ F ∨ i = e → u i (f i) ≤ additive_valuation (u i) (Y i) ∧
        ((i ≠ e ∧ Y i = X i) ∨
          ∀ j ∈ F, additive_valuation (u i) (X j) ≤ additive_valuation (u i) (Y i)) := by
  classical
  obtain ⟨Y,p,b,z,B,hp,paid,hb,hz,fit,cost,best,shape⟩ :=
    EfxTargetPeel.select u X F e f hu he hf hs hpay
  obtain ⟨q,hq,fix,matchQ⟩ := hF z hz
  have preserve (j) (hj : j ∈ F) : q j ∈ F := by
    by_contra hn
    have h : q j = j := q.injective (fix _ hn)
    exact hn (h.symm ▸ hj)
  let r := p.trans q
  have rb : r b = z := by simp [r,hb,hq]
  let W := Function.update (fun i => Y (r i)) b B
  have wb : W b = B := Function.update_self _ _ _
  have away (i) (hi : i ≠ b) : W i = Y (r i) := Function.update_of_ne hi _ _
  have dj (i j) (h : i ≠ j) : Disjoint (Y (r i)) (Y (r j)) :=
    (hd _ _ (r.injective.ne h)).mono (hp.1 _) (hp.1 _)
  have db (i) (hi : i ≠ b) : Disjoint (W b) (W i) := by
    rw [wb,away _ hi]
    rcases shape with h | ⟨h,unused⟩
    · rw [h, ← rb]; exact dj b i hi.symm
    · rw [h]; exact disjoint_singleton_left.mpr (unused _)
  have assigned (i) (hi : i ∈ F) (ne : i ≠ e) : W i = X (q i) := by
    have ib : i ≠ b := by
      intro h
      exact ne ((hp.2.2.1 i hi ne).symm.trans ((congrArg p h).trans hb))
    rw [away _ ib, show r i = q i by simp [r,hp.2.2.1 i hi ne],hp.2.1 _ (preserve _ hi)]
  have data (i) (hi : i ∉ F ∨ i = e) : fits u i (W i) Y ∧
      u i (f i) ≤ v u i (W i) ∧ held u X F e i (W i) := by
    by_cases h : p i ∈ F
    · have eq : p i = e := by
        by_contra hn
        have back : p i = i := p.injective (hp.2.2.1 (p i) h hn)
        rcases hi with out|rfl
        · exact out (back ▸ h)
        exact hn back
      have ib := p.injective (eq.trans hb.symm)
      subst i
      rw [wb]
      exact ⟨fit,cost,Or.inr best⟩
    have ib : i ≠ b := fun eq => h (((congrArg p eq).trans hb).symm ▸ he)
    have eq : r i = p i := fix _ h
    rw [away _ ib,eq]
    obtain ⟨ok',held'⟩ := hp.2.2.2 i h
    exact ⟨ok',paid i h,held'⟩
  have covered (i) : fits u i (W i) Y := by
    by_cases h : i ∉ F ∨ i = e
    · exact (data i h).1
    push Not at h
    rw [assigned _ h.1 h.2]
    exact mono u hu (fun j => (matchQ _ h.1 h.2).2 j (mem_univ _)) hp.1
  refine ⟨W,?_,?_,?_,fun i hi => (data i hi).2⟩
  · intro i j ne
    by_cases hi : i = b
    · subst i; exact db _ ne.symm
    by_cases hj : j = b
    · subst j; exact (db _ ne).symm
    rw [away _ hi,away _ hj]
    exact dj i j ne
  · intro i j g hg
    by_cases hj : j = b
    · subst j
      rw [wb] at hg ⊢
      rcases shape with h | ⟨h,-⟩
      · rw [h] at hg ⊢; exact covered i z g hg
      rw [h] at hg ⊢
      have hg' := mem_singleton.mp hg
      subst g
      simp only [erase_singleton,additive_valuation,sum_empty]
      exact sum_nonneg (fun k _ => hu i k)
    rw [away _ hj] at hg ⊢
    exact covered i _ g hg
  · intro i hi ne
    rw [assigned i hi ne]
    exact (matchQ _ hi ne).1
