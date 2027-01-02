import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxOffersCharityBound
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_offer_reserved_bundle

Topic: fair_division   Node: 6cd27c4fd41a

Provenance: helper lemma. IN-4034, OP-7. Step 84 and efx_rotate_for_deletion. Compare https://hexagonmath.org/pdf/2612.11073v1#page=3 on universally small goods, arXiv:2612.45371 Section 4 on payments and arXiv:2102.10654 Section 4 on charity. See state/campaigns/efx_additive_exists_of_five_le/walk.md and experiments 103025 and 103056.

Let U be an unallocated pool of r ≤ n−3 goods, and let the initial disjoint allocation cover everything outside U. All agents except s hold r goods. Agent s holds a nonempty bundle of fewer than r goods. In every row the initial payment covers every set of fewer than r goods in the full market. Then there is a depth-one start, meaning a charity EFX allocation leaving 1 to n−3 goods each of which can be inserted separately.
-/

set_option maxHeartbeats 1400000
set_option maxHeartbeats 1400000
namespace EfxPairPool
open Finset EfxTwin

/-- Preserve bundle sizes and utility floors while keeping D in the unassigned pool.
At a maximum every agent weakly prefers each held good to each unassigned one. -/
lemma optimize {m n : ℕ} (u : Fin n → Fin m → ℝ) (X : Fin n → Bag m) (U D : Bag m)
    (dis : is_partial_allocation X) (free : ∀ i, Disjoint U (X i))
    (full : ∀ g, g ∈ U ∨ ∃ i, g ∈ X i) (sub : D ⊆ U)
    (low : ∀ i, ∀ x ∈ X i, ∀ g ∈ D, u i g ≤ u i x) :
    ∃ (Y : Fin n → Bag m) (P : Bag m), is_partial_allocation Y ∧
      (∀ i, Disjoint P (Y i)) ∧ (∀ g, g ∈ P ∨ ∃ i, g ∈ Y i) ∧
      (∀ i, (Y i).card = (X i).card) ∧ P.card = U.card ∧
      (∀ i, EfxTwin.V (u i) (X i) ≤ EfxTwin.V (u i) (Y i)) ∧
      (∀ i, ∀ x ∈ Y i, ∀ g ∈ P, u i g ≤ u i x) ∧ D ⊆ P := by
  classical
  let valid (Y : Fin n → Bag m) (P : Bag m) :=
    is_partial_allocation Y ∧ (∀ i, Disjoint P (Y i)) ∧
    (∀ g, g ∈ P ∨ ∃ i, g ∈ Y i) ∧ (∀ i, (Y i).card = (X i).card) ∧
    P.card = U.card ∧ (∀ i, EfxTwin.V (u i) (X i) ≤ EfxTwin.V (u i) (Y i)) ∧
    (∀ i, ∀ x ∈ Y i, ∀ g ∈ D, u i g ≤ u i x) ∧ D ⊆ P
  let F := univ.filter fun Y => ∃ P, valid Y P
  have init : X ∈ F :=
    mem_filter.mpr ⟨mem_univ _, U, dis, free, full, fun _ => rfl, rfl, fun _ => le_rfl, low, sub⟩
  obtain ⟨Y, hy, top⟩ := F.exists_max_image (fun Z => ∑ i, EfxTwin.V (u i) (Z i)) ⟨X, init⟩
  obtain ⟨P, sep, spare, cover, size, count, pay, bound, locked⟩ := (mem_filter.mp hy).2
  refine ⟨Y, P, sep, spare, cover, size, count, pay, ?_, locked⟩
  intro i x hx g hg
  by_contra! gt
  have gd : g ∉ D := fun h => gt.not_ge (bound i x hx g h)
  have xp : x ∉ P := fun h => disjoint_left.mp (spare i) h hx
  have gy (j) : g ∉ Y j := disjoint_left.mp (spare j) hg
  let Z := fun j => if j = i then insert g ((Y i).erase x) else Y j
  let R := insert x (P.erase g)
  have zi : Z i = insert g ((Y i).erase x) := if_pos rfl
  have rest (j) (ne : j ≠ i) : Z j = Y j := if_neg ne
  have gn : g ∉ (Y i).erase x := fun h => gy i (mem_of_mem_erase h)
  have gain : EfxTwin.V (u i) (Y i) < EfxTwin.V (u i) (Z i) := by
    unfold EfxTwin.V additive_valuation
    rw [zi, sum_insert gn, ← add_sum_erase (Y i) (u i) hx]
    exact add_lt_add_left gt _
  have apart (j) (ne : j ≠ i) : Disjoint (Z i) (Z j) := by
    rw [zi, rest j ne]
    refine disjoint_left.mpr fun a ha hj => ?_
    rcases mem_insert.mp ha with rfl | h
    · exact gy j hj
    exact disjoint_left.mp (sep i j ne.symm) (mem_of_mem_erase h) hj
  have dz : is_partial_allocation Z := by
    intro j k jk
    by_cases a : j = i
    · subst j
      exact apart k jk.symm
    by_cases b : k = i
    · subst k
      exact (apart j jk).symm
    rw [rest j a, rest k b]
    exact sep j k jk
  have fr (j) : Disjoint R (Z j) := by
    refine disjoint_left.mpr fun a ha hj => ?_
    by_cases e : j = i
    · rw [e, zi] at hj
      rcases mem_insert.mp hj with rfl | h
      · rcases mem_insert.mp ha with rfl | h
        · exact xp hg
        exact (mem_erase.mp h).1 rfl
      rcases mem_insert.mp ha with rfl | h'
      · exact (mem_erase.mp h).1 rfl
      exact disjoint_left.mp (spare i) (mem_of_mem_erase h') (mem_of_mem_erase h)
    rw [rest j e] at hj
    rcases mem_insert.mp ha with rfl | h
    · exact disjoint_left.mp (sep i j (Ne.symm e)) hx hj
    exact disjoint_left.mp (spare j) (mem_of_mem_erase h) hj
  have all (a) : a ∈ R ∨ ∃ j, a ∈ Z j := by
    by_cases ag : a = g
    · exact Or.inr ⟨i, by rw [ag, zi]; exact mem_insert_self _ _⟩
    by_cases ax : a = x
    · exact Or.inl (mem_insert.mpr (Or.inl ax))
    rcases cover a with ha | ⟨j, hj⟩
    · exact Or.inl (mem_insert_of_mem (mem_erase.mpr ⟨ag, ha⟩))
    refine Or.inr ⟨j, ?_⟩
    by_cases e : j = i
    · subst j
      rw [zi]
      exact mem_insert_of_mem (mem_erase.mpr ⟨ax, hj⟩)
    rw [rest j e]
    exact hj
  have sz (j) : (Z j).card = (X j).card := by
    by_cases e : j = i
    · subst j
      rw [zi, card_insert_of_notMem gn, card_erase_add_one hx, size i]
    rw [rest j e, size j]
  have cnt : R.card = U.card := by
    have xn : x ∉ P.erase g := fun h => xp (mem_of_mem_erase h)
    unfold R
    rw [card_insert_of_notMem xn, card_erase_add_one hg, count]
  have weak (j) : EfxTwin.V (u j) (Y j) ≤ EfxTwin.V (u j) (Z j) := by
    by_cases e : j = i
    · subst j
      exact gain.le
    rw [rest j e]
  have fixed : D ⊆ R := fun a ha =>
    mem_insert_of_mem (mem_erase.mpr ⟨fun e => gd (e ▸ ha), locked ha⟩)
  have lo (j) (a) (ha : a ∈ Z j) (b) (hb : b ∈ D) : u j b ≤ u j a := by
    by_cases e : j = i
    · subst j
      rw [zi] at ha
      rcases mem_insert.mp ha with rfl | h
      · exact (bound i x hx b hb).trans gt.le
      exact bound i a (mem_of_mem_erase h) b hb
    rw [rest j e] at ha
    exact bound j a ha b hb
  have yz : Z ∈ F := mem_filter.mpr
    ⟨mem_univ _, R, dz, fr, all, sz, cnt, fun j => (pay j).trans (weak j), lo, fixed⟩
  exact (top Z yz).not_gt (sum_lt_sum (fun j _ => weak j) ⟨i, mem_univ _, gain⟩)

end EfxPairPool

namespace EfxPairPool
open EfxTwin Finset
variable {n m r : ℕ} {u : Fin n → Fin m → ℝ} {X : Fin n → Bag m} {s : Fin n} {U : Bag m}

lemma compare (v : Fin m → ℝ) (A B : Bag m) (eq : A.card = B.card)
    (dom : ∀ a ∈ A, ∀ b ∈ B, v b ≤ v a) : EfxTwin.V v B ≤ EfxTwin.V v A := by
  by_cases h : B.Nonempty
  · obtain ⟨x,hx,big⟩ := B.exists_max_image v h
    have t := sum_le_card_nsmul B v (v x) big
    rw [← eq] at t
    exact t.trans (card_nsmul_le_sum A v (v x) (fun a ha => dom a ha x hx))
  have e : B = ∅ := not_nonempty_iff_eq_empty.mp h
  have a : A = ∅ := card_eq_zero.mp (by rw [eq,e,card_empty])
  rw [e,a]

lemma base (sz : ∀ i, (X i).card ≤ r)
    (pay : ∀ i T, (T : Bag m).card < r → EfxTwin.V (u i) T ≤ EfxTwin.V (u i) (X i)) :
    ∀ i j, i ≠ j → Pass (u i) (X i) (X j) := by
  intro i j _ x hx
  exact pay i _ ((card_erase_lt_of_mem hx).trans_le (sz j))

lemma release (u : Fin n → Fin m → ℝ) (X : Fin n → Bag m) (P : Bag m) (s : Fin n)
    (dis : is_partial_allocation X) (free : ∀ i, Disjoint P (X i))
    (full : ∀ g, g ∈ P ∨ ∃ i, g ∈ X i)
    (dom : ∀ i, ∀ x ∈ X i, ∀ g ∈ P, u i g ≤ u i x)
    (gain : EfxTwin.V (u s) (X s) ≤ EfxTwin.V (u s) P) :
    ∃ (Y : Fin n → Bag m) (U : Bag m), is_partial_allocation Y ∧
      (∀ i, Disjoint U (Y i)) ∧ (∀ g, g ∈ U ∨ ∃ i, g ∈ Y i) ∧
      (∀ i, i ≠ s → (Y i).card = (X i).card) ∧ Y s = P ∧ U.card = (X s).card ∧
      (∀ i, EfxTwin.V (u i) (X i) ≤ EfxTwin.V (u i) (Y i)) ∧
      (∀ i, i ≠ s → ∀ x ∈ Y i, ∀ g ∈ P ∪ U, u i g ≤ u i x) := by
  classical
  let Z (i) := if i = s then (∅ : Bag m) else X i
  have sub (i) : Z i ⊆ X i := by unfold Z; split <;> simp
  have hz (i) (hi : i ≠ s) : Z i = X i := if_neg hi
  have apart (i) : Disjoint (P ∪ X s) (Z i) := by
    by_cases hi : i = s
    · simp [hi,Z]
    exact disjoint_union_left.mpr ⟨(free i).mono_right (sub i),(dis s i (Ne.symm hi)).mono_right (sub i)⟩
  have all (g) : g ∈ P ∪ X s ∨ ∃ i, g ∈ Z i := by
    rcases full g with h|⟨i,h⟩
    · exact .inl (mem_union_left _ h)
    by_cases hi : i = s
    · subst i
      exact .inl (mem_union_right _ h)
    exact .inr ⟨i,by rwa [hz i hi]⟩
  obtain ⟨W,D,dw,fd,cov,wc,dc,rich,low,pd⟩ :=
    optimize u Z (P ∪ X s) P (fun i j ne => (dis _ _ ne).mono (sub i) (sub j)) apart all
      subset_union_left (fun i x hx => dom i _ (sub i hx))
  have ws : W s = ∅ := card_eq_zero.mp (by simp [wc,Z])
  let Y i := if i = s then P else W i
  have yr (i) (hi : i ≠ s) : Y i = W i := if_neg hi
  have ys : Y s = P := if_pos rfl
  refine ⟨Y,D \ P,?_,?_,?_,?_,ys,?_,?_,?_⟩
  · intro i j ne
    by_cases a : i = s
    · subst i
      rw [ys,yr j ne.symm]
      exact (fd j).mono_left pd
    rw [yr i a]
    by_cases b : j = s
    · subst j
      rw [ys]
      exact ((fd i).mono_left pd).symm
    rw [yr j b]
    exact dw _ _ ne
  · intro i
    by_cases a : i = s
    · subst i
      rw [ys]
      exact disjoint_left.mpr fun _ h t => (mem_sdiff.mp h).2 t
    rw [yr i a]
    exact (fd i).mono_left sdiff_subset
  · intro g
    rcases cov g with h|⟨i,h⟩
    · by_cases m : g ∈ P
      · exact .inr ⟨s,by rwa [ys]⟩
      exact .inl (mem_sdiff.mpr ⟨h,m⟩)
    have ne : i ≠ s := by intro e; simp [e,ws] at h
    exact .inr ⟨i,by rwa [yr i ne]⟩
  · intro i hi
    rw [yr i hi,wc,hz i hi]
  · rw [card_sdiff_of_subset pd,dc,card_union_of_disjoint (free s)]
    omega
  · intro i
    by_cases a : i = s
    · subst i
      rwa [ys]
    rw [yr i a,← hz i a]
    exact rich i
  intro i hi
  rw [yr i hi]
  exact fun x hx g hg => low i x hx g ((union_subset pd sdiff_subset) hg)

end EfxPairPool
open Finset EfxTwin EfxPairPool EfxDepth

theorem efx_offer_reserved_bundle {n m r : ℕ} (u : Fin n → Fin m → ℝ)
    (X : Fin n → Bag m) (U : Bag m) (s : Fin n)
    (dis : is_partial_allocation X) (free : ∀ i, Disjoint U (X i))
    (full : ∀ g, g ∈ U ∨ ∃ i, g ∈ X i) (size : ∀ i, i ≠ s → (X i).card = r)
    (small : (X s).card < r) (pos : 0 < (X s).card) (count : U.card = r)
    (cap : r ≤ n - 3)
    (pay : ∀ i T, (T : Bag m).card < r → EfxTwin.V (u i) T ≤ EfxTwin.V (u i) (X i)) :
    EfxDepth.Start u 1 := by
  classical
  obtain ⟨Y,P,dy,fp,cp,sy,sp,rich,dom,_⟩ :=
    EfxPairPool.optimize u X U ∅ dis free full (empty_subset _) (by simp)
  have sy' (i) (ne : i ≠ s) : (Y i).card = r := (sy i).trans (size i ne)
  have py (i T) (t : (T : Bag m).card < r) := (pay i T t).trans (rich i)
  by_cases high : EfxTwin.V (u s) P ≤ EfxTwin.V (u s) (Y s)
  · have b (i) : (Y i).card ≤ r := by
      by_cases e : i = s
      · rw [e,sy]
        exact small.le
      exact (sy' i e).le
    refine ⟨Y,P,dy,EfxPairPool.base b py,fp,cp,?_,card_pos.mp (by omega),by omega,?_⟩
    · intro i
      by_cases e : i = s
      · rwa [e]
      exact EfxPairPool.compare (u i) (Y i) P (by rw [sy' i e,sp,count]) (dom i)
    apply EfxDepth.singleton_iff.mpr
    intro g _
    refine ⟨s,fun i _ x hx => py i _ ?_⟩
    have h := card_insert_le g (Y s)
    have k := card_erase_lt_of_mem hx
    rw [sy] at h
    omega
  obtain ⟨Z,D,dz,fd,cd,sz,zs,sd,rich',low⟩ :=
    EfxPairPool.release u Y P s dy fp cp dom (le_of_not_ge high)
  rw [sy] at sd
  have pz (i T) (t : (T : Bag m).card < r) := (py i T t).trans (rich' i)
  have b (i) : (Z i).card = r := by
    by_cases e : i = s
    · rw [e,zs,sp,count]
    rw [sz i e,sy' i e]
  refine ⟨Z,D,dz,EfxPairPool.base (fun i => (b i).le) pz,fd,cd,
    fun i => pz i D (by omega),card_pos.mp (by omega),by omega,?_⟩
  apply EfxDepth.singleton_iff.mpr
  intro g hg
  refine ⟨s,fun i ne x hx => ?_⟩
  rw [zs] at hx ⊢
  have gP : g ∉ P := fun hgP => disjoint_left.mp (fd s) hg (by rwa [zs])
  apply EfxPairPool.compare _ _ _
  · rw [b,card_erase_of_mem hx,card_insert_of_notMem gP,sp,count]
    omega
  exact fun a ha z hz => low i ne a ha z
    ((insert_subset (mem_union_right _ hg) subset_union_left) (mem_erase.mp hz).2)
