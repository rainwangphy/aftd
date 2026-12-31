import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxRainbowForcedOrder
import AFTD.Kb.GameTheoryEconomics.EfxPriorityClosedWalk
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.EfxPriorityDoubleInsertion
import AFTD.Kb.GameTheoryEconomics.EfxPartialReplacementBarrier
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation

/-!
# efx_priority_compressed_tour

Topic: fair_division   Node: 7f2e6e634a89

Provenance: helper lemma. OP-7, IN-3640. Partial EFX via a fixed priority bundle. Compare arXiv:2102.10654, Sections 4 and 5.

Fix a positive priority optimum with n−2 designated spare goods, at least one. On the agents other than the priority agent, all improved safe offers directly or via the priority agent with one designated spare have exactly one possible recipient per donor, forming a common cyclic order for all designated spares.
-/

-- Choose distinct labels with up to two prescribed positions, and rotate a periodic tour.
set_option maxHeartbeats 1800000
namespace EfxPriorityPool
open Finset EfxRainbow
variable {n m : ℕ}

lemma someLabels (S : Finset ℕ) (G : Finset (Fin m)) (h : S.card ≤ G.card)
    (g : Fin m) : ∃ a : ℕ → Fin m, (∀ i ∈ S, a i ∈ G) ∧
      ∀ i ∈ S, ∀ j ∈ S, a i = a j → i = j := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card G by simpa)
  let a (i : ℕ) := if hi : i ∈ S then (e ⟨i,hi⟩).val else g
  refine ⟨a,fun i hi => ?_,fun i hi j hj eq => ?_⟩
  · simp only [a,dif_pos hi];exact (e _).property
  simp only [a,dif_pos hi,dif_pos hj] at eq
  exact congrArg Subtype.val (e.injective (Subtype.ext eq))

lemma subset_swap {G : Finset (Fin m)} {g t a : Fin m}
    (hg : g ∈ G) (ht : t ∈ G) (ha : a ∈ G) : Equiv.swap g t a ∈ G := by
  by_cases ag : a = g
  · rw [ag,Equiv.swap_apply_left];exact ht
  by_cases at' : a = t
  · rw [at',Equiv.swap_apply_right];exact hg
  rw [Equiv.swap_apply_of_ne_of_ne ag at'];exact ha

lemma preset (S : Finset ℕ) (G : Finset (Fin m)) (h : S.card ≤ G.card)
    {g t : Fin m} (hg : g ∈ G) (ht : t ∈ G) (ne : t ≠ g) (i j : ℕ) :
    ∃ a : ℕ → Fin m, (∀ r ∈ S, a r ∈ G) ∧
      (∀ r ∈ S, ∀ s ∈ S, a r = a s → r = s) ∧
      (i ∈ S → a i = g) ∧ (j ∈ S → j ≠ i → a j = t) := by
  classical
  obtain ⟨a,ha,inj⟩ := someLabels S G h g
  have first : ∃ b : ℕ → Fin m, (∀ r ∈ S, b r ∈ G) ∧
      (∀ r ∈ S, ∀ s ∈ S, b r = b s → r = s) ∧ (i ∈ S → b i = g) := by
    by_cases hi : i ∈ S
    · exact ⟨fun r => Equiv.swap (a i) g (a r),fun r hr => subset_swap (ha i hi) hg (ha r hr),
        fun r hr s hs e => inj r hr s hs ((Equiv.swap _ _).injective e),
        fun _ => Equiv.swap_apply_left _ _⟩
    exact ⟨a,ha,inj,fun h => (hi h).elim⟩
  obtain ⟨b,hb,uniq,fix⟩ := first
  by_cases hj : j ∈ S ∧ j ≠ i
  · refine ⟨fun r => Equiv.swap (b j) t (b r),fun r hr => subset_swap (hb j hj.1) ht (hb r hr),
      fun r hr s hs e => uniq r hr s hs ((Equiv.swap _ _).injective e),?_,
      fun _ _ => Equiv.swap_apply_left _ _⟩
    intro hi
    exact (Equiv.swap_apply_of_ne_of_ne (fun eq => hj.2 (uniq _ hj.1 _ hi eq.symm))
      (show b i ≠ t by rw [fix hi];exact ne.symm)).trans (fix hi)
  exact ⟨b,hb,uniq,fix,fun h n => (hj ⟨h,n⟩).elim⟩

lemma labels {G : Finset (Fin m)} (_pos : 2 ≤ G.card) {l} (len : l ≤ G.card)
    {g t : Fin m} (hg : g ∈ G) (ht : t ∈ G) (ne : t ≠ g) (i j : ℕ) :
    ∃ a, seqOn G a l ∧ (i < l → a i = g) ∧ (j < l → j ≠ i → a j = t) := by
  obtain ⟨a,ha,inj,x,y⟩ := preset (range l) G (by simpa using len) hg ht ne i j
  exact ⟨a,⟨fun k hk => ha k (mem_range.mpr hk),fun k hk b hb =>
    inj k (mem_range.mpr hk) b (mem_range.mpr hb)⟩,fun h => x (mem_range.mpr h),
    fun h => y (mem_range.mpr h)⟩

lemma roll {V : Finset (Fin n)} {p : ℕ → Fin n} (c : tour V p)
    (pos : 0 < V.card) (i : ℕ) : p i = p (i % V.card) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases lt : i < V.card
    · rw [Nat.mod_eq_of_lt lt]
    have h := ih (i - V.card) (by omega)
    have le : V.card ≤ i := by omega
    conv => rhs;rw [Nat.mod_eq_sub_mod le]
    rw [← h,← c.2.1 (i - V.card),Nat.sub_add_cancel le]

lemma tour_mem {V : Finset (Fin n)} {p : ℕ → Fin n} (c : tour V p)
    (pos : 0 < V.card) (i : ℕ) : p i ∈ V := by
  rw [roll c pos i]
  exact c.1.1 _ (Nat.mod_lt _ pos)

lemma shift {V : Finset (Fin n)} {p : ℕ → Fin n} (c : tour V p) (d : ℕ) :
    tour V (fun i => p (d+i)) := by
  induction d with
  | zero => simpa using c
  | succ d ih =>
    let q (i) := p (d+i)
    change tour V q at ih
    have eq : (fun i => p (d.succ+i)) = (fun i => q (i+1)) :=
      funext fun i => congrArg p (by omega : d.succ+i = d+(i+1))
    rw [eq]
    have atEnd : q V.card = q 0 := by simpa using ih.2.1 0
    refine ⟨⟨fun i hi => tour_mem ih (by omega) _,?_⟩,?_,?_⟩
    · intro i hi j hj h
      change q (i+1) = q (j+1) at h
      by_cases a : i+1 = V.card
      · rw [a,atEnd] at h
        by_cases b : j+1 = V.card
        · omega
        have := ih.1.2 _ (by omega) _ (by omega) h;omega
      by_cases b : j+1 = V.card
      · rw [b,atEnd] at h
        have := ih.1.2 _ (by omega) _ (by omega) h;omega
      have := ih.1.2 _ (by omega) _ (by omega) h;omega
    · intro i
      change q (i+V.card+1) = q (i+1)
      rw [show i+V.card+1 = i+1+V.card by omega,ih.2.1]
    intro a ha
    obtain ⟨i,hi,h⟩ := ih.2.2 a ha
    by_cases iz : i = 0
    · subst i
      exact ⟨V.card-1,by omega,by change q (V.card-1+1) = a;rw [Nat.sub_add_cancel hi,atEnd,h]⟩
    exact ⟨i-1,by omega,by change q (i-1+1) = a;rw [Nat.sub_add_cancel (by omega),h]⟩

lemma segment {V : Finset (Fin n)} {p : ℕ → Fin n} (c : tour V p) (d : ℕ) {l} (hl : l ≤ V.card) :
    seqOn V (fun i => p (d+i)) l := by
  have s := (shift c d).1
  exact ⟨fun i hi => s.1 i (hi.trans_le hl),fun i hi j hj => s.2 i (hi.trans_le hl) j (hj.trans_le hl)⟩
end EfxPriorityPool
-- Remove v from the graph. An edge may send a piece to v and immediately pass on a second piece.
set_option maxHeartbeats 2300000
namespace EfxPriorityPool
open Finset EfxReach EfxRainbow
variable {n m : ℕ} (u : Fin n → Fin m → ℝ) (X : Table n m) (v : Fin n)
abbrev others (v : Fin n) := univ.erase v

lemma not_self (B : Best u X v) (i : Fin n) {T} (sub : T ⊆ X i ∪ spare X)
    (s : gets u X i T) : False := by
  let Y := Function.update X i T
  have yi : Y i = T := Function.update_self _ _ _
  refine nope u X v B Y (separate i X B.hx.1 sub) (fun j => ?_) i (by rw [yi];exact s.2)
  by_cases h : j = i
  · subst j;rw [yi];exact Or.inr s
  exact Or.inl (Function.update_of_ne h _ _)

lemma via_of (B : Best u X v) {i} (iv : i ≠ v)
    {T A : Bag m} (ts : T ⊆ X i ∪ spare X) (s : A ⊂ T) (gain : gets u X v A) :
    ∃ j ∈ others v, via u X v T j := by
  obtain ⟨x,xt,xa⟩ := exists_of_ssubset s
  have nx : x ∉ X v := by
    rcases mem_union.mp (ts xt) with h|h
    · exact fun t => disjoint_left.mp (B.hx.1 i v iv) h t
    exact (mem_filter.mp h).2 v
  have wanted : win u X v (insert x (X v)) := by
    simp only [win,own,val,additive_valuation,sum_insert nx]
    exact lt_add_of_pos_left _ (B.hu _ _)
  obtain ⟨U,us,j,gj⟩ := shrink u X wanted
  have cap := us.trans (insert_subset (mem_union_right _ (mem_sdiff.mpr ⟨xt,xa⟩))
    (subset_union_left (s₂:=T \ A)) : insert x (X v) ⊆ X v ∪ (T \ A))
  have av : Disjoint A (X v) := by
    apply disjoint_left.mpr
    intro g ga gv
    rcases mem_union.mp (ts (s.1 ga)) with h|h
    · exact disjoint_left.mp (B.hx.1 i v iv) h gv
    exact (mem_filter.mp h).2 v gv
  have ds : Disjoint A U := by
    apply disjoint_left.mpr
    intro g ga gu
    rcases mem_union.mp (cap gu) with h|h
    · exact disjoint_left.mp av ga h
    exact (mem_sdiff.mp h).2 ga
  have ne : j ≠ v := by
    rintro rfl
    have st := (block u X j B (init u X j B.hx i (Q:=fun _ => True) ts) iv s.1 gain).2
    exact (block u X j B st iv cap gj).1 trivial
  exact ⟨j,mem_erase.mpr ⟨ne,mem_univ _⟩,A,s.1,gain,U,
    cap.trans (union_subset_union (Subset.refl _) sdiff_subset),ds,gj⟩

lemma vip_edge (B : Best u X v) {i} (iv : i ≠ v) {g} (hg : g ∈ spare X)
    (s : sends u X i g v) : ∃ j ∈ others v, via u X v (insert g (X i)) j := by
  obtain ⟨A,sub,gv⟩ := s
  have ts : insert g (X i) ⊆ X i ∪ spare X := insert_subset (mem_union_right _ hg) subset_union_left
  refine via_of u X v B iv ts ⟨sub,fun h => ?_⟩ gv
  have eq := Subset.antisymm sub h
  rw [eq] at gv
  apply not_self u X v B i ts
  refine ⟨gv.1,?_⟩
  simp only [win,own,val,additive_valuation,sum_insert ((mem_filter.mp hg).2 i)]
  exact lt_add_of_pos_left _ (B.hu _ _)

lemma basic (hu : ∀ i g, 0 < u i g) (i) {g} (hg : g ∈ spare X) : ∃ j, sends u X i g j := by
  have wanted : win u X i (insert g (X i)) := by
    simp only [win,own,val,additive_valuation,sum_insert ((mem_filter.mp hg).2 i)]
    exact lt_add_of_pos_left _ (hu _ _)
  obtain ⟨A,asub,j,hj⟩ := shrink u X wanted
  exact ⟨j,A,asub,hj⟩

lemma edge_all (B : Best u X v) (i) (hi : i ∈ others v) {g} (hg : g ∈ spare X) :
    ∃ j ∈ others v, edge u X v i g j := by
  obtain ⟨j,hj⟩ := basic u X B.hu i hg
  by_cases h : j = v
  · subst j
    obtain ⟨b,bm,bv⟩ := vip_edge u X v B (mem_erase.mp hi).1 hg hj
    exact ⟨b,bm,Or.inr bv⟩
  exact ⟨j,mem_erase.mpr ⟨h,mem_univ _⟩,Or.inl hj⟩

lemma augmented_dis (hx : pass u X) {i j} (ij : i ≠ j) {g h} (gh : g ≠ h)
    (sg : g ∈ spare X) (sh : h ∈ spare X) : Disjoint (insert g (X i)) (insert h (X j)) := by
  apply disjoint_left.mpr
  intro x xi xj
  rcases mem_insert.mp xi with rfl|a <;> rcases mem_insert.mp xj with e|b
  · exact gh e
  · exact (mem_filter.mp sg).2 j b
  · exact (mem_filter.mp sh).2 i (e ▸ a)
  exact disjoint_left.mp (hx.1 i j ij) a b

lemma aug_source {p : ℕ → Fin n} {i g} (hg : g ∈ spare X) :
    insert g (X (p i)) ⊆ fromBefore X p i :=
  insert_subset (mem_union_left _ hg) (fun _ h => mem_union_right _
    (mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),h⟩))

end EfxPriorityPool
open Finset EfxReach EfxRainbow EfxPriorityPool
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

theorem efx_priority_compressed_tour {n m : ℕ} (u : Fin n → Fin m → ℝ) (X : Table n m) (v : Fin n)
    (B : Best u X v) (G : Bag m) (ss : G ⊆ spare X)
    (sz : n = G.card + 2) (pos : 0 < G.card) (x) (hx : x ∈ others v) :
    ∃ p : ℕ → Fin n, p 0 = x ∧ tour (others v) p ∧
      ∀ i : ℕ, ∀ g ∈ G, ∀ y ∈ others v, edge u X v (p i) g y ↔ y = p (i+1) := by
  have size : (others v).card = G.card + 1 := by
    simp only [others,card_erase_of_mem (mem_univ v),card_univ,Fintype.card_fin];omega
  refine efx_rainbow_forced_order (others v) G (edge u X v) size pos
    (fun i hi _ hg => edge_all u X v B i hi (ss hg)) ?_ x hx
  intro l hl p sp eq a sa path
  apply efx_priority_closed_walk u X v B hl sp eq (D:=fun i => insert (a i) (X (p i)))
    (fun i hi => aug_source X (ss (sa.1 i hi)))
  · exact fun i hi j hj ne => augmented_dis u X B.hx (fun e => ne (sp.2 i hi j hj e))
      (fun e => ne (sa.2 i hi j hj e)) (ss (sa.1 i hi)) (ss (sa.1 j hj))
  intro i hi
  rcases path i hi with direct|via
  · exact Or.inl ⟨direct,not_false⟩
  exact Or.inr ⟨fun j hj => (mem_erase.mp (sp.1 j hj)).1,via⟩
