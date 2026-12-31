import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxPrioritySameDonor
import AFTD.Kb.GameTheoryEconomics.EfxPriorityEnvyPrefix
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.EfxPriorityCompressedTour
import AFTD.Kb.GameTheoryEconomics.EfxPriorityDoubleInsertion
import AFTD.Kb.GameTheoryEconomics.EfxRainbowForcedOrder
import AFTD.Kb.GameTheoryEconomics.EfxPriorityClosedWalk
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation

/-!
# efx_priority_ordinary_envy

Topic: fair_division   Node: 925ac82e46e1

Provenance: helper lemma. OP-7, IN-3640. Partial EFX via a fixed priority bundle. Compare arXiv:2102.10654, Sections 4 and 5.

With n−2 designated spares at a priority optimum for n at least four, a cyclic order cannot have only the first agent envying the last, the priority agent at either endpoint, and each donor except the last able to send only to its successor at every designated spare.
-/

namespace EfxPriorityPool
open Finset EfxReach EfxRainbow
variable {n m : ℕ} (u : Fin n → Fin m → ℝ) (X : Table n m) 
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
lemma v0_end {p : ℕ → Fin n} {k : ℕ} (card : n = k + 2) (sz : 2 ≤ k)
    (hu : ∀ i g, 0 < u i g) (cy : tour univ p) (hx : pass u X)
    (_top : high u X (p 0))
    (vac : ∀ Y : Table n m, is_partial_allocation Y →
      (∀ i, i ≠ p 0 → ∀ j, ∀ g ∈ Y j, val u i ((Y j).erase g) ≤ val u i (Y i)) →
      win u X (p 0) (Y (p 0)) → False)
    (envy : win u X (p 0) (X (p (k+1))))
    (_only : ∀ i j, win u X i (X j) → i = p 0 ∧ j = p (k+1))
    (D : ℕ → Bag m) (T : Bag m)
    (tv : win u X (p 1) T)
    (tl : ∀ i, 2 ≤ i → i ≤ k+1 → ¬win u X (p i) T)
    (ok : ∀ i, 1 ≤ i → i ≤ k → gets u X (p (i+1)) (D i))
    (_lo : ∀ i, 1 ≤ i → i ≤ k → ¬win u X (p 1) (D i))
    (dt : ∀ i, 1 ≤ i → i ≤ k → Disjoint T (D i))
    (dd : ∀ i, 1 ≤ i → i ≤ k → ∀ j, 1 ≤ j → j ≤ k → i ≠ j → Disjoint (D i) (D j))
    (tx : ∀ i, 2 ≤ i → i ≤ k+1 → Disjoint T (X (p i)))
    (dx : ∀ i, 1 ≤ i → i ≤ k → ∀ j, 2 ≤ j → j ≤ k+1 → i ≠ j → Disjoint (D i) (X (p j))) :
    False := by
  classical
  have nc : (univ : Finset (Fin n)).card = k + 2 := by rw [card_univ, Fintype.card_fin, card]
  have inj (i j : ℕ) (hi : i ≤ k + 1) (hj : j ≤ k + 1) (h : p i = p j) : i = j :=
    cy.1.2 i (by rw [nc]; omega) j (by rw [nc]; omega) h
  have cover (r : Fin n) : ∃ i, i ≤ k+1 ∧ p i = r := by
    obtain ⟨i,hi,hr⟩ := cy.2.2 r (mem_univ _)
    rw [nc] at hi
    exact ⟨i,by omega,hr⟩
  choose idx bd rep using cover
  have idxp (i : ℕ) (hi : i ≤ k+1) : idx (p i) = i := inj _ _ (bd _) hi (rep _)
  have mono (r : Fin n) {A B : Bag m} (h : A ⊆ B) : val u r A ≤ val u r B :=
    sum_le_sum_of_subset_of_nonneg h (fun x _ _ => (hu r x).le)
  -- Leave the final bundle vacant for row 0. All other rows strictly improve.
  let S (i : ℕ) := if i = 0 then X (p (k+1)) else if i = 1 then T else D (i-1)
  have s0 : S 0 = X (p (k+1)) := by simp [S]
  have s1 : S 1 = T := by simp [S]
  have sr (i : ℕ) (hi : 2 ≤ i) : S i = D (i-1) := by
    simp [S, show i ≠ 0 by omega, show i ≠ 1 by omega]
  have dis (i j : ℕ) (ij : i < j) (hj : j ≤ k+1) : Disjoint (S i) (S j) := by
    by_cases q : j = 1
    · rw [show i = 0 by omega, q, s0, s1]
      exact (tx _ (by omega) le_rfl).symm
    rw [sr j (by omega)]
    by_cases a : i = 0
    · rw [a,s0]
      exact (dx (j-1) (by omega) (by omega) (k+1) (by omega) le_rfl (by omega)).symm
    by_cases b : i = 1
    · rw [b,s1]
      exact dt _ (by omega) (by omega)
    rw [sr i (by omega)]
    exact dd _ (by omega) (by omega) _ (by omega) (by omega) (by omega)
  have weak (i : ℕ) (ine : i ≠ 0) (hi : i ≤ k+1) : own u X (p i) ≤ val u (p i) (S i) := by
    by_cases a : i = 1
    · rw [a,s1]
      exact tv.le
    rw [sr i (by omega)]
    have wi := (ok (i-1) (by omega) (by omega)).2
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at wi
    exact wi.le
  have test (i j : ℕ) (ine : i ≠ 0) (hi : i ≤ k+1) (hj : j ≤ k+1) (g : Fin m)
      (hg : g ∈ S j) : val u (p i) ((S j).erase g) ≤ val u (p i) (S i) := by
    by_cases b : j = 1
    · rw [b,s1]
      refine (mono _ (erase_subset _ _)).trans ?_
      by_cases a : i = 1
      · rw [a,s1]
      exact (le_of_not_gt (tl i (by omega) hi)).trans (weak i ine hi)
    refine le_trans ?_ (weak i ine hi)
    by_cases a : j = 0
    · rw [a,s0] at hg ⊢
      exact hx.2 _ _ _ hg
    rw [sr j (by omega)] at hg ⊢
    exact (ok (j-1) (by omega) (by omega)).1 _ _ hg
  let Y : Table n m := fun r => S (idx r)
  apply vac Y
  · intro a b h
    have ne : idx a ≠ idx b := fun e => h ((rep a).symm.trans ((congrArg p e).trans (rep b)))
    rcases lt_or_gt_of_ne ne with ab | ba
    · exact dis _ _ ab (bd b)
    · exact (dis _ _ ba (bd a)).symm
  · intro i h j g hg
    have ne : idx i ≠ 0 := fun e => h ((rep i).symm.trans (congrArg p e))
    simpa only [rep] using test (idx i) (idx j) ne (bd i) (bd j) g hg
  · have y0 : Y (p 0) = X (p (k+1)) := by simp [Y,idxp 0 (by omega),s0]
    rw [y0]
    exact envy

end EfxPriorityPool
-- Only the first two rows can want this mixed bundle.
namespace EfxPriorityPool
open Finset EfxReach EfxRainbow
variable {n m : ℕ} (u : Fin n → Fin m → ℝ) (X : Table n m)
lemma cross {p : ℕ → Fin n} {k : ℕ} (card : n = k + 2) (sz : 2 ≤ k)
    (hu : ∀ i g, 0 < u i g) (cy : tour univ p) (hx : pass u X)
    (only : ∀ i j, win u X i (X j) → i = p 0 ∧ j = p (k+1))
    (h : Fin m) (hg : h ∈ spare X) (F : Table n m)
    (sub : ∀ i, i ≤ k → F (p i) ⊆ X (p i))
    (direct : ∀ i, i ≤ k → gets u X (p (i+1)) (insert h (F (p i))))
    (uniq : ∀ i, i ≤ k → ∀ b, win u X b (insert h (F (p i))) → b = p (i+1))
    (stop : ∀ i, 2 ≤ i → i ≤ k → ∀ b : ℕ, b ≤ k+1 → (b ≤ 1 ∨ i < b) →
      ∀ M ⊆ F (p i) ∪ (X (p 1) \ F (p 1)), gets u X (p b) M → False) :
    win u X (p 1) (F (p 0) ∪ (X (p 1) \ F (p 1))) ∧
    ∀ i, 2 ≤ i → i ≤ k+1 → ¬win u X (p i) (F (p 0) ∪ (X (p 1) \ F (p 1))) := by
  classical
  let L := X (p 1) \ F (p 1)
  let M := fun i => F (p i) ∪ L
  have len : (univ : Finset (Fin n)).card = k + 2 := by simp [card]
  have inj (i : ℕ) (hi : i ≤ k+1) (j : ℕ) (hj : j ≤ k+1) (same : p i = p j) : i = j :=
    cy.1.2 i (by omega) j (by omega) same
  have addh (b : Fin n) (i : ℕ) (hi : i ≤ k) :
      val u b (insert h (F (p i))) = u b h + val u b (F (p i)) :=
    sum_insert (fun hh => (mem_filter.mp hg).2 (p i) (sub i hi hh))
  have decomp (b : Fin n) :
      val u b L + val u b (F (p 1)) = val u b (X (p 1)) :=
    sum_sdiff (sub 1 (by omega))
  have mixval (b : Fin n) (i : ℕ) (ni : i ≠ 1) (hi : i ≤ k) :
      val u b (M i) = val u b (F (p i)) + val u b L := by
    have ne : p i ≠ p 1 := fun bad => ni (inj i (by omega) 1 (by omega) bad)
    have dis : Disjoint (F (p i)) L := (hx.1 _ _ ne).mono (sub i hi) sdiff_subset
    exact sum_union dis
  have pos (b i : ℕ) (hi : i ≤ k) (eq : i+1 = b) :
      own u X (p b) < u (p b) h + val u (p b) (F (p i)) := by
    rw [← addh _ _ hi, ← eq]
    exact (direct i hi).2
  have neg (b : ℕ) (hb : b ≤ k+1) (i : ℕ) (hi : i ≤ k) (ne : b ≠ i+1) :
      u (p b) h + val u (p b) (F (p i)) ≤ own u X (p b) := by
    rw [← addh _ _ hi]
    exact le_of_not_gt (fun w => ne (inj b hb (i+1) (by omega) (uniq i hi _ w)))
  constructor
  · have yes := pos 1 0 (by omega) rfl
    have no := neg 1 (by omega) 1 (by omega) (by omega)
    have dec : val u (p 1) L + val u (p 1) (F (p 1)) = own u X (p 1) := decomp _
    change win u X (p 1) (M 0)
    unfold win
    rw [mixval (p 1) 0 (by omega) (by omega)]
    linarith only [yes,no,dec]
  have earlier (i : ℕ) (ni : i ≠ 1) (hi : i ≤ k) (b : ℕ) (lb : 2 ≤ b)
      (hb : b ≤ k+1) (ne : b ≠ i+1) (want : win u X (p b) (M i)) :
      2 ≤ b-1 ∧ win u X (p b) (M (b-1)) := by
    have no := neg b hb i hi ne
    have yes := pos b (b-1) (by omega) (by omega)
    unfold win at want
    rw [mixval (p b) i ni hi] at want
    by_cases b2 : b = 2
    · subst b
      rw [show 2 - 1 = (1 : ℕ) by decide] at yes
      have bad : win u X (p 2) (X (p 1)) := by
        unfold win
        linarith only [no,yes,want,decomp (p 2)]
      have := inj 2 hb 0 (by omega) (only _ _ bad).1
      omega
    refine ⟨by omega,?_⟩
    unfold win
    rw [mixval (p b) (b-1) (by omega) (by omega)]
    linarith only [no,yes,want]
  intro t lo ht wt
  obtain ⟨lt,prev⟩ := earlier 0 (by omega) (by omega) t lo ht (by omega) wt
  let D := (range (k+1)).filter fun i => 2 ≤ i ∧ ∃ b, win u X b (M i)
  have dn : D.Nonempty := ⟨t-1,mem_filter.mpr ⟨mem_range.mpr (by omega),lt,p t,prev⟩⟩
  obtain ⟨i,di,least⟩ := D.exists_min_image id dn
  obtain ⟨ri,li,a,wa⟩ := mem_filter.mp di
  have hi : i ≤ k := Nat.le_of_lt_succ (mem_range.mp ri)
  obtain ⟨T,ts,c,wc⟩ := shrink u X wa
  have cm : win u X c (M i) := by
    have le : val u c T ≤ val u c (M i) :=
      sum_le_sum_of_subset_of_nonneg ts (fun x _ _ => (hu c x).le)
    exact lt_of_lt_of_le wc.2 le
  obtain ⟨b,hb,rfl⟩ := cy.2.2 c (mem_univ _)
  have ub : b ≤ k+1 := by omega
  by_cases ok : b ≤ 1 ∨ i < b
  · exact stop i li hi b ub ok T ts wc
  obtain ⟨lb,prior⟩ := earlier i (by omega) hi b (by omega) ub (by omega) cm
  have small := least (b - 1)
    (mem_filter.mpr ⟨mem_range.mpr (by omega),lb,p b,prior⟩)
  change i ≤ b - 1 at small
  omega
end EfxPriorityPool
-- Any other winner closes a path through the discarded part of seat 1.
namespace EfxPriorityPool
open Finset EfxReach EfxRainbow
variable {n m : ℕ} (u : Fin n → Fin m → ℝ) (X : Table n m) (v : Fin n)
lemma stop {G : Bag m} (H : Env u X v G) {p : ℕ → Fin n} {k : ℕ} (ks : k = G.card)
    (cy : tour univ p)
    (envy : win u X (p 0) (X (p (k+1))))
    (next : ∀ i, i ≤ k → ∀ g ∈ G, ∀ j, sends u X (p i) g j → j = p (i+1))
    (h : Fin m) (hg : h ∈ G) (F : Table n m)
    (sub : ∀ i, i ≤ k → F (p i) ⊆ X (p i))
    (direct : ∀ i, i ≤ k → gets u X (p (i+1)) (insert h (F (p i))))
    (i) (hi : 2 ≤ i) (hi' : i ≤ k) (b : ℕ) (hb : b ≤ k+1) (caseb : b ≤ 1 ∨ i < b)
    (M) (ms : M ⊆ F (p i) ∪ (X (p 1) \ F (p 1))) (mg : gets u X (p b) M) : False := by
  classical
  have size : (univ : Finset (Fin n)).card = k + 2 := by simp [H.size,ks]
  have period (d : ℕ) : p (d + (k+2)) = p d := by rw [← size]; exact cy.2.1 d
  let z := if b ≤ 1 then 0 else k+2
  have zb : (z = 0 ∧ b ≤ 1) ∨ (z = k+2 ∧ i < b) := by unfold z; split <;> omega
  have lift (d : ℕ) : p (z+d) = p d := by
    rcases zb with a|a
    · rw [a.1,zero_add]
    rw [a.1,add_comm,period]
  let q := fun j => p (b+j)
  let l := z+i-b
  let t := z+1-b
  let f := k+1-b
  have tl : t < l := by unfold t l; omega
  have tf : t ≠ f := by unfold t f; omega
  have len : l ≤ k+1 := by unfold l; omega
  have sp : seqOn univ q (l+1) := segment cy b (by omega)
  have ql : q l = p i := by unfold q; rw [show b+l = z+i by unfold l; omega,lift]
  have qt : q t = p 1 := by unfold q; rw [show b+t = z+1 by unfold t; omega,lift]
  have qt' : q (t+1) = p 2 := by unfold q; rw [show b+(t+1) = z+2 by unfold t; omega,lift]
  have qf : q f = p (k+1) := by unfold q; rw [show b+f = k+1 by unfold f; omega]
  have qf' : q (f+1) = p 0 := by
    unfold q; rw [show b+(f+1) = 0+(k+2) by unfold f; omega,period]
  let S := (range l).erase f
  have memS (j : ℕ) (jl : j < l) (jf : j ≠ f) : j ∈ S :=
    mem_erase.mpr ⟨jf,mem_range.mpr jl⟩
  have small : S.card ≤ G.card := by
    unfold S
    by_cases fl : f < l
    · rw [card_erase_of_mem (mem_range.mpr fl),card_range]
      omega
    rw [erase_eq_of_notMem (mt mem_range.mp fl),card_range]
    unfold f l at *
    omega
  obtain ⟨g,gg,gh⟩ := H.diff hg
  obtain ⟨a,ha,inj,hfix,_⟩ := preset S G small hg gg gh t t
  let D := fun j => if j = f then X (q j) else
    insert (a j) (if j = t then F (q j) else X (q j))
  have df : D f = X (q f) := if_pos rfl
  have dt : D t = insert h (F (p 1)) := by
    unfold D; rw [if_neg tf,if_pos rfl,hfix (memS t tl tf),qt]
  have paid (j) (jf : j ≠ f) : D j ⊆ insert (a j) (X (q j)) := by
    unfold D
    rw [if_neg jf]
    by_cases jt : j = t
    · subst j; rw [if_pos rfl,qt]
      exact insert_subset_insert _ (sub 1 (by omega))
    rw [if_neg jt]
  have subs (j) (jl : j < l) : D j ⊆ X (q j) ∪ spare X := by
    by_cases jf : j = f
    · rw [jf,df]; exact subset_union_left
    exact (paid j jf).trans (insert_subset (mem_union_right _ (H.ss (ha j (memS j jl jf))))
      subset_union_left)
  have dis : separateAt D l := by
    intro j jl r rl jr
    have neq : q j ≠ q r := fun e => jr (sp.2 j (by omega) r (by omega) e)
    by_cases jf : j = f
    · subst j; rw [df]
      exact (subset_dis u X H.best.hx neq.symm (subs r rl)).symm
    by_cases rf : r = f
    · subst r; rw [df]
      exact subset_dis u X H.best.hx neq (subs j jl)
    have jm := memS j jl jf
    have rm := memS r rl rf
    exact (augmented_dis u X H.best.hx neq (fun eq => jr (inj j jm r rm eq))
      (H.ss (ha j jm)) (H.ss (ha r rm))).mono (paid j jf) (paid r rf)
  have go (j) (jl : j < l) : ride u X v univ (D j) (q (j+1)) := by
    apply Or.inl
    by_cases jf : j = f
    · subst j; rw [df,qf,qf']
      exact ⟨_,Subset.refl _,fun c => H.best.hx.2 c _,envy⟩
    by_cases jt : j = t
    · subst j; rw [dt,qt']
      exact ⟨_,Subset.refl _,direct 1 (by omega)⟩
    have loc : ∃ d ≤ k, q j = p d ∧ q (j+1) = p (d+1) := by
      unfold q
      by_cases front : b+j ≤ k
      · exact ⟨b+j,front,rfl,congrArg p (by omega)⟩
      let d := b+j-(k+2)
      have e : b+j = d+(k+2) := by unfold d f at *; omega
      refine ⟨d,by omega,by rw [e,period],?_⟩
      rw [show b+(j+1) = (d+1)+(k+2) by omega,period]
    obtain ⟨d,dk,donor,target⟩ := loc
    have ag := ha j (memS j jl jf)
    obtain ⟨c,sc⟩ := basic u X H.best.hu (p d) (H.ss ag)
    rw [next d dk (a j) ag c sc] at sc
    simp only [D,if_neg jf,if_neg jt,donor,target]
    exact sc
  apply shortcut_mix u X v H.best sp D subs dis go tl (L:=X (p 1) \ F (p 1))
  · rw [qt]; exact sdiff_subset
  · rw [dt]
    apply disjoint_left.mpr
    intro x xd xl
    rcases mem_insert.mp xd with rfl|xf
    · exact (mem_filter.mp (H.ss hg)).2 _ (mem_sdiff.mp xl).1
    exact (mem_sdiff.mp xl).2 xf
  rw [ql]
  exact ⟨M,ms.trans (union_subset_union (sub i hi') (Subset.refl _)),mg⟩
end EfxPriorityPool
-- Assemble the two cases with ordinary envy, according to the location of the priority seat.
namespace EfxPriorityPool
open Finset EfxReach EfxRainbow
variable {n m : ℕ} (u : Fin n → Fin m → ℝ) (X : Table n m) (v : Fin n)
end EfxPriorityPool
open Finset EfxReach EfxRainbow EfxPriorityPool
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

theorem efx_priority_ordinary_envy {n m : ℕ} (u : Fin n → Fin m → ℝ) (X : Table n m) (v : Fin n)
    {G : Bag m} (H : Env u X v G) {p : ℕ → Fin n} {k : ℕ} (ks : k = G.card)
    (cy : tour univ p) (vip : v = p 0 ∨ v = p (k+1))
    (envy : win u X (p 0) (X (p (k+1))))
    (only : ∀ i j, win u X i (X j) → i = p 0 ∧ j = p (k+1))
    (next : ∀ i, i ≤ k → ∀ g ∈ G, ∀ j, sends u X (p i) g j → j = p (i+1)) :
    False := by
  classical
  have sz : 2 ≤ k := by have := H.pos; omega
  have card : n = k+2 := by rw [ks]; exact H.size
  have len : (univ : Finset (Fin n)).card = k+2 := by simp [card]
  have diff (i j : ℕ) (hi : i ≤ k+1) (hj : j ≤ k+1) (ne : i ≠ j) : p i ≠ p j :=
    fun eq => ne (cy.1.2 i (by omega) j (by omega) eq)
  -- Make one choice for every pair of a label and a donor, reused at row 1.
  have pick (g : Fin m) (a : Fin n) : ∃ A ⊆ X a, g ∈ G →
      ∀ i, i ≤ k → a = p i → gets u X (p (i+1)) (insert g A) := by
    by_cases hg : g ∈ G
    · obtain ⟨b,U,us,w⟩ := basic u X H.best.hu a (H.ss hg)
      have sub : U.erase g ⊆ X a := by
        intro x hx
        obtain ⟨ne,xu⟩ := mem_erase.mp hx
        exact (mem_insert.mp (us xu)).resolve_left ne
      refine ⟨U.erase g,sub,fun _ i hi e => ?_⟩
      subst a
      have gu : g ∈ U := by
        by_contra no
        rw [erase_eq_of_notMem no] at sub
        have le : val u b U ≤ val u b (X (p i)) :=
          sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => (H.best.hu b x).le)
        exact diff i (k+1) (by omega) le_rfl (by omega) (only _ _ (w.2.trans_le le)).2
      have eq := next i hi g hg b ⟨U,us,w⟩
      rw [insert_erase gu,← eq]
      exact w
    exact ⟨∅, empty_subset _, fun h => (hg h).elim⟩
  choose F fs chosen using pick
  have get (g) (hg : g ∈ G) (i) (hi : i ≤ k) :
      gets u X (p (i+1)) (insert g (F g (p i))) :=
    chosen g (p i) hg i hi rfl
  have uniq (g) (hg : g ∈ G) (i) (hi : i ≤ k) (b)
      (winb : win u X b (insert g (F g (p i)))) : b = p (i+1) :=
    next i hi g hg b ⟨_,insert_subset_insert _ (fs g _),(get g hg i hi).1,winb⟩
  obtain ⟨g,_⟩ := H.some
  obtain ⟨a,ag,ainj⟩ := someLabels (Icc 1 k) G (by simp [ks]) g
  have am (i) (lo : 1 ≤ i) (hi : i ≤ k) : a i ∈ G := ag i (mem_Icc.mpr ⟨lo,hi⟩)
  let h := a 1
  have hg : h ∈ G := am 1 le_rfl (by omega)
  have sub (i) (_hi : i ≤ k) : F h (p i) ⊆ X (p i) := fs h _
  have blocked := stop u X v H ks cy envy next h hg (F h) sub (get h hg)
  let T := F h (p 0) ∪ (X (p 1) \ F h (p 1))
  obtain ⟨tv,tl⟩ := cross u X card sz H.best.hu cy H.best.hx only h (H.ss hg)
    (F h) sub (get h hg) (uniq h hg) blocked
  let D (i : ℕ) := insert (a i) (F (a i) (p i))
  have ok (i) (lo : 1 ≤ i) (hi : i ≤ k) : gets u X (p (i+1)) (D i) :=
    get _ (am i lo hi) i hi
  have low (i) (lo : 1 ≤ i) (hi : i ≤ k) : ¬ win u X (p 1) (D i) :=
    fun w => diff 1 (i+1) (by omega) (by omega) (by omega) (uniq _ (am i lo hi) i hi _ w)
  have ds (i) : D i ⊆ insert (a i) (X (p i)) := insert_subset_insert _ (fs _ _)
  have dd (i) (lo : 1 ≤ i) (hi : i ≤ k) (j) (lb : 1 ≤ j) (hj : j ≤ k) (ne : i ≠ j) :
      Disjoint (D i) (D j) :=
    (augmented_dis u X H.best.hx (diff i j (by omega) (by omega) ne)
      (fun e => ne (ainj i (mem_Icc.mpr ⟨lo,hi⟩) j (mem_Icc.mpr ⟨lb,hj⟩) e))
      (H.ss (am i lo hi)) (H.ss (am j lb hj))).mono (ds i) (ds j)
  have dx' (i) (lo : 1 ≤ i) (hi : i ≤ k) (j) (hj : j ≤ k+1) (ne : i ≠ j) :
      Disjoint (D i) (X (p j)) :=
    subset_dis u X H.best.hx (diff i j (by omega) hj ne)
      ((ds i).trans (insert_subset (mem_union_right _ (H.ss (am i lo hi))) subset_union_left))
  have dx (i) (lo : 1 ≤ i) (hi : i ≤ k) (j) (_lb : 2 ≤ j) (hj : j ≤ k+1) (ne : i ≠ j) :
      Disjoint (D i) (X (p j)) := dx' i lo hi j hj ne
  have dt (i) (lo : 1 ≤ i) (hi : i ≤ k) : Disjoint T (D i) := by
    refine disjoint_union_left.mpr ⟨(dx' i lo hi 0 (by omega) (by omega)).symm.mono_left (fs _ _),?_⟩
    by_cases e : i = 1
    · subst i
      apply disjoint_left.mpr
      intro x xl xd
      obtain ⟨xx,xf⟩ := mem_sdiff.mp xl
      rcases mem_insert.mp xd with eq | f
      · subst x
        exact (mem_filter.mp (H.ss hg)).2 (p 1) xx
      exact xf f
    exact (dx' i lo hi 1 (by omega) e).symm.mono_left sdiff_subset
  have tx (i) (lo : 2 ≤ i) (hi : i ≤ k+1) : Disjoint T (X (p i)) :=
    disjoint_union_left.mpr
      ⟨(H.best.hx.1 _ _ (diff 0 i (by omega) hi (by omega))).mono_left (fs _ _),
       (H.best.hx.1 _ _ (diff 1 i (by omega) hi (by omega))).mono_left sdiff_subset⟩
  rcases vip with e | e
  · subst v
    exact v0_end u X card sz H.best.hu cy H.best.hx H.best.top (vacancy u X _ H.best)
      envy only D T tv tl ok low dt dd tx dx
  · subst v
    exact efx_priority_envy_prefix u X card sz H.best.hu cy H.best.hx H.best.top H.best.tie
      envy only D T tv tl ok low dt dd tx dx
