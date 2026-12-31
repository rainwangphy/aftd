import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxPrioritySameDonor
import AFTD.Kb.GameTheoryEconomics.EfxPriorityMixedOffer
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.EfxPriorityCompressedTour
import AFTD.Kb.GameTheoryEconomics.EfxPriorityDoubleInsertion
import AFTD.Kb.GameTheoryEconomics.EfxRainbowForcedOrder
import AFTD.Kb.GameTheoryEconomics.EfxPriorityClosedWalk
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_priority_short_tour

Topic: fair_division   Node: 5baa8af2a159

Provenance: helper lemma. OP-7, IN-3640. Partial EFX via a fixed priority bundle. Compare arXiv:2102.10654, Sections 4 and 5.

With n−2 designated spares, a tour omitting one agent cannot have unenvied seats, unique direct successor offers at one label, and successor transfers at every label, allowing passage via the priority agent off the tour and restricting one donor to two specified labels including the first.
-/

-- If the path fits the label budget, its final offer closes the cycle.
set_option maxHeartbeats 2800000
set_option maxRecDepth 4000
namespace EfxPriorityPool
open Finset EfxReach EfxRainbow
variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {X : Table n m} {v : Fin n}
variable {G : Bag m} {V : Finset (Fin n)} {p : ℕ → Fin n} {h t : Fin m} {z : Fin n}
def capable (u : Fin n → Fin m → ℝ) (X : Table n m) (v : Fin n)
    (G : Bag m) (V : Finset (Fin n)) (p : ℕ → Fin n) (z : Fin n) (h t : Fin m) : Prop :=
  ∀ i, ∀ g ∈ G, (p i = z → g = t ∨ g = h) →
    ride u X v V (insert g (X (p i))) (p (i+1))

lemma cutback (H : Env u X v G) (cy : tour V p)
    (hg : h ∈ G) (ht : t ∈ G) (ne : t ≠ h)
    (cap : ∀ i, ∀ g ∈ G, p i ≠ p 0 → (p i = z → g = t ∨ g = h) →
       ride u X v V (insert g (X (p i))) (p (i+1)))
    {F} (sub : F ⊆ X (p 0)) (dir : gets u X (p 1) (insert h F))
    {i b} (ip : 0 < i) (il : i < V.card) (bl : b < V.card) (way : b = 0 ∨ i < b)
    {M} (ms : M ⊆ X (p i) ∪ (X (p 0) \ F)) (mg : gets u X (p b) M) :
    G.card + 2 ≤ V.card ∧ (V.card ≤ G.card + 2 → p b = p (i+1)) := by
  let r := if b = 0 then 0 else V.card-b
  let l := r+i
  have rl : r < l := by unfold l;omega
  have vs : l < V.card := by unfold l r;split <;> omega
  let q : ℕ → Fin n := fun j => p (b+j)
  have sp : seqOn V q (l+1) := segment cy b (by omega)
  have atR (j) : q (r+j) = p j := by
    change p (b+(r+j)) = p j
    rw [← add_assoc]
    unfold r
    split
    · subst b;simp
    rw [show b + (V.card-b) = V.card by omega,add_comm,cy.2.1]
  have qr : q r = p 0 := by simpa using atR 0
  have ql : q l = p i := atR i
  by_cases many : G.card < l
  · refine ⟨by omega,fun le => ?_⟩
    unfold l r at many
    split at many
    · subst b;rw [show i+1=V.card by omega];simpa using (cy.2.1 0).symm
    rw [show b=i+1 by omega]
  have ex : ∃ j, ∀ a, a < l → q a = z → a = j := by
    by_cases hit : ∃ a < l, q a = z
    · obtain ⟨j,jl,hj⟩ := hit
      exact ⟨j,fun a al ha => sp.2 a (by omega) j (by omega) (ha.trans hj.symm)⟩
    exact ⟨0,fun a al ha => (hit ⟨a,al,ha⟩).elim⟩
  obtain ⟨j,loc⟩ := ex
  obtain ⟨a,lab,fr,sec⟩ := labels (by have := H.pos;omega) (not_lt.mp many) hg ht ne r j
  let D := fun x => if x = r then insert h F else insert (a x) (X (q x))
  have ds (x) : D x ⊆ insert (a x) (X (q x)) := by
    unfold D
    split
    · subst x;rw [qr,fr rl];exact insert_subset_insert _ sub
    exact Subset.refl _
  have del (x) (xl : x < l) : D x ⊆ X (q x) ∪ spare X :=
    (ds x).trans (insert_subset (mem_union_right _ (H.ss (lab.1 _ xl))) subset_union_left)
  have dis : separateAt D l := fun x xl y yl xy =>
    Disjoint.mono (ds x) (ds y) (augmented_dis u X H.best.hx
      (fun e => xy (sp.2 x (by omega) y (by omega) e)) (fun e => xy (lab.2 x xl y yl e))
      (H.ss (lab.1 x xl)) (H.ss (lab.1 y yl)))
  have go (x) (xl : x < l) : ride u X v V (D x) (q (x+1)) := by
    unfold D
    split
    · subst x;rw [atR];exact Or.inl ⟨_,Subset.refl _,dir⟩
    rename_i xr
    have choice (eq : p (b+x) = z) : a x = t ∨ a x = h := by
      have e := loc x xl eq
      subst x;exact Or.inl (sec xl xr)
    change ride u X v V (insert (a x) (X (p (b+x)))) (p (b+(x+1)))
    rw [← add_assoc]
    exact cap (b+x) _ (lab.1 _ xl) (fun bad =>
      xr (sp.2 x (by omega) r (by omega) ((show q x = p 0 from bad).trans qr.symm))) choice
  exfalso
  refine shortcut_mix u X v H.best sp D del dis go rl (L:=X (p 0) \ F)
    (by rw [qr];exact sdiff_subset) ?_ ⟨M,by rw [ql];exact ms,by simpa [q] using mg⟩
  simp only [D,if_true]
  exact disjoint_insert_left.mpr ⟨fun bad => (mem_filter.mp (H.ss hg)).2 (p 0) (mem_sdiff.mp bad).1,
    disjoint_sdiff_self_right⟩

lemma mixedResult (H : Env u X v G) (cy : tour V p) (sz : 2 ≤ V.card)
    (hg : h ∈ G) (ht : t ∈ G) (ne : t ≠ h)
    (cap : capable u X v G V p z h t) (F : Table n m)
    (sub : ∀ i ∈ V, F i ⊆ X i)
    (direct : ∀ i, i < V.card → gets u X (p (i+1)) (insert h (F (p i))))
    (only : ∀ i, i < V.card → ∀ b ∈ V, win u X b (insert h (F (p i))) → b = p (i+1))
    (low : ¬win u X (p 1) (X (p 0)))
    (outside : ∀ i, i < V.card → ∀ b, b ∉ V → ¬win u X b (F (p i) ∪ (X (p 0) \ F (p 0)))) :
    G.card + 2 ≤ V.card ∧ (V.card ≤ G.card + 2 →
      ∃ i, 0 < i ∧ i < V.card ∧ ∃ T ⊆ F (p i) ∪ (X (p 0) \ F (p 0)), gets u X (p (i+1)) T) := by
  obtain ⟨i,ip,il,b,bl,way,M,ms,mg⟩ := efx_priority_mixed_offer u X H.best.hu H.best.hx.1 cy sz
    h (H.ss hg) F sub direct only low outside
  have tests := cutback H cy hg ht ne (z:=z) (fun i g gm _ => cap i g gm) (sub _ (cy.1.1 0 (by omega))) (direct 0 (by omega))
    ip il bl way (ms.trans (union_subset_union (sub _ (cy.1.1 i il)) (Subset.refl _))) mg
  refine ⟨tests.1,fun le => ⟨i,ip,il,M,ms,?_⟩⟩
  rw [← tests.2 le];exact mg
end EfxPriorityPool
-- Choose the same direct offers on every turn of the cycle.
namespace EfxPriorityPool
open Finset EfxReach EfxRainbow
variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {X : Table n m} {v : Fin n}
variable {G : Bag m} {V : Finset (Fin n)} {p : ℕ → Fin n} {h t : Fin m} {z : Fin n}
lemma splitOffers (H : Env u X v G) (cy : tour V p) (pos : 0 < V.card)
    (hg : h ∈ G)
    (low : ∀ i, ∀ b ∈ V, ¬win u X b (X (p i)))
    (atH : ∀ i, sends u X (p i) h (p (i+1)))
    (only : ∀ i, ∀ b ∈ V, sends u X (p i) h b → b = p (i+1)) :
    ∃ F : Table n m, (∀ a ∈ V, F a ⊆ X a) ∧
      (∀ i, gets u X (p (i+1)) (insert h (F (p i)))) ∧
      (∀ i, ∀ b ∈ V, win u X b (insert h (F (p i))) → b = p (i+1)) := by
  classical
  have pick (a : Fin n) : ∃ A ⊆ X a, ∀ i, p i = a →
      gets u X (p (i+1)) (insert h A) := by
    by_cases av : a ∈ V
    swap
    · exact ⟨∅,empty_subset _,fun i e => (av (e ▸ tour_mem cy pos i)).elim⟩
    obtain ⟨j,_,rfl⟩ := cy.2.2 a av
    obtain ⟨T,ts,w⟩ := atH j
    have sub := erase_subset_erase h ts
    rw [erase_insert ((mem_filter.mp (H.ss hg)).2 (p j))] at sub
    have bv := tour_mem cy pos (j+1)
    have hm : h ∈ T := by
      by_contra no
      rw [erase_eq_of_notMem no] at sub
      have le : val u (p (j+1)) T ≤ val u (p (j+1)) (X (p j)) :=
        sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => (H.best.hu _ x).le)
      exact low j _ bv (w.2.trans_le le)
    refine ⟨T.erase h,sub,fun i e => ?_⟩
    have eq := only i _ bv (by rw [e];exact ⟨T,ts,w⟩)
    rw [insert_erase hm,← eq]
    exact w
  choose F sub get using pick
  refine ⟨F,fun a _ => sub a,fun i => get _ i rfl,?_⟩
  intro i b bv wb
  exact only i b bv ⟨_,insert_subset_insert _ (sub _),(get _ i rfl).1,wb⟩
end EfxPriorityPool
-- Outside a tour of all but one row, minimize the value of the discarded part to the remaining row.
set_option maxHeartbeats 2000000
namespace EfxPriorityPool
open Finset EfxReach EfxRainbow
variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {X : Table n m} {v : Fin n}
variable {G : Bag m} {V : Finset (Fin n)} {p : ℕ → Fin n} {h t : Fin m} {z : Fin n}
end EfxPriorityPool
open Finset EfxReach EfxRainbow EfxPriorityPool
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

theorem efx_priority_short_tour {n m : ℕ} {u : Fin n → Fin m → ℝ} {X : Table n m} {v : Fin n} {G : Bag m} {p : ℕ → Fin n} {h t : Fin m} {z : Fin n}
    (H : Env u X v G) {s : Fin n} (cy : tour (others s) p)
    (hg : h ∈ G) (ht : t ∈ G) (ne : t ≠ h)
    (cap : capable u X v G (others s) p z h t)
    (low : ∀ i, ∀ j ∈ others s, ¬win u X i (X j))
    (atH : ∀ i, sends u X (p i) h (p (i+1)))
    (only : ∀ i, ∀ b ∈ others s, sends u X (p i) h b → b = p (i+1)) : False := by
  have num := H.size
  have pos := H.pos
  have size : (others s).card = G.card + 1 := by
    simp only [others,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin];omega
  obtain ⟨F,sub,dir,uniq⟩ := splitOffers H cy (by omega) hg
    (fun i b _ => low _ _ (tour_mem cy (by omega) i)) atH only
  obtain ⟨a,ha,small⟩ := (others s).exists_min_image
    (fun a => val u s (X a \ F a)) (card_pos.mp (by omega))
  obtain ⟨d,_,eq⟩ := cy.2.2 a ha
  subst a
  let q := fun i => p (d+i)
  have cq : tour (others s) q := shift cy d
  have outside (i) (_ : i < (others s).card) (b) (hb : b ∉ others s) :
      ¬win u X b (F (q i) ∪ (X (q 0) \ F (q 0))) := by
    have be : b = s := by by_contra bad;exact hb (mem_erase.mpr ⟨bad,mem_univ _⟩)
    subst b
    have mem := tour_mem cy (by omega) (d+i)
    have le : val u s (X (q 0) \ F (q 0)) ≤ val u s (X (q i) \ F (q i)) := small _ mem
    apply not_lt_of_ge
    apply le_trans _ (le_of_not_gt (low s (q i) mem))
    unfold EfxPriorityPool.val additive_valuation
    calc
      _ ≤ (∑ x ∈ F (q i), u s x) + ∑ x ∈ X (q 0) \ F (q 0), u s x := by
        rw [← Finset.sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun x _ => (H.best.hu s x).le)
      _ ≤ (∑ x ∈ F (q i), u s x) + ∑ x ∈ X (q i) \ F (q i), u s x := add_le_add le_rfl le
      _ = _ := by rw [add_comm]; exact sum_sdiff (sub _ mem)
  have cp : capable u X v G (others s) q z h t := by
    intro i g h' cond
    simpa only [q,Nat.add_assoc] using cap (d+i) g h' cond
  have bound := (mixedResult H cq (by omega) hg ht ne cp F sub
    (fun i _ => by simpa only [q,Nat.add_assoc] using dir (d+i))
    (fun i _ b hb h => by simpa only [q,Nat.add_assoc] using uniq (d+i) b hb h)
    (low _ _ (cq.1.1 0 (by omega))) outside).1
  omega
