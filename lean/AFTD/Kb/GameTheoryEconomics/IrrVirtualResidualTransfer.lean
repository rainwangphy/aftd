import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IrrAdjacentGainDecomposition

/-!
# irr_virtual_residual_transfer

Topic: fair_division   Node: c37195e5a067

Provenance: helper lemma. IN-4002. OP-339, arXiv:2610.23040 Conjecture 3.14 and Appendix A.3. The paper treats four goods. See state/campaigns/iterated_round_robin_two_agents_adjacent_swaps_converges/virtual.md and experiment 102841.

For an oriented swing from b to c at x,y on a positive number of goods write d for the size of the common lower set of x in b. For every natural k at most d and every good p, either its virtual residual is the same in b and c or k equals d and the residual changes from the common lower set of x in b to x inserted into its common lower set in c. At k equal to d this last pair of identities always holds at p equal to x. The virtual residual begins with the common lower set of p. If its size is below k insert p. Otherwise remove the best remaining good on alternating turns until k remain, starting one turn earlier than in a draft with that many goods left.
-/

set_option maxHeartbeats 1000000
namespace RRV
open Finset
variable {m : ℕ} [NeZero m] {b c : B m} {i : I} {x y : G m} {s : Lot m} {k : ℕ}

def start (m r : ℕ) : I := actor (m-(r+1))
noncomputable def rest (b : B m) (k : ℕ) (s : Lot m) : Lot m :=
  if h : k < s.card then rest b k (s.erase (top b (start m s.card) s)) else s
termination_by s.card
decreasing_by exact card_erase_lt_of_mem (top_mem b _ (card_pos.mp (by omega)))
lemma rest_step (b : B m) (h : k < s.card) :
    rest b k s = rest b k (s.erase (top b (start m s.card) s)) := by
  rw [rest,dif_pos h]
lemma rest_stop (b : B m) (h : s.card ≤ k) : rest b k s = s := by
  rw [rest,dif_neg h.not_gt]
lemma rest_lower (lo : Lower b s) (k : ℕ) : Lower b (rest b k s) ∧ (rest b k s).card ≤ k := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : k < s.card
    · rw [rest_step b h]
      exact ih _ (erase_ssubset (top_mem b _ (card_pos.mp (by omega)))) (lo.pop _)
    rw [rest_stop b (le_of_not_gt h)]
    exact ⟨lo,le_of_not_gt h⟩
lemma Pair.rest_same (e : Pair b c i x y) (h : x ∈ s → y ∉ s) (k : ℕ) :
    rest b k s = rest c k s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases g : k < s.card
    · rw [rest_step b g,rest_step c g,e.agree h]
      have sub := erase_ssubset (top_mem c (start m s.card) (card_pos.mp (by omega : 0 < s.card)))
      exact ih _ sub (fun hx hy => h (sub.1 hx) (sub.1 hy))
    rw [rest_stop b (le_of_not_gt g),rest_stop c (le_of_not_gt g)]

noncomputable def residual (b : B m) (k : ℕ) (p : G m) : Lot m :=
  if (down b p).card < k then insert p (down b p) else rest b k (down b p)
lemma residual_lower (b : B m) (k : ℕ) (p : G m) :
    Lower b (residual b k p) ∧ (residual b k p).card ≤ k := by
  unfold residual
  split
  · constructor
    · intro x hx
      rcases mem_insert.mp hx with rfl|g
      · exact subset_insert _ _
      exact Subset.trans (down_lower b p x g) (subset_insert _ _)
    rw [card_insert_of_notMem (down_ne b p)]
    omega
  exact rest_lower (down_lower b p) k

lemma Swing.yd_top (e : Swing b c i x y) : top b i (down b x) = y := by
  apply top_eq b i e.yd
  intro z hz zy
  exact e.near z (by rintro rfl; exact down_ne b _ hz) zy (mem_down.mp hz i)

lemma Swing.pivot_change (e : Swing b c i x y) :
    residual b (down b x).card x = down b x ∧
    residual c (down b x).card x = insert x (down c x) := by
  have h : (down c x).card < (down b x).card := by rw [e.remove]; exact card_erase_lt_of_mem e.yd
  unfold residual
  rw [if_neg (lt_irrefl _),if_pos h,rest_stop b le_rfl]
  exact ⟨rfl,rfl⟩
lemma Swing.pivot_same (e : Swing b c i x y) (hk : k < (down b x).card) :
    residual b k x = residual c k x := by
  have h : k ≤ (down c x).card := by rw [e.remove,card_erase_of_mem e.yd]; omega
  have time : start m (down b x).card = i := e.time
  unfold residual
  rw [if_neg hk.le.not_gt,if_neg h.not_gt,e.remove,rest_step b hk,time,e.yd_top]
  exact e.toPair.rest_same (fun hx => (down_ne b x (mem_of_mem_erase hx)).elim) k

lemma next_start {r : ℕ} (h : r < m) (hr : 0 < r) :
    start m (r-1) = opp (start m r) := by
  unfold start
  rw [← act_succ, show m - (r - 1 + 1) = m - (r + 1) + 1 by omega]

lemma top_keep {z : G m} {j : I} (hs : s.Nonempty) (h : top b j s = z) (n : z ≠ y) :
    top b j (s.erase y) = z := by
  subst z
  refine top_eq b j (mem_erase.mpr ⟨n, top_mem b j hs⟩) ?_
  intro z hz ne
  exact top_lt b j (mem_of_mem_erase hz) ne.symm

lemma Pair.opp_agree (e : Pair b c i x y) (s : Lot m) :
    top b (opp i) s = top c (opp i) s := by
  rcases s.eq_empty_or_nonempty with emp|hs
  · simp [emp,top]
  by_contra h
  exact opp_ne _ (e.diff hs h).1

def Shift (b c : B m) (x : G m) (k : ℕ) (s t : Lot m) : Prop :=
  s = t ∨ (k = (down b x).card ∧ s = down b x ∧ t = insert x (down c x))

lemma Swing.diverges (e : Swing b c i x y) (lo : Lower b s) (cap : s.card < m)
    (hk : k ≤ (down b x).card)
    (ji : start m s.card = i) (a : top b i s = x) (d : top c i s = y) :
    Shift b c x k (rest b k s) (rest c k s) := by
  have yp := e.yd
  have hs : s.Nonempty := by
    by_contra g
    rw [not_nonempty_iff_eq_empty.mp g] at a d
    simp [top] at a d
    exact e.ne (a.symm.trans d)
  have xm : x ∈ s := a ▸ top_mem b i hs
  have ym : y ∈ s := d ▸ top_mem c i hs
  have size : (down b x).card + 2 ≤ s.card := by
    have h := down_inside lo xm
    have t : start m (down b x).card = i := e.time
    have q := next_start cap (by omega)
    by_contra! g
    rw [show s.card-1 = (down b x).card by omega,ji,t] at q
    exact opp_ne i q.symm
  let z := top b (opp i) s
  have zm : z ∈ s := top_mem b _ hs
  have zy : z ≠ y := by
    have h : pos b (opp i) z ≤ pos b (opp i) x := top_le b _ xm
    exact fun a => (a ▸ h : pos b (opp i) y ≤ pos b (opp i) x).not_gt e.rival
  have zx : z ≠ x := by
    intro f
    have h : s.erase x ⊆ down b x := by
      intro u hu
      obtain ⟨ux,us⟩ := mem_erase.mp hu
      refine mem_down.mpr fun j => ?_
      by_cases jx : j = i
      · rw [jx, ← a]
        exact top_lt b i us (by rw [a];exact ux.symm)
      rw [other jx, ← f]
      exact top_lt b _ us (by change z ≠ u; rw [f]; exact ux.symm)
    have small := card_le_card h
    rw [card_erase_of_mem xm] at small
    omega
  have zc : top c (opp i) s = z := (e.toPair.opp_agree s).symm
  have hxn : z ∈ s.erase x := mem_erase.mpr ⟨zx,zm⟩
  have hyn : z ∈ s.erase y := mem_erase.mpr ⟨zy,zm⟩
  have left : rest b k s = rest b k ((s.erase x).erase z) := by
    have hx := card_erase_of_mem xm
    have j : start m (s.erase x).card = opp i := by rw [hx,next_start cap (by omega),ji]
    rw [rest_step b (show k < s.card by omega),ji,a,
      rest_step b (show k < (s.erase x).card by omega),j,top_keep hs (rfl : top b (opp i) s = z) zx]
  have right : rest c k s = rest c k ((s.erase y).erase z) := by
    have hy := card_erase_of_mem ym
    have j : start m (s.erase y).card = opp i := by rw [hy,next_start cap (by omega),ji]
    rw [rest_step c (show k < s.card by omega),ji,d,
      rest_step c (show k < (s.erase y).card by omega),j,top_keep hs zc zy]
  rw [left,right]
  have lc : ((s.erase x).erase z).card = s.card - 2 := by
    rw [card_erase_of_mem hxn,card_erase_of_mem xm]; omega
  have rc : ((s.erase y).erase z).card = s.card - 2 := by
    rw [card_erase_of_mem hyn,card_erase_of_mem ym]; omega
  by_cases done : s.card - 2 ≤ k
  · have kd : k = (down b x).card := by omega
    have main : (s.erase x).erase z = down b x := by
      symm
      apply eq_of_subset_of_card_le _ (by omega)
      intro u hu
      have us := lo x xm hu
      refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,us⟩⟩
      · intro g
        subst u
        exact (top_le b (opp i) xm).not_gt (mem_down.mp hu (opp i))
      rintro rfl
      exact down_ne b _ hu
    refine Or.inr ⟨kd,?_,?_⟩
    · rw [rest_stop b (by omega : ((s.erase x).erase z).card ≤ k),main]
    rw [rest_stop c (by omega : ((s.erase y).erase z).card ≤ k),e.remove,← main]
    ext w
    simp only [mem_insert,mem_erase]
    by_cases wx : w = x
    · subst w
      simp [zx.symm,e.ne,xm]
    simp [wx,and_comm,and_assoc]
  left
  have j : start m (s.card-2) = i := by
    rw [show s.card-2 = s.card-1-1 by omega,
      next_start (by omega : s.card-1 < m) (by omega),next_start cap (by omega),ji,opp_opp]
  have bl : top b i ((s.erase x).erase z) = y :=
    top_keep ⟨z,hxn⟩ (e.toPair.snd ym a) zy.symm
  have cr : top c i ((s.erase y).erase z) = x :=
    top_keep ⟨z,hyn⟩ (e.toPair.rev.snd xm d) zx.symm
  have shared : ((s.erase x).erase z).erase y = ((s.erase y).erase z).erase x := by
    ext w
    simp only [mem_erase]
    tauto
  rw [rest_step b (by omega : k < ((s.erase x).erase z).card),
    rest_step c (by omega : k < ((s.erase y).erase z).card),lc,rc,j,bl,cr,shared]
  exact e.toPair.rest_same (fun hx => (notMem_erase _ _ hx).elim) k

lemma Swing.follow (e : Swing b c i x y) (lo : Lower b s) (cap : s.card < m)
    (hk : k ≤ (down b x).card) : Shift b c x k (rest b k s) (rest c k s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : k < s.card
    · have hs : s.Nonempty := card_pos.mp (by omega)
      let j := start m s.card
      by_cases a : top b j s = top c j s
      · rw [rest_step b h,rest_step c h,← a]
        have sub := erase_ssubset (top_mem b j hs)
        exact ih _ sub (lo.pop j) (lt_trans (card_lt_card sub) cap)
      obtain ⟨ji,g,f⟩ := e.toPair.diff hs a
      rw [ji] at g f
      exact e.diverges lo cap hk ji g f
    exact Or.inl ((rest_stop b (le_of_not_gt h)).trans (rest_stop c (le_of_not_gt h)).symm)

lemma Swing.shift (e : Swing b c i x y) (p : G m) (hk : k ≤ (down b x).card) :
    Shift b c x k (residual b k p) (residual c k p) := by
  by_cases n : p = x
  · subst p
    rcases hk.eq_or_lt with eq|lt
    · subst k
      exact Or.inr ⟨rfl,e.pivot_change⟩
    exact Or.inl (e.pivot_same lt)
  unfold residual
  rw [e.fixed n]
  split
  · exact Or.inl rfl
  exact e.follow (down_lower b p) (down_small b p) hk

end RRV

open RRV Finset

theorem irr_virtual_residual_transfer {m : ℕ} [NeZero m] {b c : RRV.B m}
    {i : Fin 2} {x y : Fin m} (e : RRV.Swing b c i x y) {k : ℕ}
    (hk : k ≤ (RRV.down b x).card) :
    (∀ p, RRV.Shift b c x k (RRV.residual b k p) (RRV.residual c k p)) ∧
    (RRV.residual b (RRV.down b x).card x = RRV.down b x ∧
     RRV.residual c (RRV.down b x).card x = insert x (RRV.down c x)) := by
  exact ⟨fun p => e.shift p hk,e.pivot_change⟩
