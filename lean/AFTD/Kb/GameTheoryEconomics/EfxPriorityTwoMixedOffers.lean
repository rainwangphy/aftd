import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxPriorityCompressedTour
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.EfxPriorityDoubleInsertion
import AFTD.Kb.GameTheoryEconomics.EfxRainbowForcedOrder
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation

/-!
# efx_priority_two_mixed_offers

Topic: fair_division   Node: 3b3a4103c2ff

Provenance: helper lemma. OP-7, IN-3640. Partial EFX via a fixed priority bundle. Compare arXiv:2102.10654, Sections 4 and 5.

Under the stated strict-improvement maximality, a full tour with n−2 labels and one fixed initial label cannot support two mixed safe gains. The first uses part of a noninitial seat and the initial discard, improving the next agent. The second uses a different retained part and the first donor’s discard, improving an agent whose forward path to that donor of the retained part passes the first donor.
-/

namespace EfxPriorityPool
open Finset EfxReach EfxRainbow
variable {n m : ℕ} (u : Fin n → Fin m → ℝ) (X : Table n m)
end EfxPriorityPool
open Finset EfxReach EfxRainbow EfxPriorityPool
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

theorem efx_priority_two_mixed_offers {n m : ℕ} (u : Fin n → Fin m → ℝ) (X : Table n m)
    {p : ℕ → Fin n} (hn : 4 ≤ n)
    (cy : tour univ p) (hx : pass u X)
    (no : ∀ Y : Table n m, pass u Y → (∀ i, Y i = X i ∨ win u X i (Y i)) →
          ∀ i, ¬ win u X i (Y i))
    (G : Bag m) (ss : G ⊆ spare X) (num : n = G.card+2)
    (h t : Fin m) (hg : h ∈ G) (ht : t ∈ G) (hne : t ≠ h)
    (F : Table n m) (sub : ∀ b, F b ⊆ X b)
    (direct : ∀ i, i < n → gets u X (p (i+1)) (insert h (F (p i))))
    (moves : ∀ i, 1 ≤ i → i < n → ∀ g ∈ G, sends u X (p i) g (p (i+1)))
    {a i b : ℕ} (ap : 0 < a) (al : a < n) (il : i < n) (bl : b < n) (_ai : i ≠ a)
    (path : (b ≤ a ∧ a < i) ∨ (i < b ∧ (b ≤ a ∨ a < i)))
    {A M : Bag m} (asub : A ⊆ F (p a) ∪ (X (p 0) \ F (p 0))) (ag : gets u X (p (a+1)) A)
    (msub : M ⊆ F (p i) ∪ (X (p a) \ F (p a))) (mg : gets u X (p b) M) : False := by
  classical
  -- Rotate the tour to put the winner of M first. Indices d and l locate
  -- the two mixed donors, and z locates the exceptional donor.
  have size : (univ : Finset (Fin n)).card = n := by simp
  let q (r : ℕ) := p (b+r)
  have cq : tour univ q := shift cy b
  have same (r s) (hr : r < n) (hs : s < n) (eq : q r = q s) : r = s :=
    cq.1.2 r (by omega) s (by omega) eq
  let loc (j : ℕ) := if b ≤ j then j-b else n+j-b
  have atLoc (j w : ℕ) : q (loc j+w) = p (j+w) := by
    have per := cy.2.1 (j+w)
    rw [size] at per
    unfold q loc
    split
    · rw [show b+(j-b+w) = j+w by omega]
    rw [show b+(n+j-b+w) = j+w+n by omega,per]
  have locEq (j : ℕ) : q (loc j) = p j := atLoc j 0
  let d := loc a
  let l := loc i
  let z := loc 0
  have dl : d < l := by unfold d l loc; split <;> split <;> omega
  have ln : l < n := by unfold l loc; split <;> omega
  have zn : z < n := by unfold z loc; split <;> omega
  have dz : d ≠ z := by unfold d z loc; split <;> split <;> omega
  have first : M ⊆ F (q l) ∪ (X (q d) \ F (q d)) := by
    simp only [d,l,locEq];exact msub
  have other : A ⊆ F (q d) ∪ (X (q z) \ F (q z)) := by
    simp only [d,z,locEq];exact asub
  have index (r : ℕ) (hr : r < n) : ∃ j < n, loc j = r := by
    by_cases lt : b+r < n
    · exact ⟨b+r,lt,by unfold loc;split <;> omega⟩
    exact ⟨b+r-n,by omega,by unfold loc;split <;> omega⟩
  -- If z lies on the path, d uses A. Otherwise d takes label h.
  let S := if z ≤ l then (range l).erase d else range l
  let fixed := if z ≤ l then z else d
  have limit : S.card ≤ G.card := by
    unfold S
    split
    · rw [card_erase_of_mem (mem_range.mpr dl),card_range];omega
    rw [card_range];omega
  obtain ⟨lab,lmem,linj,pin,_⟩ := preset S G limit hg ht hne fixed fixed
  let recv (r : ℕ) := if r < l then q (r+1) else if r = l then q 0 else q r
  let dst (w : ℕ) (x : Fin m) :=
    if w = d ∧ x ∉ F (q w) then l else
    if w = z ∧ z ≤ l ∧ x ∉ F (q w) then d else w
  let fromSeat (r : ℕ) (x : Fin m) := ∃ w < n, x ∈ X (q w) ∧ dst w x = r
  have fromF (r) (hr : r < n) (x) (xf : x ∈ F (q r)) : fromSeat r x :=
    ⟨r,hr,sub _ xf,by simp [dst,xf]⟩
  let valid (r : ℕ) (D : Bag m) :=
    (r ≤ l → gets u X (recv r) D) ∧ (l < r → D = X (recv r)) ∧
    ∀ x ∈ D, (r ∈ S ∧ x = lab r) ∨ fromSeat r x
  have build (r : ℕ) : ∃ D, r < n → valid r D := by
    by_cases hr : r < n
    swap
    · exact ⟨∅,fun h => (hr h).elim⟩
    by_cases beyond : l < r
    · refine ⟨X (q r),fun _ => ⟨fun h => (beyond.not_ge h).elim,
        fun _ => by simp [recv,beyond.ne',beyond.not_gt],fun x xm => Or.inr ⟨r,hr,xm,?_⟩⟩⟩
      have rd : r ≠ d := by omega
      have noZ : ¬(r = z ∧ z ≤ l ∧ x ∉ F (q r)) := by omega
      simp only [dst,rd,false_and,if_false,noZ]
    by_cases rl : r = l
    · subst r
      refine ⟨M,fun _ => ⟨fun _ => by simpa [recv,q] using mg,fun h => (beyond h).elim,
        fun x hx' => Or.inr ?_⟩⟩
      rcases mem_union.mp (first hx') with xf|xl
      · exact fromF l ln x xf
      obtain ⟨xm,xn⟩ := mem_sdiff.mp xl
      exact ⟨d,by omega,xm,by simp [dst,xn]⟩
    have before : r < l := by omega
    have recvr : recv r = q (r+1) := if_pos before
    by_cases mix : r = d ∧ z ≤ l
    · obtain ⟨eq,zl⟩ := mix
      subst r
      refine ⟨A,fun _ => ⟨fun _ => by rw [recvr,show q (d+1) = p (a+1) from atLoc a 1];exact ag,
        fun h => (beyond h).elim,fun x hx' => Or.inr ?_⟩⟩
      rcases mem_union.mp (other hx') with xf|xl
      · exact fromF d hr x xf
      obtain ⟨xm,xn⟩ := mem_sdiff.mp xl
      exact ⟨z,zn,xm,by simp [dst,dz.symm,zl,xn]⟩
    have rs : r ∈ S := by
      unfold S
      split
      · exact mem_erase.mpr ⟨by omega,mem_range.mpr before⟩
      exact mem_range.mpr before
    obtain ⟨j,jl,jr⟩ := index r hr
    have qr : q r = p j := by rw [← jr,locEq]
    have nxt : recv r = p (j+1) := by rw [recvr,← jr,atLoc]
    by_cases fix : r = fixed
    · have eql : lab r = h := by rw [fix] at rs ⊢;exact pin rs
      refine ⟨insert h (F (q r)),fun _ => ⟨fun _ => by rw [nxt,qr];exact direct j jl,
        fun h => (beyond h).elim,fun x hx' => ?_⟩⟩
      rcases mem_insert.mp hx' with xh|xf
      · exact Or.inl ⟨rs,xh.trans eql.symm⟩
      exact Or.inr (fromF r hr x xf)
    unfold fixed at fix
    have rz : r ≠ z := by split at fix <;> omega
    have rd : r ≠ d := by split at fix <;> omega
    have jpos : 1 ≤ j := Nat.pos_of_ne_zero fun eq => rz (jr.symm.trans (congrArg loc eq))
    obtain ⟨D,ds,dg⟩ := moves j jpos jl _ (lmem r rs)
    refine ⟨D,fun _ => ⟨fun _ => by rw [nxt];exact dg,fun h => (beyond h).elim,
      fun x hx' => ?_⟩⟩
    rcases mem_insert.mp (ds hx') with xg|xm
    · exact Or.inl ⟨rs,xg⟩
    exact Or.inr ⟨r,hr,by rw [qr];exact xm,by simp [dst,rz,rd]⟩
  choose W hw using build
  have free (r x) (hr : r ∈ S) (eq : x = lab r) (j) : ¬ fromSeat j x := by
    rintro ⟨w,_,xm,_⟩
    exact (mem_filter.mp (ss (lmem r hr))).2 (q w) (eq ▸ xm)
  have uniq (r l : ℕ) (hr : r < n) (hl : l < n)
      (x) (xr : x ∈ W r) (xl : x ∈ W l) : r = l := by
    rcases (hw r hr).2.2 x xr with ⟨rs,eq⟩|old
    · rcases (hw l hl).2.2 x xl with ⟨ls,eq'⟩|old
      · exact linj r rs l ls (eq.symm.trans eq')
      exact (free _ _ rs eq l old).elim
    rcases (hw l hl).2.2 x xl with ⟨ls,eq⟩|old'
    · exact (free _ _ ls eq r old).elim
    obtain ⟨w,wh,xw,we⟩ := old
    obtain ⟨z,zh,xz,ze⟩ := old'
    have wz : w = z := by
      apply same w z wh zh
      by_contra h
      exact disjoint_left.mp (hx.1 _ _ h) xw xz
    subst z
    exact we.symm.trans ze
  have allpos (c) : ∃ j < n, recv j = c := by
    obtain ⟨j,hj,eq⟩ := cq.2.2 c (mem_univ _)
    rw [size] at hj
    by_cases jz : j = 0
    · subst j
      exact ⟨l,ln,by simpa [recv] using eq⟩
    by_cases jl : j ≤ l
    · exact ⟨j-1,by omega,by rw [show recv (j-1) = q (j-1+1) from if_pos (by omega),
        Nat.sub_add_cancel (by omega),eq]⟩
    exact ⟨j,hj,by simp [recv,show ¬j < l by omega,show j ≠ l by omega,eq]⟩
  choose idx idxlt idxeq using allpos
  let Y (c) := W (idx c)
  have gain (c) (hc : idx c ≤ l) : gets u X c (Y c) := by
    have h := (hw _ (idxlt c)).1 hc
    rw [idxeq] at h
    exact h
  have each (c) : Y c = X c ∨ gets u X c (Y c) := by
    by_cases hc : idx c ≤ l
    · exact Or.inr (gain c hc)
    have h := (hw _ (idxlt c)).2.1 (lt_of_not_ge hc)
    rw [idxeq] at h
    exact Or.inl h
  have good : pass u Y := by
    constructor
    · intro c e ne
      refine disjoint_left.mpr (fun x xc xe => ne ?_)
      have eq := uniq _ _ (idxlt c) (idxlt e) x xc xe
      exact (idxeq c).symm.trans ((congrArg recv eq).trans (idxeq e))
    intro c e x xe
    have weak : own u X c ≤ val u c (Y c) := by
      rcases each c with eq|up
      · rw [eq]
      exact up.2.le
    apply le_trans _ weak
    rcases each e with eq|up
    · rw [eq] at xe ⊢
      exact hx.2 c e x xe
    exact up.1 c x xe
  have start : idx (q 0) ≤ l := by
    by_contra! gt
    have eq := idxeq (q 0)
    rw [show recv (idx (q 0)) = q (idx (q 0)) by simp [recv,gt.ne',gt.not_gt]] at eq
    have := same _ _ (idxlt _) (by omega) eq
    omega
  exact no Y good (fun c => (each c).imp_right And.right) (q 0) (gain _ start).2
