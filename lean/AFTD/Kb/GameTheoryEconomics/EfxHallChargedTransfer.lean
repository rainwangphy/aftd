import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxHallFreeColumn
import AFTD.Kb.GameTheoryEconomics.EfxHallPileObstruction
import AFTD.Kb.GameTheoryEconomics.EfxHallDeficiencyTransport
import AFTD.Kb.GameTheoryEconomics.EfxHallDeficiencyCut
import AFTD.Kb.GameTheoryEconomics.EfxHallPileStart
import AFTD.Kb.GameTheoryEconomics.EfxOffersCharityBound
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.BalancedBinaryStrictHall
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation

/-!
# efx_hall_charged_transfer

Topic: fair_division   Node: 414c48a82f7a

Provenance: helper lemma. OP-7, IN-4063. From steps 91 and 93 and the deficiency argument of epmms_extremal_hall_obstruction and balanced_binary_strict_hall. Compare arXiv:2102.10654 §4, arXiv:2612.45371 §3, arXiv:1811.10859 and arXiv:2612.29275. Experiments 103497, 103530 and 103550. See state/campaigns/efx_additive_exists_of_five_le/deficiency.md.

Use nonnegative values and an optimal valid cut minimizing maximum list deficiency and then the goods in the neighborhood of its largest maximizing group S. Let p be an unused exterior seat in a reference assignment. Inside S the reference payment is a largest test, outside it is an assigned paying prize, and all references cover p. For a row required in every maximizing group take a highest test B at h. Replace h by the ordinary B, moving all discards to p and keeping any mark away from h. Some row has a test at p strictly exceeding its reference.
-/

set_option maxHeartbeats 1600000
open Finset E3130 ReserveOne EfxDeficit
set_option maxHeartbeats 1600000
open Finset E3130 ReserveOne EfxTwin EfxDeficit
namespace EfxDeficit
variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {X Y : Cut n m} {S H : Finset (Fin n)}
   {p : Fin n} {f : Fin n → Fin n} {A : Fin n → Bag m}

def reference (u : Fin n → Fin m → ℝ) (X : Cut n m) (S H : Finset (Fin n))
    (p : Fin n) (f : Fin n → Fin n) (A : Fin n → Bag m) :=
  outsidePay u X S H f A ∧ p ∉ H ∧ (∀ i, i ∉ S → f i ≠ p) ∧
  (∀ i ∈ S, (∃ j, test X j (A i)) ∧ pays u X i (A i)) ∧
  ∀ i B, prize X p B → EfxTwin.V (u i) B ≤ EfxTwin.V (u i) (A i)

lemma quote (u : Fin n → Fin m → ℝ) (hm : n < m) (v : valid X)
    (pk : PeakAt (lists u X) S) (pos : 0 < gap (lists u X) S) :
    ∃ p f A, reference u X S (nb (lists u X) S) p f A := by
  classical
  have lt : (nb (lists u X) S).card < S.card := by unfold gap at pos;omega
  obtain ⟨f,W,p,ass,out,no,low⟩ := efx_hall_free_column u (surplus pk) lt
  choose j B ht hp using top u v hm
  let A (i) := if i ∈ S then B i else W i
  refine ⟨p,f,A,⟨ass.1,fun i io => ?_⟩,out,no,?_,?_⟩
  · simpa [A,io] using ass.2 i io
  · intro i ii
    simp only [A,if_pos ii]
    exact ⟨⟨j i,ht i⟩,hp i⟩
  intro i C cp
  unfold A
  split
  next hi =>
    apply le_of_not_gt
    intro high
    exact out (incl hi (edge.mpr ⟨C,cp,fun a Q qt => (hp i a Q qt).trans high.le⟩))
  next hi => exact low i hi C cp

lemma paid (r : reference u X S H p f A) (i) : pays u X i (A i) := by
  by_cases hi : i ∈ S
  · exact (r.2.2.2.1 i hi).2
  exact (r.1.2 i hi).2

lemma claimant (hu : ∀ i g, 0 ≤ u i g) {i : Fin n} {B : Bag m}
    (off : ∀ j, j ≠ p → ∀ T, test Y j T → EfxTwin.V (u i) T ≤ EfxTwin.V (u i) B)
    (obj : ¬pays u Y i B) : p ∈ lists u Y i := by
  classical
  unfold pays at obj
  push Not at obj
  obtain ⟨k,T,kt,lt⟩ := obj
  have eq : k = p := Classical.byContradiction fun ne => lt.not_ge (off k ne T kt)
  subst k
  let D := univ.filter (test Y p)
  obtain ⟨Q,q,topQ⟩ := D.exists_max_image (EfxTwin.V (u i))
    ⟨T,mem_filter.mpr ⟨mem_univ _,kt⟩⟩
  obtain ⟨L,pl,le⟩ := covers hu i p (mem_filter.mp q).2
  refine edge.mpr ⟨L,pl,fun a C ct => ?_⟩
  by_cases ap : a = p
  · subst a;exact (topQ _ (mem_filter.mpr ⟨mem_univ _,ct⟩)).trans le
  exact ((off a ap _ ct).trans lt.le).trans ((topQ _ (mem_filter.mpr ⟨mem_univ _,kt⟩)).trans le)

def slides (X Y : Cut n m) (p : Fin n) (H : Finset (Fin n)) :=
  (∀ j, j ∉ H → j ≠ p → Y.1 j = X.1 j ∧ (Y.2 = some j ↔ X.2 = some j)) ∧
  ∀ C, prize X p C → ∃ D, prize Y p D ∧ C ⊆ D

lemma preserve {h : Fin n} {B : Bag m}
    (hu : ∀ i g, 0 ≤ u i g) (r : reference u X S H p f A)
    (out : extra (lists u X) S H) (bt : test X h B)
    (step : move X Y H h B) (side : slides X Y p H)
    (low : ∀ i, i ∉ S → ∀ C, test Y p C → EfxTwin.V (u i) C ≤ EfxTwin.V (u i) (A i)) :
    extra (lists u Y) S H := by
  have keep {i : Fin n} {L : Bag m} (pa : pays u X i L) (j) (jp : j ≠ p) (C) (ct : test Y j C) :
      EfxTwin.V (u i) C ≤ EfxTwin.V (u i) L := by
    by_cases nh : j ∈ H
    · by_cases e : j = h
      · subst j
        rw [test,if_neg step.2.2.1] at ct
        obtain ⟨g,_,rfl⟩ := ct
        apply (rise hu i (erase_subset _ _)).trans
        rw [step.2.1]
        exact pa _ _ bt
      obtain ⟨eq,plain⟩ := step.2.2.2 j nh e
      exact pa j C (by simpa only [test,eq,plain] using ct)
    obtain ⟨eq,plain⟩ := side.1 j nh jp
    exact pa j C (by simpa only [test,eq,plain] using ct)
  apply surplus_after out r.1.1 r.2.1 r.2.2.1
  · intro i io
    obtain ⟨eq,plain⟩ := side.1 (f i) (mem_sdiff.mp (r.1.1.2 i io)).2 (r.2.2.1 i io)
    obtain ⟨pr,pa⟩ := r.1.2 i io
    refine edge.mpr ⟨A i,by simpa only [prize,eq,plain] using pr,fun j C ct => ?_⟩
    by_cases jp : j = p
    · subst j;exact low i io C ct
    exact keep pa j jp C ct
  intro i _ j old jh gone
  obtain ⟨L,pr,pa⟩ := edge.mp old
  by_cases uy : pays u Y i L
  · by_cases jp : j = p
    · subst j
      obtain ⟨D,pd,sub⟩ := side.2 L pr
      exact edge.mpr ⟨D,pd,fun a C ct => (uy _ _ ct).trans (rise hu i sub)⟩
    obtain ⟨eq,plain⟩ := side.1 j jh jp
    exact False.elim (gone (edge.mpr ⟨L,by simpa only [prize,eq,plain] using pr,uy⟩))
  exact claimant hu (keep pa) uy
end EfxDeficit

set_option maxHeartbeats 1600000
open Finset E3130 ReserveOne EfxTwin EfxDeficit
namespace EfxDeficit
variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {X Y : Cut n m} {S H : Finset (Fin n)}
   {p h : Fin n} {f : Fin n → Fin n} {A : Fin n → Bag m} {B : Bag m}

def pour (X : Cut n m) (h : Fin n) (B : Bag m) (p : Fin n) : Cut n m :=
  (fun j => if j = h then B else if j = p then X.1 p ∪ (X.1 h \ B) else X.1 j,
   if X.2 = some h then none else X.2)

lemma pours (v : valid X) (ph : p ∉ H) (hh : h ∈ H) (bs : B ⊆ X.1 h) :
    move X (pour X h B p) H h B ∧ slides X (pour X h B p) p H := by
  classical
  let Y := pour X h B p
  have hp : h ≠ p := by rintro rfl;exact ph hh
  have hB : Y.1 h = B := by simp [Y,pour]
  have pp : Y.1 p = X.1 p ∪ (X.1 h \ B) := by simp [Y,pour,Ne.symm hp]
  have ps : X.1 p ⊆ Y.1 p := by rw [pp];exact subset_union_left
  have flag (j) (jh : j ≠ h) : (Y.2 = some j ↔ X.2 = some j) := by
    by_cases e : X.2 = some h
    · simp [Y,pour,e,Ne.symm jh]
    simp [Y,pour,e]
  have plain : Y.2 ≠ some h := by by_cases e : X.2 = some h <;> simp [Y,pour,e]
  have off (j) (jh : j ≠ h) (jp : j ≠ p) : Y.1 j = X.1 j ∧ (Y.2 = some j ↔ X.2 = some j) :=
    ⟨by simp [Y,pour,jh,jp],flag j jh⟩
  have sub (j) (jp : j ≠ p) : Y.1 j ⊆ X.1 j := by
    by_cases e : j = h
    · subst j;rw [hB];exact bs
    rw [(off j e jp).1]
  have sep (j) (jp : j ≠ p) : Disjoint (Y.1 p) (Y.1 j) := by
    rw [pp,disjoint_union_left]
    refine ⟨(v.1 p j (Ne.symm jp)).mono_right (sub j jp),?_⟩
    by_cases e : j = h
    · subst j;rw [hB];exact sdiff_disjoint
    exact (v.1 h j (Ne.symm e)).mono sdiff_subset (sub j jp)
  have vy : valid Y := by
    refine ⟨?_,?_,?_⟩
    · intro i j ij
      by_cases ip : i = p
      · subst i; exact sep j (Ne.symm ij)
      by_cases jp : j = p
      · subst j;exact (sep i ip).symm
      exact (v.1 i j ij).mono (sub i ip) (sub j jp)
    · intro g
      obtain ⟨j,gj⟩ := v.2.1 g
      by_cases jh : j = h
      · subst j
        by_cases gb : g ∈ B
        · exact ⟨h,by rwa [hB]⟩
        exact ⟨p,by rw [pp];exact mem_union_right _ (mem_sdiff.mpr ⟨gj,gb⟩)⟩
      by_cases jp : j = p
      · subst j;exact ⟨p,ps gj⟩
      exact ⟨j,by rwa [(off j jh jp).1]⟩
    · intro j eq
      have jh : j ≠ h := by rintro rfl;exact plain eq
      have b := v.2.2 j ((flag j jh).mp eq)
      by_cases jp : j = p
      · subst j;exact b.trans (card_le_card ps)
      rw [(off j jh jp).1]; exact b
  refine ⟨⟨vy,hB,plain,fun j jh ne => off j ne (by rintro rfl;exact ph jh)⟩,
    fun j jh jp => off j (by rintro rfl;exact jh hh) jp,?_⟩
  intro C cp
  change ∃ D, prize Y p D ∧ C ⊆ D
  rw [prize] at cp
  by_cases mk : X.2 = some p
  · rw [if_pos mk] at cp
    have le := card_le_card ps
    obtain ⟨D,cd,ds,sz⟩ := exists_subsuperset_card_eq
      (cp.1.trans ps) (by omega : C.card ≤ (Y.1 p).card - 2) (by omega)
    exact ⟨D,by rw [prize,if_pos ((flag p hp.symm).mpr mk)];exact ⟨ds,by omega⟩,cd⟩
  rw [if_neg mk] at cp
  exact ⟨Y.1 p,by rw [prize,if_neg (mt (flag p hp.symm).mp mk)],cp.symm ▸ ps⟩

lemma stays (r : reference u X S H p f A)
    (side : slides X Y p H)
    (low : ∀ i C, test Y p C → EfxTwin.V (u i) C ≤ EfxTwin.V (u i) (A i))
    (i) (is : i ∈ S) (L) (pay : pays u X i L) :
    ∀ j, j ∉ H → ∀ C, test Y j C → EfxTwin.V (u i) C ≤ EfxTwin.V (u i) L := by
  intro j oj C ct
  by_cases eq : j = p
  · subst j
    obtain ⟨a,t⟩ := (r.2.2.2.1 i is).1
    exact (low i C ct).trans (pay a _ t)
  obtain ⟨je,jm⟩ := side.1 j oj eq
  exact pay j C (by simpa only [test,je,jm] using ct)
end EfxDeficit

theorem efx_hall_charged_transfer {n m : ℕ} {u : Fin n → Fin m → ℝ} {X : Cut n m}
    {S : Finset (Fin n)} {p : Fin n} {f : Fin n → Fin n} {A : Fin n → Bag m}
    (hu : ∀ i g, 0 ≤ u i g) (opt : Opt valid (lists u) mass X S)
    (r : reference u X S (nb (lists u X) S) p f A)
    {i h : Fin n} {B : Bag m} (needed : ∀ T, gap (lists u X) T = gap (lists u X) S → i ∈ T)
    (bt : test X h B) (hi : pays u X i B) :
    ∃ a C, test (pour X h B p) p C ∧ EfxTwin.V (u a) (A a) < EfxTwin.V (u a) C := by
  classical
  let H := nb (lists u X) S
  have is := needed S rfl
  have hh := incl is (hit hu bt hi)
  have bs : B ⊆ X.1 h := by
    unfold test at bt
    split at bt
    · exact bt.1
    obtain ⟨g,_,rfl⟩ := bt
    exact erase_subset _ _
  let Y := pour X h B p
  obtain ⟨step,side⟩ := pours opt.1 r.2.1 hh bs
  by_contra! low
  have outer := preserve hu r (surplus opt.2.1) bt step side (fun a _ => low a)
  have again {a} (as' : a ∈ S) {D} (pa : pays u X a D) : pays u Y a D :=
    newInside hu bt step pa (stays r side low a as' D pa)
  have win : h ∈ lists u Y i :=
    edge.mpr ⟨B,by rw [prize,if_neg step.2.2.1,step.2.1],again is hi⟩
  have keep (a) (aa : a ∈ S) (j) (ja : j ∈ lists u X a) (jh : j ≠ h) :
      j ∈ lists u Y a := by
    obtain ⟨D,pr,pa⟩ := edge.mp ja
    obtain ⟨eq,plain⟩ := step.2.2.2 j (incl aa ja) jh
    change Y.2 = some j ↔ X.2 = some j at plain
    change Y.1 j = X.1 j at eq
    exact edge.mpr ⟨D,by simpa only [prize,plain,eq] using pr,again aa pa⟩
  obtain ⟨W,dw,nw,small,_⟩ := efx_hall_deficiency_cut opt step.1 (mass_mono Y)
    (drop hh bt step) (fun T eq _ => needed T eq) hh win keep
  exact (outer W dw nw).not_ge small
