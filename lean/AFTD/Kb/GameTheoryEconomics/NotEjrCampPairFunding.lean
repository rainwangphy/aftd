import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrRankingOfFundedCores
import AFTD.Kb.GameTheoryEconomics.EjrCampReduction
import AFTD.Kb.GameTheoryEconomics.EjrCampClock

/-!
# not_ejr_camp_pair_funding

Topic: social_choice   Node: 0fa404780822

Provenance: helper lemma. IN-3637. OP-22, arXiv:2007.01795 §7.1 Question 2. Test of the local funding hypothesis of ejr_ranking_of_funded_cores on arbitrary weighted pair graphs. Experiments 95178 and 95191 tested the mixed claims, with private choices handled separately.

Negation of ejr_camp_pair_funding. Some profile satisfying all those hypotheses has no such locally funded plan.
-/

namespace EJRDouble
open Finset EJRCamp
abbrev V := Fin 97
abbrev T := Fin 10
abbrev C := Fin 14

-- The 7-cycle in order, followed by a tail of three types.
def tag (p : V) : T :=
  if p.val < 5 then 0 else if p.val < 13 then 1 else if p.val < 19 then 2
  else if p.val < 26 then 3 else if p.val < 32 then 4 else if p.val < 40 then 5
  else if p.val < 45 then 6 else if p.val < 46 then 7 else if p.val < 47 then 8 else 9

def votes : T → Finset C :=
  ![{0,1,10},{0,1,2},{2,3,4},{3,4,5,6},{5,6,7},{7,8,9},{8,9,10,11},{11,12},{12,13},{13}]
def profile (p : V) := votes (tag p)
def copy : T → V := ![0,5,13,19,26,32,40,45,46,47]
lemma vote0 : votes 0 = {0,1,10} := rfl
lemma vote1 : votes 1 = {0,1,2} := rfl
lemma vote2 : votes 2 = {2,3,4} := rfl
lemma vote3 : votes 3 = {3,4,5,6} := rfl
lemma vote4 : votes 4 = {5,6,7} := rfl
lemma vote5 : votes 5 = {7,8,9} := rfl
lemma vote6 : votes 6 = {8,9,10,11} := rfl
lemma rep (i : T) : tag (copy i) = i := by revert i; decide +kernel

lemma none : common profile univ = ∅ := by
  have d : Disjoint (votes 0) (votes 9) := by decide
  apply eq_empty_iff_forall_notMem.mpr
  intro c hc
  have f (i : T) : c ∈ votes i := by
    have h := (mem_filter.mp hc).2 (copy i) (mem_univ _)
    rwa [profile,rep] at h
  exact disjoint_left.mp d (f 0) (f 9)

lemma linked : separated profile univ := by
  intro B bs diff
  by_contra! no
  obtain ⟨a,ba,b,bb,diff⟩ := diff
  let present (t : T) := ∃ p ∈ B, tag p = t
  have link : ∀ i j : T, i.val+1 = j.val ∨ j.val+1 = i.val →
      ∃ c : C, ∀ r : T, c ∈ votes r ↔ r = i ∨ r = j := by decide +kernel
  have step (i j : T) (e : i.val+1 = j.val ∨ j.val+1 = i.val)
      (pi : present i) : present j := by
    by_contra pj
    obtain ⟨c,s⟩ := link i j e
    obtain ⟨p,bp,ip⟩ := pi
    have out : copy j ∉ B := fun h => pj ⟨copy j,h,rep j⟩
    have f (x) (hx : x ∈ B) : tag x = i := by
      have hit : c ∈ profile p ∩ profile (copy j) := by
        rw [profile,profile,ip,rep]
        exact mem_inter.mpr ⟨(s i).mpr (Or.inl rfl),(s j).mpr (Or.inr rfl)⟩
      exact ((s _).mp (no p bp x hx _ (mem_univ _) out c hit)).resolve_right
        (fun t => pj ⟨x,hx,t⟩)
    exact diff (by rw [profile,profile,f a ba,f b bb])
  have all : ∀ i : T, present i := by
    have zero : present 0 := by
      suffices h : ∀ l : ℕ, ∀ i : T, i.val = l → present i → present 0 from
        h _ _ rfl ⟨a,ba,rfl⟩
      intro l
      induction l with
      | zero =>
        intro i e g
        rwa [show (0 : T) = i from Fin.ext e.symm]
      | succ l ih =>
        intro i e g
        exact ih ⟨l,by omega⟩ rfl (step i _ (Or.inr e.symm) g)
    intro i
    induction i using Fin.induction with
    | zero => exact zero
    | succ i ih => exact step _ _ (Or.inl rfl) ih
  apply bs.2
  intro v hv
  by_contra nv
  obtain ⟨p,bp,ip⟩ := all (tag v)
  have some : ∀ t : T, ∃ c : C, c ∈ votes t := by decide +kernel
  obtain ⟨c,hc⟩ := some (tag v)
  have hit : c ∈ profile p ∩ profile v := by
    rw [profile,profile,ip]
    exact mem_inter.mpr ⟨hc,hc⟩
  have un : c ∈ common profile univ := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro x _
    obtain ⟨y,by',ey⟩ := all (tag x)
    have d := no p bp y by' v hv nv c hit
    rwa [profile,ey] at d
  rw [none] at un
  exact notMem_empty _ un

lemma pair : ∀ c : C, ((univ.filter fun i => c ∈ profile i).image profile).card ≤ 2 := by
  have cnt : ∀ c : C, (univ.filter fun i => c ∈ votes i).card ≤ 2 := by decide +kernel
  intro c
  apply le_trans _ (cnt c)
  apply le_trans _ (card_image_le (f:=votes))
  apply card_le_card
  intro U h
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  exact mem_image.mpr ⟨tag p,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩,rfl⟩

lemma others : ∀ i ∈ (univ : Finset V), ∀ c ∈ profile i, ∃ j ∈ (univ : Finset V),
    j ≠ i ∧ c ∈ profile j := by
  have two : ∀ t : T, ∀ c ∈ votes t, ∃ s : T, s ≠ t ∧ c ∈ votes s := by decide +kernel
  intro i _ c hc
  obtain ⟨s,ne,h⟩ := two (tag i) c hc
  refine ⟨copy s,mem_univ _,fun e => ne ?_,by rwa [profile,rep]⟩
  rw [← e,rep]

def block (R : Finset T) := univ.filter fun p => tag p ∈ R
def bit (W : Finset C) (c : C) : ℕ := if c ∈ W then 1 else 0
lemma count (D W : Finset C) : ∑ c ∈ D, bit W c = (D ∩ W).card := by
  simp [bit]

def valid (P : ℕ → Finset C) (k : ℕ) :=
  (∀ L ⊆ (univ : Finset V), (P k \ L.biUnion profile).card ≤ quota 97 (97 - L.card) k) ∧
    ∀ l : ℕ, 1 ≤ l → ∀ G ⊆ (univ : Finset V), 2 ≤ G.card → l*97 < (k+1)*G.card →
      l ≤ (common profile G).card → ∃ i ∈ G, l ≤ (profile i ∩ P k).card

lemma cap {P : ℕ → Finset C} {k : ℕ} (ok : valid P k)
    (R : Finset T) (D : Finset C) (z : ℕ)
    (rate : quota 97 (block R).card k ≤ z)
    (support : ∀ t : T, t ∉ R → Disjoint (votes t) D) : ∑ c ∈ D, bit (P k) c ≤ z := by
  rw [count]
  let L := univ \ block R
  have sz : 97 - L.card = (block R).card := by
    have le := card_le_univ (block R)
    simp only [L,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    change (block R).card ≤ 97 at le
    omega
  have bd := ok.1 L (subset_univ _)
  rw [sz] at bd
  apply le_trans _ (bd.trans rate)
  apply card_le_card
  intro c hc
  refine mem_sdiff.mpr ⟨(mem_inter.mp hc).2,?_⟩
  intro hit
  obtain ⟨p,hp,hc'⟩ := mem_biUnion.mp hit
  have o : tag p ∉ R := fun e => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
  exact disjoint_left.mp (support _ o) hc' (mem_inter.mp hc).1

lemma need {P : ℕ → Finset C} {k : ℕ} (ok : valid P k) (s t : T)
    (D : Finset C) (l : ℕ) (pos : 1 ≤ l)
    (enough : 2 ≤ (block {s,t}).card ∧ l*97 < (k+1)*(block {s,t}).card)
    (app : l ≤ D.card ∧ D ⊆ votes s ∧ D ⊆ votes t) :
    l ≤ ∑ c ∈ votes s, bit (P k) c ∨ l ≤ ∑ c ∈ votes t, bit (P k) c := by
  have hv : D ⊆ common profile (block {s,t}) := by
    intro c hc
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro p hp
    have y := (mem_filter.mp hp).2
    rcases mem_insert.mp y with e|e
    · rw [profile,e]; exact app.2.1 hc
    rw [profile,mem_singleton.mp e]; exact app.2.2 hc
  obtain ⟨i,hi,v⟩ := ok.2 l pos _ (subset_univ _) enough.1 enough.2 (app.1.trans (card_le_card hv))
  rw [count,count]
  unfold profile at v
  rcases mem_insert.mp (mem_filter.mp hi).2 with e|e
  · left; rwa [e] at v
  right; rwa [mem_singleton.mp e] at v

lemma inc {P : ℕ → Finset C} (mon : Monotone P) {j k : ℕ} (hk : j ≤ k) (c : C) :
    bit (P j) c ≤ bit (P k) c := by
  unfold bit
  split
  next h => rw [if_pos (mon hk h)]
  next => omega

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
lemma early {P : ℕ → Finset C} (e : valid P 6) :
    1 ≤ bit (P 6) 2 ∧ 1 ≤ bit (P 6) 7 := by
  have cg := cap e {0,1} {0,1} 0 (by decide +kernel) (by decide +kernel)
  have ae := cap e {2,3} {3,4} 0 (by decide +kernel) (by decide +kernel)
  have ad := cap e {3,4} {5,6} 0 (by decide +kernel) (by decide +kernel)
  have bf := cap e {5,6} {8,9} 0 (by decide +kernel) (by decide +kernel)
  have ce := need e 1 2 {2} 1 le_rfl (by decide +kernel) (by decide +kernel)
  have bd := need e 4 5 {7} 1 le_rfl (by decide +kernel) (by decide +kernel)
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,vote1,vote2,vote4,vote5] at cg ae ad bf ce bd
  omega

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
lemma middle {P : ℕ → Finset C} (mon : Monotone P) (e : valid P 6) (d : valid P 9) :
    1 ≤ bit (P 9) 2 ∧ 1 ≤ bit (P 9) 7 ∧ 1 ≤ bit (P 9) 10 := by
  have left := (early e).1.trans (inc mon (show 6 ≤ 9 by decide) _)
  have right := (early e).2.trans (inc mon (show 6 ≤ 9 by decide) _)
  have ceg := cap d {0,1,2} {0,1,2} 1 (by decide +kernel) (by decide +kernel)
  have bdf := cap d {4,5,6} {7,8,9} 1 (by decide +kernel) (by decide +kernel)
  have fh := cap d {6,7} {11} 0 (by decide +kernel) (by decide +kernel)
  have fg := need d 0 6 {10} 1 le_rfl (by decide +kernel) (by decide +kernel)
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,vote0,vote6] at ceg bdf fh fg
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma impossible {P : ℕ → Finset C} (mon : Monotone P) (e : valid P 6) (d : valid P 9)
    (l : valid P 14) : False := by
  obtain ⟨a,b,c⟩ := middle mon e d
  have r := inc mon (show 9 ≤ 14 by decide)
  replace a := a.trans (r _)
  replace b := b.trans (r _)
  replace c := c.trans (r _)
  have cost := cap l {0,1,2,3,4,5,6} {0,1,2,3,4,5,6,7,8,9,10} 6
    (by decide +kernel) (by decide +kernel)
  have fh := cap l {6,7} {11} 0 (by decide +kernel) (by decide +kernel)
  have cg := need l 0 1 {0,1} 2 (by decide) (by decide +kernel) (by decide +kernel)
  have ae := need l 2 3 {3,4} 2 (by decide) (by decide +kernel) (by decide +kernel)
  have ad := need l 3 4 {5,6} 2 (by decide) (by decide +kernel) (by decide +kernel)
  have bf := need l 5 6 {8,9} 2 (by decide) (by decide +kernel) (by decide +kernel)
  have one (x : C) : bit (P 14) x ≤ 1 := by unfold bit; split <;> omega
  have s := one 2
  have t := one 7
  have u := one 10
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,vote0,vote1,vote2,vote3,vote4,vote5,vote6] at cost fh cg ae ad bf
  omega
end EJRDouble

open EJRCamp Finset

theorem not_ejr_camp_pair_funding : ¬ (
    ∀ {n m : ℕ} (S : Finset (Fin n)), 0 < S.card → ∀ A : Fin n → Finset (Fin m),
      common A S = ∅ → separated A S →
      (∀ i ∈ S, ∀ c ∈ A i, ∃ j ∈ S, j ≠ i ∧ c ∈ A j) →
      (∀ c : Fin m, ((S.filter fun i => c ∈ A i).image A).card ≤ 2) → funded A S) := by
  intro all
  obtain ⟨P,mon,plan⟩ := all univ (by decide) EJRDouble.profile EJRDouble.none
    EJRDouble.linked EJRDouble.others EJRDouble.pair
  have ok (k : ℕ) (hk : k ≤ 14) : EJRDouble.valid P k := by
    simpa only [card_univ,Fintype.card_fin,EJRDouble.valid] using plan k hk
  exact EJRDouble.impossible mon (ok 6 (by decide)) (ok 9 (by decide)) (ok 14 le_rfl)
