import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxPriorityOrdinaryEnvy
import AFTD.Kb.GameTheoryEconomics.EfxPriorityEnvyFreeTour
import AFTD.Kb.GameTheoryEconomics.EfxPrioritySameDonor
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.EfxPriorityShortTour
import AFTD.Kb.GameTheoryEconomics.EfxPriorityCompressedTour
import AFTD.Kb.GameTheoryEconomics.EfxPriorityDoubleInsertion
import AFTD.Kb.GameTheoryEconomics.EfxRainbowForcedOrder
import AFTD.Kb.GameTheoryEconomics.EfxPriorityClosedWalk
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_priority_three_less

Topic: fair_division   Node: f69eb3a76368

Provenance: helper lemma. OP-7, IN-3640. Partial EFX via a fixed priority bundle. Compare arXiv:2102.10654, Sections 4 and 5.

For at least four agents with strictly positive additive values, fix any one agent. Some partial EFX allocation attaining her maximum utility over partial EFX allocations leaves at most n−3 goods unused and gives every agent at least the value of all unused goods together.
-/

namespace EfxPriorityPool
open Finset EfxReach EfxRainbow
variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {X : Table n m} {v : Fin n} {G : Bag m} 
lemma Env.low (H : Env u X v G) (i j) (iv : i ≠ v) (jv : j ≠ v) : ¬win u X i (X j) :=
  fun w => H.noFree (i:=j) (j:=i) (mem_erase.mpr ⟨jv,mem_univ _⟩)
    (mem_erase.mpr ⟨iv,mem_univ _⟩) (Or.inl ⟨_,Subset.refl _,safe_old u X H.best.hx _,w⟩)
end EfxPriorityPool
-- Isolate a donor that can reach the priority row at every label.
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
namespace EfxPriorityPool
open Finset EfxReach EfxRainbow
variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {X : Table n m} {v : Fin n}
variable {G : Bag m} {p : ℕ → Fin n}

lemma irref (i) : ¬win u X i (X i) := lt_irrefl _

lemma Env.to_v (H : Env u X v G) {i} (w : win u X v (X i)) (g : Fin m) :
    sends u X i g v := ⟨X i,subset_insert _ _,safe_old u X H.best.hx _,w⟩

lemma Env.unique (H : Env u X v G) {J} (hj : J ∈ others v)
    (all : ∀ g ∈ G, sends u X J g v) {i} (hi : i ∈ others v)
    {g} (hg : g ∈ G) (send : sends u X i g v) : i = J := by
  obtain ⟨t,ht,ne⟩ := H.diff hg
  exact efx_priority_same_donor H hi hj hg ht ne send (all _ ht)

lemma Env.force (H : Env u X v G) (low : ∀ j, ¬win u X v (X j))
    {h} (hg : h ∈ G) : ∃ i ∈ others v, ∀ b, sends u X i h b → b = v := by
  by_contra! bad
  have count := H.count
  have pos := H.pos
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (others v).card by omega)
  obtain ⟨p,_,ord⟩ := H.pick x hx
  obtain ⟨t,ht,ne⟩ := H.diff hg
  have only (i) (b) (hb : b ∈ others v) (s : sends u X (p i) h b) : b = p (i+1) :=
    (ord.2 i h hg b hb).mp (Or.inl s)
  have direct (i) : sends u X (p i) h (p (i+1)) := by
    obtain ⟨b,send,bv⟩ := bad (p i) (H.mem ord i)
    rw [← only i b (mem_erase.mpr ⟨bv,mem_univ _⟩) send]
    exact send
  have cap : capable u X v G (others v) p v h t := by
    intro i g h' _
    have step := (ord.2 i g h' _ (H.mem ord (i+1))).mpr rfl
    exact step.imp_right fun via => ⟨notMem_erase _ _,via⟩
  apply efx_priority_short_tour H ord.1 hg ht ne cap _ direct only
  intro i j hj
  by_cases iv : i = v
  · subst i;exact low j
  exact H.low i j iv (mem_erase.mp hj).1

lemma Env.source (H : Env u X v G) :
    ∃ p, order u X v G p ∧ (∀ g ∈ G, sends u X (p 0) g v) ∧
      (win u X v (X (p 0)) ∨
        ((∀ i, ¬win u X v (X i)) ∧ (∀ g ∈ G, ∀ b, sends u X (p 0) g b → b = v))) := by
  by_cases env : ∃ i, win u X v (X i)
  · obtain ⟨i,wi⟩ := env
    have ne : i ≠ v := by rintro rfl;exact irref i wi
    obtain ⟨p,rfl,ord⟩ := H.pick i (mem_erase.mpr ⟨ne,mem_univ _⟩)
    exact ⟨p,ord,fun _ _ => H.to_v wi _,Or.inl wi⟩
  push Not at env
  obtain ⟨h,hg⟩ := H.some
  obtain ⟨i,hi,only⟩ := H.force env hg
  obtain ⟨b,sb⟩ := basic u X H.best.hu i (H.ss hg)
  have ss := only b sb
  subst b
  obtain ⟨p,rfl,ord⟩ := H.pick i hi
  have all (g) (gm : g ∈ G) (b) (s : sends u X (p 0) g b) : b = v := by
    by_cases gh : g = h
    · subst g;exact only _ s
    obtain ⟨j,hj,forced⟩ := H.force env gm
    obtain ⟨c,sc⟩ := basic u X H.best.hu j (H.ss gm)
    have cv := forced c sc
    subst c
    have eq := efx_priority_same_donor H hi hj hg gm gh sb sc
    rw [eq] at s
    exact forced b s
  refine ⟨p,ord,?_,Or.inr ⟨env,all⟩⟩
  intro g gm
  obtain ⟨b,s⟩ := basic u X H.best.hu (p 0) (H.ss gm)
  exact (all g gm b s) ▸ s

lemma Env.tail (H : Env u X v G) (ord : order u X v G p)
    (all : ∀ g ∈ G, sends u X (p 0) g v)
    (i) (ip : 1 ≤ i) (il : i ≤ G.card) (g) (hg : g ∈ G) (b) (send : sends u X (p i) g b) :
    b = p (i+1) := by
  have count := H.count
  have bv : b ≠ v := by
    rintro rfl
    have eq := H.unique (H.mem ord 0) all (H.mem ord i) hg send
    have := ord.1.1.2 i (by omega) 0 (by omega) eq
    omega
  exact (ord.2 i g hg b (mem_erase.mpr ⟨bv,mem_univ _⟩)).mp (Or.inl send)

lemma Env.priority_envy (H : Env u X v G) (ord : order u X v G p)
    (all : ∀ g ∈ G, sends u X (p 0) g v) (env : win u X v (X (p 0))) : False := by
  have pos := H.pos
  have count := H.count
  have size := H.size
  obtain ⟨q,cy,q0,qp⟩ := prepend ord.1 (by omega)
  have qj : q (G.card+1) = p 0 := by
    rw [qp _ (by omega) (by omega),← count]
    simpa using ord.1.2.1 0
  apply efx_priority_ordinary_envy u X v H (p:=q) rfl cy (Or.inl q0.symm) (by rw [qj,q0];exact env)
  · intro i j w
    rw [q0,qj]
    by_cases iv : i = v
    · subst i
      have jv : j ≠ v := by rintro rfl;exact irref j w
      obtain ⟨g,hg⟩ := H.some
      exact ⟨rfl,H.unique (H.mem ord 0) all (mem_erase.mpr ⟨jv,mem_univ _⟩) hg (H.to_v w g)⟩
    have jv : j = v := by by_contra h;exact H.low i j iv h w
    subst j
    exact (H.noFree (H.mem ord 0) (mem_erase.mpr ⟨iv,mem_univ _⟩) (Or.inr
      ⟨X (p 0),Subset.refl _,⟨safe_old u X H.best.hx _,env⟩,X v,subset_union_left,
        H.best.hx.1 _ _ (H.nv ord 0),safe_old u X H.best.hx _,w⟩)).elim
  intro i il g hg j send
  rw [qp (i+1) (by omega) (by omega)]
  by_cases iz : i = 0
  · subst i
    rw [q0] at send
    obtain ⟨T,ts,gt⟩ := send
    have sub : T ⊆ X v ∪ spare X :=
      ts.trans (insert_subset (mem_union_right _ (H.ss hg)) subset_union_left)
    have jv : j ≠ v := by rintro rfl;exact not_self u X j H.best j sub gt
    apply (ord.2 0 g hg j (mem_erase.mpr ⟨jv,mem_univ _⟩)).mp
    refine Or.inr ⟨X (p 0),subset_insert _ _,⟨safe_old u X H.best.hx _,env⟩,T,?_,
      (subset_dis u X H.best.hx (H.nv ord 0).symm sub).symm,gt⟩
    exact ts.trans (insert_subset (mem_union_right _ (mem_insert_self _ _)) subset_union_left)
  rw [qp i (by omega) (by omega)] at send
  exact H.tail ord all i (by omega) il g hg j send
end EfxPriorityPool
-- Return to the original agents and pass from positive to nonnegative values by closedness.
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
namespace EfxPriorityPool
open Finset EfxReach EfxRainbow
variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {X : Table n m} {v : Fin n}
variable {G : Bag m} {p : ℕ → Fin n}

lemma impossible (H : Env u X v G) : False := by
  obtain ⟨p,ord,all,env|⟨calmV,only⟩⟩ := H.source
  · exact H.priority_envy ord all env
  have pos := H.pos
  have count := H.count
  have size := H.size
  obtain ⟨q,cy,q0,qp⟩ := prepend ord.1 (by omega)
  have qj : q (G.card+1) = p 0 := by
    rw [qp _ (by omega) (by omega),← count]
    simpa using ord.1.2.1 0
  have wrap : q (G.card+1+1) = v := by
    have card : (univ : Finset (Fin n)).card = G.card+1+1 := by simp [size]
    simpa [card,q0] using cy.2.1 0
  have next (i) (ip : 1 ≤ i) (il : i < n) (g) (hg : g ∈ G) (b)
      (s : sends u X (q i) g b) : b = q (i+1) := by
    by_cases last : i = G.card+1
    · subst i
      rw [wrap]
      rw [qj] at s
      exact only g hg b s
    rw [qp _ ip il] at s
    rw [qp _ (by omega) (by omega)]
    exact H.tail ord all i ip (by omega) g hg b s
  have envy (i j) (w : win u X i (X j)) : i = q 1 ∧ j = v := by
    have iv : i ≠ v := by rintro rfl;exact calmV j w
    have jv : j = v := by by_contra h;exact H.low i j iv h w
    subst j
    obtain ⟨g,hg⟩ := H.some
    obtain ⟨A,sub,ag⟩ := all g hg
    have ds := subset_dis u X H.best.hx (H.nv ord 0)
      (sub.trans (insert_subset (mem_union_right _ (H.ss hg)) subset_union_left))
    refine ⟨?_,rfl⟩
    rw [qp 1 (by omega) (by omega)]
    exact (ord.2 0 g hg i (mem_erase.mpr ⟨iv,mem_univ _⟩)).mp
      (Or.inr ⟨A,sub,ag,X v,subset_union_left,ds,safe_old u X H.best.hx _,w⟩)
  by_cases weak : ∀ i j, ¬win u X i (X j)
  · exact efx_priority_envy_free_tour H cy weak next
  push Not at weak
  obtain ⟨i,j,w⟩ := weak
  obtain ⟨ii,jj⟩ := envy i j w
  rw [ii,jj] at w
  let r := fun i => q (1+i)
  have er : r (G.card+1) = v := by
    unfold r;rw [show 1+(G.card+1)=G.card+1+1 by omega];exact wrap
  apply efx_priority_ordinary_envy u X v H (p:=r) rfl (shift cy 1) (Or.inr er.symm)
  · rw [er];exact w
  · intro a b win'
    rw [er];exact envy _ _ win'
  intro a al g hg b s
  unfold r
  rw [← add_assoc]
  exact next (1+a) (by omega) (by omega) g hg b s

def sufficient (u : Fin n → Fin m → ℝ) (X : Table n m) :=
  is_partial_allocation X ∧
  (∀ i j, i ≠ j → ∀ g ∈ X j, additive_valuation (u i) ((X j).erase g) ≤
     additive_valuation (u i) (X i)) ∧
  (∀ i, additive_valuation (u i) (spare X) ≤ additive_valuation (u i) (X i)) ∧
  (spare X).card ≤ n-3

-- At positive values even the maximum partial EFX utility of any one chosen agent is attainable.
end EfxPriorityPool
open Finset EfxReach EfxRainbow EfxPriorityPool
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

theorem efx_priority_three_less {n m : ℕ} {u : Fin n → Fin m → ℝ}
    (v : Fin n) (hn : 4 ≤ n) (hu : ∀ i g, 0 < u i g) :
    ∃ X : Table n m, sufficient u X ∧ high u X v := by
  obtain ⟨X,B⟩ := chooseBest u v hu
  have pool (i) : val u i (spare X) ≤ own u X i := by
    by_contra! gt
    obtain ⟨T,sub,j,winj⟩ := shrink u X (i:=i) (D:=spare X) gt
    exact not_self u X v B j (sub.trans subset_union_right) winj
  refine ⟨X,⟨B.hx.1,fun i j _ => B.hx.2 i j,pool,?_⟩,B.top⟩
  by_contra! bad
  obtain ⟨G,ss,card⟩ := exists_subset_card_eq (s:=spare X) (show n-2 ≤ (spare X).card by omega)
  exact impossible (show Env u X v G from ⟨B,ss,by omega,by omega⟩)
