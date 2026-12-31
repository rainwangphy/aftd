import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxPriorityShortTour
import AFTD.Kb.GameTheoryEconomics.EfxPriorityTwoMixedOffers
import AFTD.Kb.GameTheoryEconomics.EfxPriorityMixedOffer
import AFTD.Kb.GameTheoryEconomics.EfxPrioritySameDonor
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.EfxPriorityCompressedTour
import AFTD.Kb.GameTheoryEconomics.EfxPriorityDoubleInsertion
import AFTD.Kb.GameTheoryEconomics.EfxRainbowForcedOrder
import AFTD.Kb.GameTheoryEconomics.EfxPriorityClosedWalk
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# efx_priority_envy_free_tour

Topic: fair_division   Node: 5785e0bee3bc

Provenance: helper lemma. OP-7, IN-3640. Partial EFX via a fixed priority bundle. Compare arXiv:2102.10654, Sections 4 and 5.

At a priority optimum with n−2 designated spares for n at least four, an envy-free allocation cannot admit a cyclic order with all donors other than the initial one only sending to their successors for every label.
-/

namespace EfxPriorityPool
open Finset EfxRainbow

lemma make_tour {n : ℕ} {V : Finset (Fin n)} {p : ℕ → Fin n}
    (hs : seqOn V p V.card) :
    ∃ q : ℕ → Fin n, tour V q ∧ ∀ i, i < V.card → q i = p i := by
  let q (i : ℕ) := p (i % V.card)
  have hq (i) (hi : i < V.card) : q i = p i := congrArg p (Nat.mod_eq_of_lt hi)
  have seq : seqOn V q V.card := by
    refine ⟨fun i hi => by rw [hq i hi]; exact hs.1 i hi,?_⟩
    intro i hi j hj eq
    rw [hq i hi,hq j hj] at eq
    exact hs.2 i hi j hj eq
  refine ⟨q,⟨seq,fun i => congrArg p (Nat.add_mod_right i V.card),?_⟩,hq⟩
  have sub : (range V.card).image q ⊆ V := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact seq.1 i (mem_range.mp hi)
  have inj : Set.InjOn q ↑(range V.card) :=
    fun i hi j hj eq => seq.2 i (mem_range.mp hi) j (mem_range.mp hj) eq
  have eq : (range V.card).image q = V :=
    eq_of_subset_of_card_le sub (by rw [card_image_of_injOn inj,card_range])
  intro x hx
  obtain ⟨i,hi,e⟩ := mem_image.mp (show x ∈ (range V.card).image q by rw [eq]; exact hx)
  exact ⟨i,mem_range.mp hi,e⟩

lemma prepend {n : ℕ} {p : ℕ → Fin n} {v : Fin n} (cy : tour (univ.erase v) p)
    (hn : 4 ≤ n) : ∃ q : ℕ → Fin n, tour univ q ∧ q 0 = v ∧
      ∀ i, 1 ≤ i → i < n → q i = p i := by
  let f (i : ℕ) := if i = 0 then v else p i
  have size : (univ : Finset (Fin n)).card = n := by simp
  have len : (univ.erase v).card = n-1 := by simp
  have avoid (i) : p i ≠ v := (mem_erase.mp (tour_mem cy (by omega) i)).1
  have seq : seqOn univ f (univ : Finset (Fin n)).card := by
    refine ⟨fun _ _ => mem_univ _,?_⟩
    intro i hi j hj eq
    unfold f at eq
    split_ifs at eq with h k k
    · omega
    · exact (avoid j eq.symm).elim
    · exact (avoid i eq).elim
    have h' : p (1+(i-1)) = p (1+(j-1)) := by
      rw [show 1+(i-1) = i by omega,show 1+(j-1) = j by omega,eq]
    have := (shift cy 1).1.2 (i-1) (by omega) (j-1) (by omega) h'
    omega
  obtain ⟨q,tourq,ag⟩ := make_tour seq
  refine ⟨q,tourq,(ag 0 (by omega)).trans (if_pos rfl),?_⟩
  intro i hi il
  exact (ag i (by omega)).trans (if_neg (by omega))

lemma skipFirst {n : ℕ} {q : ℕ → Fin n} (cy : tour univ q)
    (hn : 4 ≤ n) : ∃ r : ℕ → Fin n, tour (univ.erase (q 1)) r ∧ r 0 = q 0 ∧
      ∀ i, 1 ≤ i → i < n-1 → r i = q (i+1) := by
  let f (i : ℕ) := if i = 0 then 0 else i+1
  have size : (univ : Finset (Fin n)).card = n := by simp
  have len : (univ.erase (q 1)).card = n-1 := by simp
  have lt (i) (hi : i < (univ.erase (q 1)).card) :
      f i < (univ : Finset (Fin n)).card := by unfold f; split <;> omega
  have seq : seqOn (univ.erase (q 1)) (fun i => q (f i)) (univ.erase (q 1)).card := by
    constructor
    · intro i hi
      refine mem_erase.mpr ⟨fun eq => ?_,mem_univ _⟩
      have h := cy.1.2 (f i) (lt i hi) 1 (by omega) eq
      unfold f at h
      split at h <;> omega
    intro i hi j hj eq
    have h := cy.1.2 (f i) (lt i hi) (f j) (lt j hj) eq
    unfold f at h
    split_ifs at h <;> omega
  obtain ⟨r,t,ag⟩ := make_tour seq
  refine ⟨r,t,ag 0 (by omega),?_⟩
  intro i hi il
  exact (ag i (by omega)).trans (congrArg q (show f i = i+1 from if_neg (by omega)))

lemma cycle_extend {n : ℕ} {V : Finset (Fin n)} {p : ℕ → Fin n}
    (cy : tour V p) (pos : 0 < V.card) (P : Fin n → Fin n → Prop)
    (hp : ∀ i, i < V.card → P (p i) (p (i+1))) : ∀ i, P (p i) (p (i+1)) := by
  intro i
  have h : p (i+1) = p (i % V.card + 1) := by
    rw [roll cy pos (i+1),roll cy pos (i % V.card + 1),Nat.mod_add_mod]
  rw [h,roll cy pos i]
  exact hp _ (Nat.mod_lt _ pos)

end EfxPriorityPool


namespace EfxPriorityPool
open Finset EfxReach EfxRainbow
variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {X : Table n m} {v : Fin n}
variable {G : Bag m} {V : Finset (Fin n)} {p : ℕ → Fin n} {h t : Fin m} {z : Fin n}

-- The first mixed offer substitutes for one transfer in the second path.
-- Only the first donor needs to have a fixed label.
lemma fullReject (H : Env u X v G) (cy : tour univ p)
    (hg : h ∈ G) (ht : t ∈ G) (ne : t ≠ h)
    (low : ∀ i j, ¬win u X i (X j))
    (atH : ∀ i, sends u X (p i) h (p (i+1)))
    (only : ∀ i, ∀ b, sends u X (p i) h b → b = p (i+1))
    (moves : ∀ i, 1 ≤ i → i < n → ∀ g ∈ G, sends u X (p i) g (p (i+1))) : False := by
  have size := H.size
  have pos := H.pos
  have len : (univ : Finset (Fin n)).card = n := by simp
  obtain ⟨F,sub,direct,uniq⟩ := splitOffers H cy (by omega) hg (fun i b _ => low b _)
    atH (fun i b _ => only i b)
  have tail : ∀ i, p i ≠ p 0 → ∀ g ∈ G, sends u X (p i) g (p (i+1)) := by
    apply cycle_extend cy (by omega) (fun x y => x ≠ p 0 → ∀ g ∈ G, sends u X x g y)
    intro i il nz
    have ip : i ≠ 0 := fun e => nz (congrArg p e)
    exact moves i (by omega) (by omega)
  obtain ⟨a,ap,al,c,cl,way,A,asub,ag⟩ := efx_priority_mixed_offer u X H.best.hu H.best.hx.1 cy
    (by omega) h (H.ss hg) F sub (fun i _ => direct i) (fun i _ => uniq i)
    (low _ _) (fun _ _ b out => (out (mem_univ b)).elim)
  have eq := (cutback H cy hg ht ne (z:=p 0) (fun i g gm nz _ => Or.inl (tail i nz g gm))
    (sub _ (mem_univ _)) (direct 0) ap al cl way
    (asub.trans (union_subset_union (sub _ (mem_univ _)) (Subset.refl _))) ag).2 (by omega)
  rw [eq] at ag
  let q (j) := p (a+j)
  have cq : tour univ q := shift cy a
  have dir (j) : gets u X (q (j+1)) (insert h (F (q j))) := by
    simpa only [q,← add_assoc] using direct (a+j)
  have unq (j) (b) (hb : b ∈ univ) (w : win u X b (insert h (F (q j)))) : b = q (j+1) := by
    simpa only [q,← add_assoc] using uniq (a+j) b hb w
  obtain ⟨r,rp,rl,s,sl,path,M,ms,mg⟩ := efx_priority_mixed_offer u X H.best.hu H.best.hx.1 cq
    (by omega) h (H.ss hg) F sub (fun i _ => dir i) (fun i _ => unq i)
    (low _ _) (fun _ _ b out => (out (mem_univ b)).elim)
  -- Convert the endpoints of the path through a to the original numbering.
  have back (j) (jl : j < (univ : Finset (Fin n)).card) :
      ∃ d < n, (d = a+j ∨ d+n = a+j) ∧ q j = p d := by
    by_cases lt : a+j < n
    · exact ⟨a+j,lt,Or.inl rfl,rfl⟩
    refine ⟨a+j-n,by omega,Or.inr (by omega),?_⟩
    exact (congrArg p (show a+j = a+j-n + (univ : Finset (Fin n)).card by omega)).trans
      (cy.2.1 _)
  obtain ⟨i,il,idx,ir⟩ := back r rl
  obtain ⟨b,bl,bdx,bs⟩ := back s sl
  rw [ir, show q 0 = p a by simp [q]] at ms
  rw [bs] at mg
  exact efx_priority_two_mixed_offers u X (by omega) cy H.best.hx H.best.improve G H.ss size h t hg ht ne F
    (fun x => sub x (mem_univ _)) (fun x _ => direct x) moves ap (by omega) il bl
    (by omega) (by omega) asub ag ms mg
end EfxPriorityPool
-- The priority row can only send to the next row or skip one.
namespace EfxPriorityPool
open Finset EfxReach EfxRainbow
variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {X : Table n m} {v : Fin n}
lemma limit {G : Bag m} (H : Env u X v G) {p : ℕ → Fin n}
    (cy : tour univ p)
    (next : ∀ i, 1 ≤ i → i < n → ∀ g ∈ G, ∀ b, sends u X (p i) g b → b = p (i+1))
    {g} (hg : g ∈ G) {b} (s : sends u X (p 0) g b) :
    b = p 1 ∨ b = p 2 := by
  classical
  obtain ⟨d,hd,rfl⟩ := cy.2.2 b (mem_univ _)
  have card : (univ : Finset (Fin n)).card = n := by simp
  by_cases d0 : d = 0
  · subst d
    obtain ⟨T,ts,tg⟩ := s
    exact (not_self u X v H.best (p 0)
      (ts.trans (insert_subset (mem_union_right _ (H.ss hg)) subset_union_left)) tg).elim
  by_cases d1 : d = 1
  · exact Or.inl (congrArg p d1)
  by_cases d2 : d = 2
  · exact Or.inr (congrArg p d2)
  exfalso
  let q := fun j => p (d+j)
  let l := n-d
  have sz := H.size
  have len : l+1 ≤ G.card := by unfold l; omega
  have sp : seqOn univ q (l+1) := segment cy d (by omega)
  have ql : q l = p 0 := by
    unfold q
    rw [show d+l = 0+(univ : Finset (Fin n)).card by unfold l; omega,cy.2.1]
  obtain ⟨t,ht,ne⟩ := H.diff hg
  obtain ⟨a,sa,fix,_⟩ := labels (by omega) len hg ht ne l l
  let D := fun j => insert (a j) (X (q j))
  have free (j) (jl : j < l+1) := H.ss (sa.1 j jl)
  have sub (j) (jl : j < l) : D j ⊆ X (q j) ∪ spare X :=
    insert_subset (mem_union_right _ (free _ (by omega))) subset_union_left
  have dis : separateAt D (l+1) := fun i hi j hj neq =>
    augmented_dis u X H.best.hx (fun e => neq (sp.2 i hi j hj e))
      (fun e => neq (sa.2 i hi j hj e)) (free _ hi) (free _ hj)
  have go (j) (jl : j < l) : ride u X v univ (D j) (q (j+1)) := by
    have aj := sa.1 j (by omega)
    obtain ⟨c,sc⟩ := basic u X H.best.hu (p (d+j)) (H.ss aj)
    have eq := next (d+j) (by omega) (by unfold l at jl; omega) (a j) aj c sc
    rw [eq,add_assoc] at sc
    exact Or.inl sc
  refine shortcut u X v H.best sp D sub ?_ go (L:=D l) ?_ ?_ ?_
  · exact fun i hi j hj neq => dis i (by omega) j (by omega) neq
  · exact aug_source X (p:=q) (i:=l) (free l (by omega))
  · exact fun i hi => dis i (by omega) l (by omega) hi.ne
  unfold D
  rw [ql,fix (by omega)]
  exact Or.inl s
end EfxPriorityPool
-- Without ordinary envy, two possible skips give a shorter tour. Otherwise use the full tour.
namespace EfxPriorityPool
open Finset EfxReach EfxRainbow
variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {X : Table n m} {v : Fin n}
end EfxPriorityPool
open Finset EfxReach EfxRainbow EfxPriorityPool
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

theorem efx_priority_envy_free_tour {n m : ℕ} {u : Fin n → Fin m → ℝ} {X : Table n m} {v : Fin n}
    {G : Bag m} (H : Env u X v G) {q : ℕ → Fin n} (cy : tour univ q)
    (low : ∀ i j, ¬win u X i (X j))
    (next : ∀ i, 1 ≤ i → i < n → ∀ g ∈ G, ∀ b, sends u X (q i) g b → b = q (i+1)) : False := by
  classical
  have num := H.size
  have pos := H.pos
  have len : (univ : Finset (Fin n)).card = n := by simp
  -- On either tour only the first edge needs a prescribed pair of labels.
  have prepare {V : Finset (Fin n)} {r : ℕ → Fin n} (cr : tour V r) (vp : 0 < V.card)
      (r0 : r 0 = q 0) {h t : Fin m} (hg : h ∈ G)
      (ah : sends u X (q 0) h (r 1)) (at' : sends u X (q 0) t (r 1))
      (unique : ∀ b ∈ V, sends u X (q 0) h b → b = r 1)
      (tail : ∀ i, 1 ≤ i → i < V.card →
        ∃ j, 1 ≤ j ∧ j < n ∧ r i = q j ∧ r (i+1) = q (j+1)) :
      capable u X v G V r (q 0) h t ∧ (∀ i, sends u X (r i) h (r (i+1))) ∧
        ∀ i, ∀ b ∈ V, sends u X (r i) h b → b = r (i+1) := by
    let P (a b : Fin n) :=
      (∀ g ∈ G, (a = q 0 → g = t ∨ g = h) → sends u X a g b) ∧
      (∀ c ∈ V, sends u X a h c → c = b)
    have all : ∀ i, P (r i) (r (i+1)) := by
      apply cycle_extend cr vp P
      intro i il
      by_cases iz : i = 0
      · subst i
        rw [r0]
        refine ⟨fun g _ cond => ?_,unique⟩
        rcases cond rfl with rfl | rfl
        · exact at'
        exact ah
      obtain ⟨j,jp,jl,a,b⟩ := tail i (by omega) il
      rw [a,b]
      refine ⟨fun g gm _ => ?_,fun c _ => next j jp jl h hg c⟩
      obtain ⟨c,sc⟩ := basic u X H.best.hu (q j) (H.ss gm)
      rw [next j jp jl g gm c sc] at sc
      exact sc
    exact ⟨fun i g gm cond => Or.inl ((all i).1 g gm cond),
      fun i => (all i).1 h hg (fun _ => Or.inr rfl),fun i => (all i).2⟩
  -- Two labels skipping q 1 would produce a forbidden tour on n−1 rows.
  have skip {h t : Fin m} (hg : h ∈ G) (tg : t ∈ G) (ne : t ≠ h)
      (ah : sends u X (q 0) h (q 2)) (at' : sends u X (q 0) t (q 2)) : False := by
    obtain ⟨r,cr,r0,matchr⟩ := skipFirst cy (by omega)
    have size : (univ.erase (q 1)).card = n-1 := by simp
    have rr (i) (ip : 1 ≤ i) (il : i ≤ n-1) : r i = q (i+1) := by
      by_cases lt : i < n-1
      · exact matchr i ip lt
      calc
        r i = r 0 := by rw [show i = 0 + (univ.erase (q 1)).card by omega, cr.2.1]
        _ = q 0 := r0
        _ = q (i+1) := by rw [show i+1 = 0 + (univ : Finset (Fin n)).card by omega, cy.2.1]
    have r1 : r 1 = q 2 := rr 1 le_rfl (by omega)
    have uniq (b) (bv : b ∈ univ.erase (q 1)) (s : sends u X (q 0) h b) : b = r 1 := by
      rw [r1]
      exact (limit H cy next hg s).resolve_left (mem_erase.mp bv).1
    obtain ⟨cp,dh,un⟩ := prepare cr (by omega) r0 hg (t:=t)
      (by rw [r1];exact ah) (by rw [r1];exact at') uniq
      (fun i ip il => ⟨i+1,by omega,by omega,rr _ ip (by omega),rr _ (by omega) (by omega)⟩)
    exact efx_priority_short_tour H (s:=q 1) cr hg tg ne cp (fun i j _ => low i j) dh un
  let A := G.filter fun g => ¬sends u X (q 0) g (q 2)
  have some : A.Nonempty := by
    obtain ⟨g,gm⟩ := H.some
    by_cases yes : sends u X (q 0) g (q 2)
    · obtain ⟨x,xg,ne⟩ := H.diff gm
      exact ⟨x,mem_filter.mpr ⟨xg,skip gm xg ne yes⟩⟩
    exact ⟨g,mem_filter.mpr ⟨gm,yes⟩⟩
  obtain ⟨h,ha⟩ := some
  obtain ⟨hg,no⟩ := mem_filter.mp ha
  obtain ⟨t,tg,ne⟩ := H.diff hg
  have uniq (b) (s : sends u X (q 0) h b) : b = q 1 :=
    (limit H cy next hg s).resolve_right (fun e => no (e ▸ s))
  obtain ⟨b,s⟩ := basic u X H.best.hu (q 0) (H.ss hg)
  rw [uniq b s] at s
  obtain ⟨_,dh,un⟩ := prepare cy (by omega) rfl hg s s (fun b _ => uniq b)
    (fun i ip il => ⟨i,ip,by omega,rfl,rfl⟩)
  refine fullReject H cy hg tg ne low dh (fun i b => un i b (mem_univ _)) ?_
  intro i ip il g gm
  obtain ⟨c,sc⟩ := basic u X H.best.hu (q i) (H.ss gm)
  rw [next i ip il g gm c sc] at sc
  exact sc
