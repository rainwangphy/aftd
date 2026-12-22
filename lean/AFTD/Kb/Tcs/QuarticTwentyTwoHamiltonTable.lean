import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticTurnMaskEnumeration
import AFTD.Kb.Tcs.QuarticTreeResidueModFour
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# quartic_twenty_two_hamilton_table

Topic: graphs   Node: 4cfd43684d3c

Provenance: helper lemma. OP-3798. IN-2306. Counts for the 22-vertex graph constructed by a six-edge join in experiments 72914 and 72917. Reuses the incidence and connectivity arguments of quartic_seventeen_separated_slice.

For the explicit simple graph on 22 vertices and any function from edge sets to an additive commutative monoid, the sum over all edge sets for which both colors are connected spanning 2-regular graphs equals the sum over the listed masks and their complements.
-/

set_option maxHeartbeats 9600000
set_option maxRecDepth 8000
namespace QTurn22
theorem checkTable : checked22 = true := by decide +kernel
def words22 := tours22 ++ tours22.map invM
end QTurn22

set_option maxHeartbeats 9600000
set_option maxRecDepth 8000
namespace QTurn22
open Finset Q3798Graph Q3798Fourier SimpleGraph
open scoped Classical
noncomputable section

def lab (i : Idx) := s((endsOf i).1,(endsOf i).2)
def net : SimpleGraph Site := fromEdgeSet (Set.range lab)
instance netDec : DecidableRel net.Adj := Classical.decRel _

lemma lab_mem (i : Idx) : lab i ∈ net.edgeSet := by
  have h : ∀ j : Idx, (endsOf j).1 ≠ (endsOf j).2 := by decide +kernel
  rw [net,edgeSet_fromEdgeSet]
  exact ⟨⟨i,rfl⟩,by simp [lab,h i]⟩

def key : Idx ≃ net.edgeSet :=
  Equiv.ofBijective (fun i => ⟨lab i,lab_mem i⟩) (by
    constructor
    · have h : ∀ i j : Idx,
          ((endsOf i).1=(endsOf j).1 ∧ (endsOf i).2=(endsOf j).2 ∨
           (endsOf i).1=(endsOf j).2 ∧ (endsOf i).2=(endsOf j).1) → i=j := by decide +kernel
      intro i j e
      exact h i j (Sym2.eq_iff.mp (congrArg Subtype.val e))
    · rintro ⟨e,he⟩
      rw [net,edgeSet_fromEdgeSet] at he
      obtain ⟨i,hi⟩ := he.1
      exact ⟨i,Subtype.ext hi⟩)

lemma flag (v : Site) (i : Idx) : (row v).1.testBit i.val = true ↔ v ∈ (key i).val := by
  have h : ∀ u : Site, ∀ j : Idx, (row u).1.testBit j.val = true ↔
        u=(endsOf j).1 ∨ u=(endsOf j).2 := by decide +kernel
  change _ ↔ v ∈ lab i
  rw [h]
  simp [lab]

def short (x : Nat) := x < 2^44
lemma bounded (v : Site) : short (row v).1 := by
  exact (show ∀ w : Site, (row w).1 < 2^44 by decide +kernel) v

lemma high {x i : Nat} (hx : short x) (hi : 44 ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))

def pick (x : Nat) := univ.filter fun e : net.edgeSet => x.testBit (key.symm e).val = true

lemma pick_mem (x : Nat) (i : Idx) : key i ∈ pick x ↔ x.testBit i.val = true := by
  simp [pick]

lemma pick_inj {x y : Nat} (hx : short x) (hy : short y) (eq : pick x=pick y) : x=y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i<44
  · exact Bool.eq_iff_iff.mpr (by rw [←pick_mem x ⟨i,h⟩,←pick_mem y ⟨i,h⟩,eq])
  · rw [high hx (by omega),high hy (by omega)]

lemma hit_all (X : Finset net.edgeSet) : ∃ x, short x ∧ pick x=X := by
  induction X using Finset.induction_on with
  | empty => exact ⟨0,by unfold short; decide,by ext; simp [pick]⟩
  | @insert e S _ ih =>
    obtain ⟨x,hx,rfl⟩ := ih
    obtain ⟨i,rfl⟩ := key.surjective e
    refine ⟨x ||| 2^i.val,?_,?_⟩
    · unfold short
      by_contra! h
      obtain ⟨j,hj,hh⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h
      simp [high hx hj,show i.val≠j by omega] at hh
    · ext f
      obtain ⟨j,rfl⟩ := key.surjective f
      rw [mem_insert,pick_mem,pick_mem]
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,Fin.val_inj,key.injective.eq_iff]
      rw [eq_comm (a:=i),or_comm]

lemma inv_short {x} (hx : short x) : short (invM x) := by
  unfold short
  by_contra! h
  obtain ⟨j,hj,hh⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h
  rw [invM,full,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,high hx hj] at hh
  simp [not_lt.mpr hj] at hh

lemma pick_inv (x : Nat) : pick (invM x) = (pick x)ᶜ := by
  ext f
  obtain ⟨j,rfl⟩ := key.surjective f
  rw [mem_compl,pick_mem,pick_mem]
  rw [invM,full,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
  simp [j.isLt]

lemma sites_all (v : Site) : row v ∈ slots :=
  List.mem_map.mpr ⟨v,(show ∀ i : Site, i∈orderV by decide +kernel) v,rfl⟩

lemma slots_sub {q : Row} (h : q∈slots) : ∃ i, row i = q := by
  obtain ⟨v,_,e⟩ := List.mem_map.mp h
  exact ⟨v,e⟩
end
end QTurn22


set_option maxHeartbeats 9600000
set_option maxRecDepth 8000
namespace QTurn22
open Finset Q3798Graph Q3798Fourier SimpleGraph
open scoped Classical
noncomputable section

def duo (i j : Idx) := 2^i.val ||| 2^j.val
lemma bit_duo (i j : Idx) (k : Nat) :
    (duo i j).testBit k = true ↔ i.val=k ∨ j.val=k := by simp [duo,Nat.testBit_two_pow]

lemma pick_duo (i j : Idx) : pick (duo i j) = {key i,key j} := by
  ext e
  obtain ⟨k,rfl⟩ := key.surjective e
  rw [pick_mem,bit_duo]
  rw [mem_insert,mem_singleton,key.injective.eq_iff,key.injective.eq_iff,Fin.val_inj,Fin.val_inj]
  exact or_congr eq_comm eq_comm

lemma slot_pick (x : Nat) (v : Site) :
    pick (x &&& (row v).1) = (pick x).filter (fun e => v ∈ e.val) := by
  ext e
  obtain ⟨k,rfl⟩ := key.surjective e
  simp only [pick_mem,mem_filter,Nat.testBit_and,Bool.and_eq_true,flag]

lemma slot_deg (x : Nat) (v : Site) :
    (graph net (pick x)).degree v = 2 ↔ x &&& (row v).1 ∈ (row v).2 := by
  rw [graph_degree,←slot_pick,card_eq_two]
  constructor
  · rintro ⟨e,f,ne,eq⟩
    obtain ⟨i,rfl⟩ := key.surjective e
    obtain ⟨j,rfl⟩ := key.surjective f
    have c : ∀ u : Site, ∀ a b : Idx, a≠b →
        (row u).1.testBit a.val=true → (row u).1.testBit b.val=true →
        duo a b ∈ (row u).2 := by decide +kernel
    have h (k : Idx) : (x &&& (row v).1).testBit k.val=true ↔ i=k ∨ j=k := by
      rw [←pick_mem,eq]
      simp [eq_comm]
    have hs : x &&& (row v).1=duo i j := by
      apply Nat.eq_of_testBit_eq
      intro k
      apply Bool.eq_iff_iff.mpr
      rw [bit_duo]
      by_cases hk : k<44
      · simpa only [← Fin.val_inj] using h ⟨k,hk⟩
      simp [high (bounded v) (le_of_not_gt hk),show i.val≠k by omega,show j.val≠k by omega]
    rw [hs]
    apply c v i j (mt (congrArg key) ne)
    · exact (Bool.and_eq_true _ _|>.mp (show (x.testBit i.val && (row v).1.testBit i.val) = true by rw [← Nat.testBit_and]; exact (h i).mpr (Or.inl rfl))).2
    · exact (Bool.and_eq_true _ _|>.mp (show (x.testBit j.val && (row v).1.testBit j.val) = true by rw [← Nat.testBit_and]; exact (h j).mpr (Or.inr rfl))).2
  · intro hu
    have c : ∀ u : Site, ∀ w ∈ (row u).2, ∃ a b : Idx, a≠b ∧ w=duo a b := by decide +kernel
    obtain ⟨i,j,ne,h⟩ := c v _ hu
    exact ⟨key i,key j,key.injective.ne ne,by rw [h,pick_duo]⟩

lemma netReg : net.IsRegularOfDegree 4 := by
  intro v
  rw [←card_star]
  have z : (univ.filter fun i : Idx => (row v).1.testBit i.val=true).card = 4 :=
    (show ∀ u : Site, (univ.filter fun i : Idx => (row u).1.testBit i.val=true).card = 4 by decide +kernel) v
  rw [←z]
  symm
  apply card_bij (fun i _ => key i)
  · intro i hi
    simpa only [Q3798Graph.star,mem_filter,flag,mem_univ] using hi
  · exact fun _ _ _ _ h => key.injective h
  · intro e he
    obtain ⟨i,rfl⟩ := key.surjective e
    exact ⟨i,by simpa only [Q3798Graph.star,mem_filter,flag,mem_univ] using he,rfl⟩
end
end QTurn22


set_option maxHeartbeats 9600000
set_option maxRecDepth 8000
namespace QTurn22
open Finset Q3798Graph Q3798Fourier SimpleGraph
open scoped Classical
noncomputable section

lemma enumerate_masks (x m : Nat) (ls : List Row)
    (h : ∀ a∈ls, x &&& a.1 ∈ a.2) :
    x &&& ls.foldl (fun y a => y ||| a.1) m ∈ extend ls m (x &&& m) := by
  induction ls generalizing m with
  | nil => simp [extend]
  | cons a ls ih =>
    rcases a with ⟨s,os⟩
    rw [extend,List.mem_flatMap]
    refine ⟨x &&& s,h (s,os) (by simp),?_⟩
    have e : (x &&& m) &&& s = (x &&& s) &&& m := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_and]
      cases x.testBit i <;> cases m.testBit i <;> cases s.testBit i <;> rfl
    have f : (x &&& m) ||| (x &&& s) = x &&& (m ||| s) := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_and,Nat.testBit_or]
      cases x.testBit i <;> cases m.testBit i <;> cases s.testBit i <;> rfl
    rw [if_pos (beq_iff_eq.mpr e),f]
    exact ih (m ||| s) (fun a ha => h a (List.mem_cons_of_mem _ ha))

lemma includes {x : Nat} (hx : short x) (h0 : key 0 ∉ pick x)
    (hr : (graph net (pick x)).IsRegularOfDegree 2) : x ∈ extend slots 1 0 := by
  have t := enumerate_masks x 1 slots (by
    intro a ha
    obtain ⟨v,rfl⟩ := slots_sub ha
    exact (slot_deg x v).mp (hr v))
  have z : x &&& 1=0 := by
    rw [pick_mem] at h0
    have hz : x.testBit 0=false := Bool.eq_false_iff.mpr h0
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,show (1:Nat)=2^0 by decide,Nat.testBit_two_pow]
    by_cases w : 0=i
    · subst i; simp [hz]
    simp [w]
  rw [z,show slots.foldl (fun y a => y ||| a.1) 1 = full by decide +kernel,
    full,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hx] at t
  exact t

lemma hit (x : Nat) (v : Site) :
    (x &&& (row v).1)≠0 ↔ ∃ e ∈ pick x, v∈e.val := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero h
    rw [Nat.testBit_and,Bool.and_eq_true] at hi
    have lt : i<44 := by
      by_contra! k
      simp [high (bounded v) k] at hi
    let j : Idx := ⟨i,lt⟩
    exact ⟨key j,(pick_mem x j).mpr hi.1,(flag v j).mp hi.2⟩
  · rintro ⟨e,he,hv⟩ h
    obtain ⟨i,rfl⟩ := key.surjective e
    have one : (x &&& (row v).1).testBit i.val=true := by
      rw [Nat.testBit_and,Bool.and_eq_true,flag,←pick_mem]
      exact ⟨he,hv⟩
    simp [h] at one
end
end QTurn22


set_option maxHeartbeats 9600000
set_option maxRecDepth 8000
namespace QTurn22
open Finset Q3798Graph Q3798Fourier SimpleGraph
open scoped Classical
noncomputable section

lemma access {x : Nat} {e : net.edgeSet} (he : e∈pick x) {i j : Site}
    (hi : i∈e.val) (hj : j∈e.val) : (graph net (pick x)).Reachable i j := by
  obtain ⟨a,b,hab,_,_⟩ := ends net e
  have h : (graph net (pick x)).Adj a b :=
    (graph_edges net (pick x) s(a,b)).mpr ⟨e,he,hab⟩
  rw [hab,Sym2.mem_iff] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact .refl _
  · exact h.reachable
  · exact h.symm.reachable
  · exact .refl _

def marked (x r : Nat) :=
  ∀ e∈pick r, ∀ v ∈ e.val, (graph net (pick x)).Reachable 0 v

lemma wave_mark {x r : Nat} (h : marked x r) (v : Site) :
    marked x (wave x r (row v).1) := by
  unfold wave
  split
  · exact h
  next he =>
    obtain ⟨e,er,ev⟩ := (hit r v).mp (by simpa using he)
    intro f hf j hj
    obtain ⟨i,rfl⟩ := key.surjective f
    rw [pick_mem,Nat.testBit_or,Bool.or_eq_true,←pick_mem,←pick_mem,slot_pick,mem_filter] at hf
    rcases hf with hi | ⟨hi,hv⟩
    · exact h _ hi j hj
    · exact (h _ er v ev).trans (access hi hv hj)

lemma sweep_mark {x r : Nat} (h : marked x r) : marked x (sweep x r) := by
  suffices ∀ ls : List Site, marked x ((ls.map (fun v => (row v).1)).foldl (wave x) r) from
    this (List.finRange 22)
  intro ls
  induction ls generalizing r with
  | nil => exact h
  | cons v ls ih => exact ih (wave_mark h v)

lemma cert_tour (x : Nat) (h : checks x = true) : tour (graph net (pick x)) := by
  rw [checks,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
  have hr : (graph net (pick x)).IsRegularOfDegree 2 :=
    fun v => (slot_deg x v).mpr (List.contains_iff_mem.mp (h.1 _ (sites_all v)))
  refine ⟨?_,hr⟩
  have hm : marked x (x &&& (row 0).1) := by
    intro e he v hv
    rw [slot_pick,mem_filter] at he
    exact access he.1 he.2 hv
  have hspan : marked x (spanM x) := sweep_mark (sweep_mark (sweep_mark (sweep_mark (sweep_mark (sweep_mark (sweep_mark hm))))))
  rw [h.2] at hspan
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨0,fun v => ?_⟩
  have hv := hr v
  rw [graph_degree] at hv
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < _ by rw [hv]; decide)
  exact hspan e (mem_filter.mp he).1 v (mem_filter.mp he).2

lemma survives {x : Nat} (hx : short x) (hc : (graph net (pick x)).Connected) :
    ∀ r, splitM x r = false := by
  intro r
  by_contra! h
  have ht : splitM x r = true := Bool.eq_true_of_not_eq_false h
  simp only [splitM,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,List.all_eq_true,Bool.or_eq_true] at ht
  have clip : r &&& x = r := ht.1.2
  have hr : short r := by
    unfold short
    by_contra! hge
    obtain ⟨i,hi,one⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow hge
    rw [←clip,Nat.testBit_and,high hx hi] at one
    simp at one
  have active (i : Site) (hi : (r &&& (row i).1)≠0) :
      (row i).1 &&& r=(row i).1 &&& x :=
    (ht.2 _ (sites_all i)).resolve_left (by rw [Nat.and_comm]; exact hi)
  have nextEdge (i : Site) (hi : (r &&& (row i).1)≠0) (e : net.edgeSet) (he : e∈pick x)
      (ei : i∈e.val) : e∈pick r := by
    obtain ⟨j,rfl⟩ := key.surjective e
    have w := congrArg (fun u : Nat => u.testBit j.val) (active i hi)
    rw [pick_mem] at he ⊢
    simpa only [Nat.testBit_and,(flag i j).mpr ei,Bool.true_and,he] using w
  obtain ⟨k,hk⟩ := Nat.exists_testBit_of_ne_zero ht.1.1.1
  have lt : k<44 := by
    by_contra! hge
    simp [high hr hge] at hk
  let j : Idx := ⟨k,lt⟩
  obtain ⟨a,b,hab,_,_⟩ := ends net (key j)
  have start : (r &&& (row a).1) ≠ 0 :=
    (hit r a).mpr ⟨key j,(pick_mem r j).mpr hk,by simp [hab]⟩
  have reach {v w : Site} (p : (graph net (pick x)).Walk v w) :
      (r &&& (row v).1)≠0 → (r &&& (row w).1)≠0 := by
    induction p with
    | nil => exact id
    | @cons v t u adj _ ih =>
      intro hv
      obtain ⟨e,he,eq⟩ := (graph_edges net (pick x) s(v,t)).mp adj
      apply ih
      exact (hit r t).mpr ⟨e,nextEdge v hv e he (by simp [eq]),by simp [eq]⟩
  apply ht.1.1.2
  apply pick_inj hr hx
  ext f
  constructor
  · obtain ⟨i,rfl⟩ := key.surjective f
    rw [pick_mem,pick_mem]
    intro h1
    rw [←clip,Nat.testBit_and,Bool.and_eq_true] at h1
    exact h1.2
  · intro hf
    obtain ⟨v,w,he,_,_⟩ := ends net f
    obtain ⟨p⟩ := hc a v
    exact nextEdge v (reach p start) f hf (by simp [he])
end
end QTurn22


set_option maxHeartbeats 9600000
set_option maxRecDepth 8000
namespace QTurn22
open Finset Q3798Graph Q3798Fourier SimpleGraph
open scoped Classical
noncomputable section

abbrev pin := key 0
def cuts := (parts net tour).filter fun X => pin∉X
lemma table_hit (x : Nat) (hx : x ∈ tours22) : short x ∧ pick x ∈ cuts := by
  have h := List.all_eq_true.mp checkTable x hx
  simp only [cert,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
  rw [cuts,mem_filter,parts_mem,←pick_inv]
  refine ⟨h.1.1.1,⟨cert_tour _ h.1.2,cert_tour _ h.2⟩,?_⟩
  rw [pin,pick_mem]
  exact Bool.eq_false_iff.mp h.1.1.2

lemma sieve_keep {x : Nat} (h : ∀ w, rejectBy x w = false)
    {xs : List Nat} (hx : x ∈ xs) (ws : List Nat) : x ∈ sieve xs ws := by
  induction xs generalizing ws with
  | nil => simp at hx
  | cons y ys ih =>
    cases ws with
    | nil => simpa [sieve] using hx
    | cons w ws =>
      rw [sieve]
      rcases List.mem_cons.mp hx with e|t
      · subst y; simp [h]
      · split
        · exact ih t ws
        · exact List.mem_cons_of_mem _ (ih t ws)

lemma table_cover (X : Finset net.edgeSet) (hX : X ∈ cuts) :
    ∃ x ∈ tours22, pick x=X := by
  obtain ⟨x,hx,rfl⟩ := hit_all X
  rw [cuts,mem_filter,parts_mem,←pick_inv] at hX
  refine ⟨x,?_,rfl⟩
  rw [←quartic_turn_mask_enumeration,survivors]
  refine sieve_keep ?_ (includes hx hX.2 hX.1.1.2) _
  intro w
  unfold rejectBy
  split
  · exact survives (inv_short hx) hX.1.2.1 _
  · exact survives hx hX.1.1.1 _

lemma reindex_sum {R : Type} [AddCommMonoid R] (f : Finset net.edgeSet → R) :
    (∑ X∈cuts,f X)=∑ x∈tours22.toFinset, f (pick x) := by
  symm
  apply sum_bij (fun x _ => pick x)
  · intro x h
    exact (table_hit x (List.mem_toFinset.mp h)).2
  · intro x h y g
    exact pick_inj (table_hit x (List.mem_toFinset.mp h)).1 (table_hit y (List.mem_toFinset.mp g)).1
  · intro X h
    obtain ⟨x,hx,e⟩ := table_cover _ h
    exact ⟨x,List.mem_toFinset.mpr hx,e⟩
  · intros; rfl

lemma noDup22 : tours22.Nodup := by decide +kernel

lemma countTour : Nat.card (unord net tour)=610 := by
  rw [←pinned_parts net pin]
  have h := reindex_sum (fun _ => (1:Nat))
  simpa only [cuts,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,List.toFinset_card_of_nodup noDup22,
    show tours22.length=610 by decide +kernel] using h

lemma netConn : net.Connected := by
  have h := (table_hit 7954638723382 (by decide +kernel)).2
  have t := ((parts_mem net tour _).mp (mem_filter.mp h).1).1.1
  exact t.mono (le_sup_left.trans (graph_pair net _).2.le)

lemma countTree : Nat.card (unord (drop net 0) SimpleGraph.IsTree)%4=2 := by
  have h := quartic_tree_residue_mod_four 22 (by decide) net netConn netReg 0
  have c := h
  have hT := countTour
  unfold unord tour at hT
  simp only [and_assoc] at hT
  dsimp only at c
  rw [hT,show Nat.choose (22+1) 2=253 by decide] at c
  change Nat.card (unord (drop net 0) SimpleGraph.IsTree) % 4 = 2
  change 610%4 = (253 * Nat.card (unord (drop net 0) SimpleGraph.IsTree))%4 at c
  omega
end
end QTurn22

open QTurn22 Q3798Graph Q3798Fourier Finset in
open scoped Classical in
theorem quartic_twenty_two_hamilton_table {R : Type} [AddCommMonoid R] (f : Finset net.edgeSet → R) :
    (∑ X∈parts net tour, f X) = (words22.map (fun x => f (pick x))).sum := by
  have h : (∑ X∈cuts,f Xᶜ) =
      ∑ X ∈ (parts net tour).filter (fun X => ¬pin∉X), f X := by
    apply sum_bij (fun x _ => xᶜ)
    · intro x hx
      simp only [cuts,mem_filter,parts_mem,compl_compl,mem_compl,not_not] at *
      tauto
    · intro x _ y _ e
      simpa using congrArg (fun X : Finset net.edgeSet => Xᶜ) e
    · intro y hy
      refine ⟨yᶜ,?_,compl_compl _⟩
      simp only [cuts,mem_filter,parts_mem,compl_compl,mem_compl,not_not] at *
      tauto
    · intros; rfl
  rw [←sum_filter_add_sum_filter_not (parts net tour) (fun X => pin∉X),←h]
  change (∑ X ∈ cuts, f X) + (∑ X ∈ cuts, f Xᶜ) = _
  rw [reindex_sum,reindex_sum,List.sum_toFinset _ noDup22,List.sum_toFinset _ noDup22]
  simp only [words22,List.map_append,List.sum_append,List.map_map,Function.comp_def,pick_inv]
