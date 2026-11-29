import AFTD.Prelude
import AFTD.Kb.Tcs.Op1385SparseClockArena
import AFTD.Kb.Tcs.PrioritizedBorelPaddingOffsetMaxPriority
import AFTD.Kb.Tcs.PrioritizedBorelPayoffTailCongr
import AFTD.Kb.Tcs.TreeGameEdge
import AFTD.Kb.Tcs.PrioritizedBorelGame

/-!
# prioritized_borel_sparse_clock_preserves_payoff

Topic: automata   Node: ae152760f33c

Provenance: helper lemma. arXiv:2611.10136, Conjecture 19. Exponential public padding of three-priority Borel games in OP-1385, experiment 44462.

The maximal recurring priority and the corresponding original branch payoff agree between an original edge sequence and its exponential-clock expansion.
-/

set_option maxHeartbeats 600000

namespace Op1385Clock
def node (B : ℕ) (v : List Bool) (i : ℕ) := encode B v ++ List.replicate i false

def idleEdge {Q : Type} (B : ℕ) (v : List Bool) (q : Q) (i : ℕ) : TreeGameEdge Q 3 :=
  ⟨node B v i,q,false,0,q⟩

def realEdge {Q : Type} (B : ℕ) (e : TreeGameEdge Q 3) : TreeGameEdge Q 3 :=
  ⟨node B e.source_node (gap B e.source_node.length),e.source_state,e.dir,e.prio,e.target_state⟩

theorem node_clock {B : ℕ} (hB : 1 < B) (v : List Bool) (i : ℕ) (hi : i ≤ gap B v.length) :
    slot B (node B v i).length = v.length ∧ (active B (node B v i).length ↔ i = gap B v.length) := by
  have hlen : (node B v i).length = start B v.length+i := by simp [node,encode_length hB]
  have he := timings hB v.length
  have hs := (slot_iff hB (start B v.length+i) v.length).mpr (by omega)
  rw [hlen]
  exact ⟨hs,by unfold active; rw [hs]; omega⟩

theorem idle_legal {Q : Type} (G : PrioritizedBorelGame Q 3) {B : ℕ} (hB : 1 < B)
    (v : List Bool) (q : Q) (i : ℕ) (hi : i < gap B v.length) :
    idleEdge B v q i ∈ (arena G B).edges := by
  have ha := mt (node_clock hB v i hi.le).2.mp hi.ne
  change if active B (node B v i).length then _ else _
  simp [ha,idleEdge]

theorem idle_unique {Q : Type} (G : PrioritizedBorelGame Q 3) {B : ℕ} (hB : 1 < B)
    (v : List Bool) (q : Q) (i : ℕ) (hi : i < gap B v.length) (e : TreeGameEdge Q 3)
    (he : e ∈ (arena G B).edges) (hv : e.source_node = node B v i) (hq : e.source_state = q) :
    e = idleEdge B v q i := by
  have ha := mt (node_clock hB v i hi.le).2.mp hi.ne
  change (if active B e.source_node.length then _ else e.dir = false ∧ e.prio = 0 ∧ e.target_state = e.source_state) at he
  rw [hv,if_neg ha] at he
  calc
    e = ⟨e.source_node,e.source_state,e.dir,e.prio,e.target_state⟩ := rfl
    _ = _ := by rw [hv,he.1,he.2.1,he.2.2,hq]; rfl

theorem read_real {Q : Type} {B : ℕ} (hB : 1 < B) (e : TreeGameEdge Q 3) : readEdge B (realEdge B e) = e := by
  unfold readEdge realEdge node
  rw [decode_phase hB _ _ le_rfl]

theorem real_legal {Q : Type} (G : PrioritizedBorelGame Q 3) {B : ℕ} (hB : 1 < B)
    (e : TreeGameEdge Q 3) (he : e ∈ G.edges) : realEdge B e ∈ (arena G B).edges := by
  have ha := (node_clock hB e.source_node _ le_rfl).2.mpr rfl
  change if active B (node B e.source_node _).length then readEdge B (realEdge B e) ∈ _ else _
  rwa [if_pos ha,read_real hB]

theorem real_outgoing {Q : Type} (G : PrioritizedBorelGame Q 3) {B : ℕ} (hB : 1 < B)
    (v : List Bool) (q : Q) (e : TreeGameEdge Q 3) (he : e ∈ (arena G B).edges)
    (hv : e.source_node = node B v (gap B v.length)) (hq : e.source_state = q) :
    readEdge B e ∈ G.edges ∧ (readEdge B e).source_node = v ∧ (readEdge B e).source_state = q ∧
      realEdge B (readEdge B e) = e := by
  have ha := (node_clock hB v _ le_rfl).2.mpr rfl
  change (if active B e.source_node.length then readEdge B e ∈ G.edges else _) at he
  have ha' : active B e.source_node.length := hv ▸ ha
  rw [if_pos ha'] at he
  have hr : (readEdge B e).source_node = v := by
    change decode B e.source_node = v
    rw [hv]
    exact decode_phase hB v _ le_rfl
  refine ⟨he,hr,hq,?_⟩
  change (⟨node B (readEdge B e).source_node _,e.source_state,e.dir,e.prio,e.target_state⟩ : TreeGameEdge Q 3) = e
  rw [hr,← hv]

end Op1385Clock


namespace Op1385Clock

theorem max_on_clock {B : ℕ} (hB : 1 < B) (f g : ℕ → Fin 3)
    (hact : ∀ n, g (last B n) = f n) (hidle : ∀ t, ¬active B t → g t = 0) (p : Fin 3) :
    maxInf1385 g p ↔ maxInf1385 f p := by
  have ff (q : Fin 3) (hq : q ≠ 0) : (∃ᶠ t in Filter.atTop, g t = q) ↔ ∃ᶠ n in Filter.atTop, f n = q := by
    simp only [Filter.frequently_atTop]
    constructor
    · intro h N
      obtain ⟨t,ht,hg⟩ := h (last B N)
      have ha : t = last B (slot B t) := by
        by_contra he
        exact hq (hg.symm.trans (hidle t he))
      refine ⟨slot B t,(last_strict hB).le_iff_le.mp (ht.trans_eq ha),?_⟩
      exact (hact _).symm.trans (ha ▸ hg)
    · intro h N
      obtain ⟨n,hn,hf⟩ := h N
      exact ⟨last B n,hn.trans ((last_strict hB).id_le _),(hact n).trans hf⟩
  have higher (q : Fin 3) (h : p < q) : q ≠ 0 := by
    intro hh
    subst q
    exact (Fin.not_lt_zero p) h
  constructor
  · rintro ⟨hf,hm⟩
    have hmax := fun q h => mt (ff q (higher q h)).mpr (hm q h)
    refine ⟨?_,hmax⟩
    by_cases hp : p = 0
    · subst p
      exact freqZero1385 f hmax
    · exact (ff p hp).mp hf
  · rintro ⟨hf,hm⟩
    have hmax := fun q h => mt (ff q (higher q h)).mp (hm q h)
    refine ⟨?_,hmax⟩
    by_cases hp : p = 0
    · subst p
      exact freqZero1385 g hmax
    · exact (ff p hp).mpr hf

def expand {Q : Type} (B : ℕ) (π : ℕ → TreeGameEdge Q 3) (t : ℕ) : TreeGameEdge Q 3 :=
  let n := slot B t
  if active B t then realEdge B (π n) else
    idleEdge B (π n).source_node (π n).source_state (t - start B n)

theorem expand_last {Q : Type} {B : ℕ} (hB : 1 < B) (π : ℕ → TreeGameEdge Q 3) (n : ℕ) :
    expand B π (last B n) = realEdge B (π n) := by
  simp [expand,active,slot_last hB]

theorem expand_payoff {Q : Type} (G : PrioritizedBorelGame Q 3) {B : ℕ} (hB : 1 < B)
    (π : ℕ → TreeGameEdge Q 3) : op1385Payoff (arena G B) (expand B π) ↔ op1385Payoff G π := by
  have hmax := max_on_clock hB (fun n => (π n).prio) (fun t => (expand B π t).prio)
    (fun n => by rw [expand_last hB]; rfl) (fun t ht => by simp [expand,ht,idleEdge])
  have hdir : (fun n => (expand B π (last B n)).dir) = (fun n => (π n).dir) :=
    funext (fun n => by rw [expand_last hB]; rfl)
  constructor
  · rintro ⟨p,hr,hm,hb⟩
    obtain ⟨h₁,h₂⟩ := (hmax p).mp ⟨hr,hm⟩
    exact ⟨p,h₁,h₂,hdir ▸ hb⟩
  · rintro ⟨p,hr,hm,hb⟩
    obtain ⟨h₁,h₂⟩ := (hmax p).mpr ⟨hr,hm⟩
    refine ⟨p,h₁,h₂,?_⟩
    change (fun n => (expand B π (last B n)).dir) ∈ G.winning_sets p
    rwa [hdir]

end Op1385Clock

theorem prioritized_borel_sparse_clock_preserves_payoff {Q : Type} (G : PrioritizedBorelGame Q 3)
    {B : ℕ} (hB : 1 < B) (π : ℕ → TreeGameEdge Q 3) :
    op1385Payoff (op1385SparseClockArena G B) (Op1385Clock.expand B π) ↔ op1385Payoff G π := Op1385Clock.expand_payoff G hB π
