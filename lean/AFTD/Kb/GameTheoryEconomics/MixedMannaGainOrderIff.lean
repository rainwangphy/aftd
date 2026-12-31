import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative

/-!
# mixed_manna_gain_order_iff

Topic: fair_division   Node: 0db8cc50036a

Provenance: helper lemma. IN-3546, OP-13. A new sufficient condition for ef1_po_mixed_manna_three_agents. Compare arXiv:1807.10684 section 4, where an ordered list of transfers works for two agents. The obstruction to fractional efficiency in arXiv:2607.17811 Theorem 4.3 permits integral improvements. The earlier mixed_manna_transfer_cycle motivates allowing the third agent to gain.

For three agents with additive signed real utilities, a move from an unfair efficient allocation must reach an efficient allocation, strictly raise the own utility of a source of EF1 failure and weakly preserve the third agent outside that failed comparison. One can select one move at every such starting assignment so every nonempty subset of selected moves gains some individual utility threshold without any member losing that threshold if and only if there is a single finite list of individual thresholds such that from each unfair efficient assignment some move strictly improves the list of met thresholds in lexicographic order.
-/

namespace MannaGain
open MixedManna MannaSplit Finset
variable {m : ℕ}
noncomputable abbrev Utility (v : Fin 3 → Fin m → ℝ) (A : Assignment m) (i : Fin 3) :=
  value v A i i
def bad (v : Fin 3 → Fin m → ℝ) (A : Assignment m) :=
  efficient v A ∧ ¬ fair v A
def move (v : Fin 3 → Fin m → ℝ) (A B : Assignment m) :=
  efficient v B ∧ ∃ i j : Fin 3, fails v A i j ∧ Utility v A i < Utility v B i ∧
    ∀ k, k ≠ i → k ≠ j → Utility v A k ≤ Utility v B k

def uncovered (v : Fin 3 → Fin m → ℝ) (F : Assignment m → Assignment m)
    (S : Finset (Assignment m)) :=
  ∃ i : Fin 3, ∃ t : ℝ, (∃ A ∈ S, Utility v A i < t ∧ t ≤ Utility v (F A) i) ∧
    ∀ A ∈ S, t ≤ Utility v A i → t ≤ Utility v (F A) i

def selectable (v : Fin 3 → Fin m → ℝ) :=
  ∃ F : Assignment m → Assignment m,
    (∀ A, bad v A → move v A (F A)) ∧
    ∀ S : Finset (Assignment m), S.Nonempty → (∀ A ∈ S, bad v A) → uncovered v F S

def above (v : Fin 3 → Fin m → ℝ) (A : Assignment m) (q : Fin 3 × ℝ) : Prop :=
  q.2 ≤ Utility v A q.1

def beats (v : Fin 3 → Fin m → ℝ) (B A : Assignment m) :
    List (Fin 3 × ℝ) → Prop
  | [] => False
  | q :: qs => (above v B q ∧ ¬above v A q) ∨
      ((above v B q ↔ above v A q) ∧ beats v B A qs)

lemma order {v : Fin 3 → Fin m → ℝ} {F : Assignment m → Assignment m}
    (S : Finset (Assignment m))
    (h : ∀ T ⊆ S, T.Nonempty → uncovered v F T) :
    ∃ qs, ∀ A ∈ S, beats v (F A) A qs := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases e : S = ∅
    · exact ⟨[],by simp [e]⟩
    obtain ⟨i,t,⟨A,ha,x,y⟩,keep⟩ := h S Subset.rfl (nonempty_iff_ne_empty.mpr e)
    let T := S.filter fun B => (above v (F B) (i,t) ↔ above v B (i,t))
    have ts : T ⊂ S := by
      refine ⟨filter_subset _ _,fun r => x.not_ge ?_⟩
      exact (mem_filter.mp (r ha)).2.mp y
    obtain ⟨qs,s⟩ := ih T ts (fun U u => h U (u.trans ts.1))
    refine ⟨(i,t) :: qs,fun B hb => ?_⟩
    rw [beats]
    by_cases g : above v (F B) (i,t) ↔ above v B (i,t)
    · exact Or.inr ⟨g,s B (mem_filter.mpr ⟨hb,g⟩)⟩
    have p : above v B (i,t) → above v (F B) (i,t) := keep B hb
    exact Or.inl (by tauto)

lemma trace {v : Fin 3 → Fin m → ℝ} {F : Assignment m → Assignment m}
    {S : Finset (Assignment m)} (ne : S.Nonempty)
    (qs : List (Fin 3 × ℝ)) (win : ∀ A ∈ S, beats v (F A) A qs) :
    uncovered v F S := by
  classical
  induction qs with
  | nil =>
    obtain ⟨A,a⟩ := ne
    exact (show False from win A a).elim
  | cons q qs ih =>
    by_cases gain : ∃ A ∈ S, above v (F A) q ∧ ¬above v A q
    · obtain ⟨A,a,p,r⟩ := gain
      refine ⟨q.1,q.2,⟨A,a,lt_of_not_ge r,p⟩,fun B b h => ?_⟩
      exact (win B b).elim (fun z => z.1) (fun z => z.1.mpr h)
    exact ih (fun A a => ((win A a).resolve_left (fun z => gain ⟨A,a,z⟩)).2)

lemma top {v : Fin 3 → Fin m → ℝ} (qs : List (Fin 3 × ℝ))
    (S : Finset (Assignment m)) (ne : S.Nonempty) :
    ∃ A ∈ S, ∀ B ∈ S, ¬beats v B A qs := by
  classical
  induction qs generalizing S with
  | nil =>
    obtain ⟨A,a⟩ := ne
    exact ⟨A,a,by simp [beats]⟩
  | cons q qs ih =>
    by_cases h : ∃ A ∈ S, above v A q
    · obtain ⟨A,a,x⟩ := h
      obtain ⟨C,c,r⟩ := ih (S.filter fun B => above v B q) ⟨A,mem_filter.mpr ⟨a,x⟩⟩
      obtain ⟨cs,cy⟩ := mem_filter.mp c
      refine ⟨C,cs,fun B b z => ?_⟩
      rcases z with ⟨_,n⟩|⟨p,t⟩
      · exact n cy
      exact r B (mem_filter.mpr ⟨b,p.mpr cy⟩) t
    obtain ⟨A,a,r⟩ := ih S ne
    refine ⟨A,a,fun B b z => ?_⟩
    exact z.elim (fun e => h ⟨B,b,e.1⟩) (fun e => r B b e.2)
end MannaGain
open Finset MixedManna MannaSplit MannaGain

theorem mixed_manna_gain_order_iff {m : ℕ} (v : Fin 3 → Fin m → ℝ) :
    selectable v ↔ ∃ qs : List (Fin 3 × ℝ), ∀ A, bad v A →
      ∃ B, move v A B ∧ beats v B A qs := by
  classical
  constructor
  · rintro ⟨F,step,h⟩
    let S := univ.filter (bad v)
    obtain ⟨qs,y⟩ := MannaGain.order (F:=F) (v:=v) S
      (fun T ts nt => h T nt fun _ a => (mem_filter.mp (ts a)).2)
    exact ⟨qs,fun A a => ⟨F A,step A a,y A (mem_filter.mpr ⟨mem_univ _,a⟩)⟩⟩
  rintro ⟨qs,s⟩
  have total (A : Assignment m) : ∃ B, bad v A → move v A B ∧ beats v B A qs := by
    by_cases a : bad v A
    · obtain ⟨B,b⟩ := s A a
      exact ⟨B,fun _ => b⟩
    exact ⟨A,fun h => (a h).elim⟩
  choose F f using total
  exact ⟨F,fun A a => (f A a).1,fun S ne h =>
    MannaGain.trace ne qs (fun A a => (f A (h A a)).2)⟩
