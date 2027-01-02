import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TournamentScoresUnitBallotsOfBinaryCut
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.TournamentDegreeVectorRealizable
import AFTD.Kb.GameTheoryEconomics.BordaScore
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.UnitScoreSlackHeights

/-!
# tournament_scores_unit_ballots_of_positive_binary_cut

Topic: social_choice   Node: bd9a8240fb15

Provenance: original. Related work: IN-3896. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2. Restriction of the single-cut reduction to irreducible score lists. The binary X-ray sufficient condition in arXiv:2612.15764 Proposition 2 instead prescribes a whole ballot.

Let m≥2 and let d be any nondecreasing tournament score list of length m. For every n<m and r>0 with 2r≤n assume UnitStar.PositiveBinary n r. In detail, for each nondecreasing length-n list f realized as tournament outdegrees, with all entries ≥r−1 and all first r entries strictly below all later ones, and each natural height function H on the naturals satisfying H(0)=H(n)=0, f(i)+H(i)=i+H(i+1) at all zero-based indices and H(a)>0 for 0<a<n, require UnitStar.Cut f r. That is, three permutation ballots split every comparison and give Borda totals n−1 plus f, with exactly the first r candidates in the top r positions of ballot zero. Then three permutation ballots on m candidates split every comparison and give every candidate i Borda total m−1+d(i).
-/

open Finset
open scoped Classical
namespace UnitStar

/-- The cut assertion on sequences with strict inequalities at every
    nonempty proper prefix. -/
def PositiveBinary (m r : ℕ) : Prop :=
  ∀ d : Fin m → ℕ, Monotone d → tournament_degree_vector_realizable m d →
    (∀ i, r ≤ d i + 1) →
    (∀ i j : Fin m, i.val < r → r ≤ j.val → d i < d j) →
    (∀ H : ℕ → ℕ, H 0 = 0 → H m = 0 →
      (∀ i : Fin m, d i + H i.val = i.val + H (i.val+1)) →
      (∀ a, 0 < a → a < m → 0 < H a) → Cut d r)

/-- At a tight intermediate cut, the required initial group fits entirely
    in the left block. Except for a singleton it takes at most half. -/
lemma Segment.fit {p r : ℕ} {e : Fin p → ℕ} {H : ℕ → ℕ}
    (seg : Segment e H 0) (hr : 0 < r) (floor : ∀ i, r ≤ e i + 1)
    (gap : ∀ i j : Fin p, i.val < r → r ≤ j.val → e i < e j) :
    r ≤ p ∧ (p = 1 ∨ 2*r ≤ p) := by
  have estimate (a : ℕ) (ap : a ≤ p) : 2*a*r ≤ a*a + a + 2*H a := by
    induction a with
    | zero => simp
    | succ k ih =>
      let i : Fin p := ⟨k,ap⟩
      have step := seg.step i
      change e i + H k = k + H (k+1) at step
      nlinarith only [ih (by omega),step,floor i]
  have full := estimate p le_rfl
  rw [seg.stop] at full
  have hp := seg.pos
  have bound : 2*r ≤ p+1 := by
    by_contra! h
    nlinarith only [hp,h,full]
  refine ⟨by omega,?_⟩
  by_contra! bad
  let j : Fin p := ⟨p-1,by omega⟩
  let i : Fin p := ⟨0,hp⟩
  have endj : j.val+1 = p := by dsimp only [j]; omega
  have lr := gap i j hr (by omega)
  have upper : r ≤ e j := by have := floor i; omega
  have st := seg.step j
  rw [endj,seg.stop] at st
  have u : j.val + 1 < 2*r := by omega
  nlinarith only [estimate j.val j.isLt.le,st,upper,u]

lemma extend {n : ℕ}
    (hyp : ∀ m, m < n → ∀ r, 0 < r → 2*r ≤ m → PositiveBinary m r) :
    ∀ m, m < n → ∀ r, 0 < r → 2*r ≤ m → Binary m r := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro mn r hr rm d ord real floor gap
    obtain ⟨H,s,f,step⟩ := unit_score_slack_heights m d real
    by_cases pos : ∀ a, 0 < a → a < m → 0 < H a
    · exact hyp m mn r hr rm d ord real floor gap H s f step pos
    push Not at pos
    obtain ⟨p,hp,pm,low⟩ := pos
    obtain ⟨q,eq⟩ : ∃ q, m = p+q := ⟨m-p,by omega⟩
    subst m
    have hq : 0 < q := by omega
    have qp : q < p+q := by omega
    obtain ⟨l,u,high⟩ := segments hp hq ord s f step (fun _ _ _ => by omega)
    rw [show H p = 0 by omega] at l u
    let E (i : Fin p) := d (left q i)
    let F (j : Fin q) := p+q-1-d (right p j)
    have em : ∀ i, r ≤ E i + 1 := fun i => floor (left q i)
    have eg : ∀ i j : Fin p, i.val < r → r ≤ j.val → E i < E j :=
      fun i j => gap (left q i) (left q j)
    obtain ⟨rp,size⟩ := l.fit hr em eg
    have er := realize p E H l.ord l.start l.stop l.step
    have fr := realize q F (fun i => H (p+q-i)) u.ord u.start u.stop u.step
    have pe : Cut E r := by
      rcases size with small|large
      · exact single small E er r
      exact ih p pm (pm.trans mn) r hr large E l.ord er em eg
    have qf := finish q hq
      (fun k kq => ih k (kq.trans qp) (kq.trans (qp.trans mn))) F u.ord fr
    refine tightCompose hp hq rp pe qf (fun _ => rfl) ?_
    intro j
    exact Nat.add_sub_of_le (high _)

end UnitStar

theorem tournament_scores_unit_ballots_of_positive_binary_cut (m : ℕ) (hm : 2 ≤ m)
    (d : Fin m → ℕ) (hs : Monotone d) (h : tournament_degree_vector_realizable m d)
    (hyp : ∀ n, n < m → ∀ r, 0 < r → 2*r ≤ n → UnitStar.PositiveBinary n r) :
    ∃ P : Fin 3 → Equiv.Perm (Fin m),
      (∀ x y : Fin m, x ≠ y → ∃ v : Fin 3, P v x < P v y) ∧
      ∀ x : Fin m, borda_score 3 m P x = m - 1 + d x := by
  exact tournament_scores_unit_ballots_of_binary_cut m hm d hs h (UnitStar.extend hyp)
