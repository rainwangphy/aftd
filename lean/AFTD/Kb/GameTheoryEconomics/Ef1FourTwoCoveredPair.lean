import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourStrictCommon
import AFTD.Kb.GameTheoryEconomics.Ef1FourUnpad
import AFTD.Kb.GameTheoryEconomics.Ef1FourPivotActual
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.Ef1FourPivotPropagation
import AFTD.Kb.GameTheoryEconomics.Ef1FourLowerCrossingParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourTwoErasureFlags
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourLocalCrossingParity
import AFTD.Kb.GameTheoryEconomics.Ef1FourCycleWeights
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ef1_four_two_covered_pair

Topic: fair_division   Node: bde5e6d90d7c

Provenance: original. Related work: Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. The source treats three agents and asks about four or more. The two covered seats test is an intermediate step toward ef1_four_vacancy_second_round with three independent observers. Compare the larger negative instances in https://hexagonmath.org/2612.03439v2 and the secretive monotone-goods setting in https://cdn.aaai.org/ojs/3995/3995-13-7054-1-10-20190704.pdf . This uses the crossing method from ef1_four_common_three_binary and ef1_four_pivot_propagation. AFTD experiments 87103, 87105, 87106, 87123, 87125 and 87129.

For every natural number m of items and all real-valued functions v and w on subsets of Fin m, consider the three observers with profile EfTwinBridge.profile v w, giving observers 0 and 1 valuation v and observer 2 valuation w. There is a single available seating with spare bundle X and assigned bundles R i such that both R 0 and R 1 are covered. An available seating partitions the m items into four indexed bundles, possibly empty, and assigns the observers to distinct slots with the remaining slot spare. Each observer values their own bundle at least as highly as each assigned bundle and the spare, either directly or after one deletion from the two compared bundles in total, chosen separately for each comparison. A shortening is a bundle itself or that bundle with one of its items erased. For R 0 there is a shortening y that is also a shortening of a spare in some available seating for this same profile. For R 1 there is such a shortening z. The two witness seatings can be different.
-/

namespace EfTwin
open EfPivot (bad cut)
def plane (v : ℕ → ℝ) : Prop :=
  v 8 < v 72 ∧ v 72 < v 136 ∧ v 136 < v 208

/-- Erasing one marker in each nonpivot slot crosses the pivot's value. -/
def upper (v : ℕ → ℝ) (q : ℕ) : Prop :=
  (q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) ∧
  (q = 0 → v 64 < v 8 ∧ v 128 < v 8 ∧ v 192 < v 8) ∧
  (q = 1 → v 72 < v 0 ∧ v 128 < v 72 ∧ v 192 < v 72) ∧
  (q = 2 → v 136 < v 0 ∧ v 136 < v 64 ∧ v 192 < v 136) ∧
  (q = 3 → v 208 < v 0 ∧ v 208 < v 64 ∧ v 208 < v 128)

/-- Each of the three new items is added to one nonpivot slot.
Renumber them in order of their destinations. -/
def lower (v : ℕ → ℝ) (p : ℕ) : Prop :=
  (p = 1 ∨ p = 2) ∧
  (p = 1 → v 72 < v 9 ∧ v 138 < v 72 ∧ v 212 < v 72) ∧
  (p = 2 → v 136 < v 9 ∧ v 136 < v 74 ∧ v 212 < v 136)

def spread (v : ℕ → ℝ) : Prop :=
  ∀ t ∈ [1,2,4], v 136 < v (8+t) ∧ v 136 < v (72+t) ∧
    v (136+t) < v 72 ∧ v (208+t) < v 72

def blocked (v w : ℕ → ℝ) (h : ℕ → Prop) (a b c d : ℕ) : Prop :=
  let B : Fin 4 → ℕ := ![a,b,c,d]
  ∀ (f : Fin 3 → Fin 4) (t : Fin 4), Function.Injective f → (∀ i, f i ≠ t) →
    (∀ i j, f i ≠ j → ¬ EfPivot.bad (if i = 2 then w else v) (B (f i)) (B j)) →
    (∀ z, EfPivot.cut (B t) z → ¬ h z) ∧
    ((∀ z, EfPivot.cut (B (f 0)) z → h z) ∨
                    (∀ z, EfPivot.cut (B (f 1)) z → h z))
def closed (v w : ℕ → ℝ) (h : ℕ → Prop) (c d : ℕ) : Prop :=
  ∀ a i j e, EfPivot.masks a i j e → blocked v w h (8+a) (72+i) (c+j) (d+e)


set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

structure Obstruction where
  v : ℕ → ℝ
  w : ℕ → ℝ
  h : ℕ → Prop
  q : ℕ
  p : ℕ
  sepV : ∀ i j : ℕ, i / 64 ≠ j / 64 → v i ≠ v j
  sepW : ∀ i j : ℕ, i / 64 ≠ j / 64 → w i ≠ w j
  base : plane v
  up : upper v q
  down : lower v p
  stay : EfTwin.closed v w h 136 208
  move : EfTwin.closed v w h 152 192
  missing : ¬ spread v

theorem rev (s : Obstruction) (x y : ℕ) (e : x / 64 ≠ y / 64)
    (h : ¬ s.v x < s.v y) : s.v y < s.v x :=
  lt_of_le_of_ne (not_lt.mp h) (s.sepV x y e).symm

theorem Obstruction.complete (s : Obstruction)
    (h00 : ¬ s.v 9 < s.v 136)
    (h01 : ¬ s.v 10 < s.v 136)
    (h02 : ¬ s.v 12 < s.v 136)
    (h10 : ¬ s.v 73 < s.v 136)
    (h11 : ¬ s.v 74 < s.v 136)
    (h12 : ¬ s.v 76 < s.v 136)
    (h20 : ¬ s.v 72 < s.v 137)
    (h21 : ¬ s.v 72 < s.v 138)
    (h22 : ¬ s.v 72 < s.v 140)
    (h30 : ¬ s.v 72 < s.v 209)
    (h31 : ¬ s.v 72 < s.v 210)
    (h32 : ¬ s.v 72 < s.v 212)
    : False := by
  apply s.missing
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact ⟨rev s 9 136 (by decide) h00, rev s 73 136 (by decide) h10, rev s 72 137 (by decide) h20, rev s 72 209 (by decide) h30⟩
  · exact ⟨rev s 10 136 (by decide) h01, rev s 74 136 (by decide) h11, rev s 72 138 (by decide) h21, rev s 72 210 (by decide) h31⟩
  · exact ⟨rev s 12 136 (by decide) h02, rev s 76 136 (by decide) h12, rev s 72 140 (by decide) h22, rev s 72 212 (by decide) h32⟩


def ready (v : ℕ → ℝ) (a b c d : ℕ) : Prop :=
  ¬ bad v a b ∧ ¬ bad v a c ∧ ¬ bad v a d
def red (h : ℕ → Prop) (x : ℕ) := ∀ z, cut x z → h z
def green (h : ℕ → Prop) (x : ℕ) := ∀ z, cut x z → ¬ h z
def result (h : ℕ → Prop) (x y t : ℕ) :=
  green h t ∧ (red h x ∨ red h y)

lemma accept (v : ℕ → ℝ) (a b c d : ℕ) :
    ¬ bad v a b → ¬ bad v a c → ¬ bad v a d → ¬ ready v a b c d → False :=
  fun x y z n => n ⟨x,y,z⟩
lemma redClause (h : ℕ → Prop) (x z : ℕ) (e : cut x z) :
    red h x → ¬ h z → False := fun r n => n (r z e)
lemma greenClause (h : ℕ → Prop) (x z : ℕ) (e : cut x z) :
    green h x → h z → False := fun r => r z e
lemma tPos (v : ℕ → ℝ) (x y z : ℕ) :
    v x < v y → v y < v z → ¬ v x < v z → False := fun a b c => c (lt_trans a b)
lemma tNeg (v : ℕ → ℝ) (x y z : ℕ) :
    ¬ v x < v y → ¬ v y < v z → v x < v z → False :=
  fun a b => not_lt_of_ge (le_trans (not_lt.mp b) (not_lt.mp a))
lemma upperCases (s : Obstruction) :
    ¬ s.q = 0 → ¬ s.q = 1 → ¬ s.q = 2 → ¬ s.q = 3 → False := by
  have := s.up.1
  grind
lemma lowerCases (s : Obstruction) : ¬ s.p = 1 → ¬ s.p = 2 → False := by
  have := s.down.1
  grind
lemma seen3 {A B C : Prop} {h : ℕ → Prop} {x y t : ℕ}
    (m : A → B → C → ¬ result h x y t → False) :
    A → B → C → ¬ green h t → False := fun a b c n => m a b c (fun r => n r.1)
lemma seen01 {A B C : Prop} {h : ℕ → Prop} {x y t : ℕ}
    (m : A → B → C → ¬ result h x y t → False) :
    A → B → C → ¬ red h x → ¬ red h y → False :=
  fun a b c n l => m a b c (fun r => r.2.elim n l)
lemma cut1p (v : ℕ → ℝ) (x y z : ℕ) (e : cut x z) :
    bad v x y → ¬ v z < v y → False := fun r n => n (r.1 z e)
lemma cut1n (v : ℕ → ℝ) (x y z : ℕ) (e : cut x z) :
    bad v x y → v y < v z → False := fun r n => lt_asymm (r.1 z e) n
lemma cut2p (v : ℕ → ℝ) (x y z : ℕ) (e : cut y z) :
    bad v x y → ¬ v x < v z → False := fun r n => n (r.2 z e)
lemma cut2n (v : ℕ → ℝ) (x y z : ℕ) (e : cut y z) :
    bad v x y → v z < v x → False := fun r n => lt_asymm (r.2 z e) n
lemma sorted0 (s : Obstruction) : ¬ s.v 8 < s.v 72 → False :=
  fun n => n s.base.1
lemma sorted1 (s : Obstruction) : ¬ s.v 72 < s.v 136 → False :=
  fun n => n s.base.2.1
lemma sorted2 (s : Obstruction) : ¬ s.v 136 < s.v 208 → False :=
  fun n => n s.base.2.2
lemma up00 (s : Obstruction) : s.q = 0 → s.v 8 < s.v 64 → False :=
  fun a n => lt_asymm (s.up.2.1 a).1 n
lemma up01 (s : Obstruction) : s.q = 0 → s.v 8 < s.v 128 → False :=
  fun a n => lt_asymm (s.up.2.1 a).2.1 n
lemma up02 (s : Obstruction) : s.q = 0 → s.v 8 < s.v 192 → False :=
  fun a n => lt_asymm (s.up.2.1 a).2.2 n
lemma up10 (s : Obstruction) : s.q = 1 → s.v 0 < s.v 72 → False :=
  fun a n => lt_asymm (s.up.2.2.1 a).1 n
lemma up11 (s : Obstruction) : s.q = 1 → s.v 72 < s.v 128 → False :=
  fun a n => lt_asymm (s.up.2.2.1 a).2.1 n
lemma up12 (s : Obstruction) : s.q = 1 → s.v 72 < s.v 192 → False :=
  fun a n => lt_asymm (s.up.2.2.1 a).2.2 n
lemma up20 (s : Obstruction) : s.q = 2 → s.v 0 < s.v 136 → False :=
  fun a n => lt_asymm (s.up.2.2.2.1 a).1 n
lemma up21 (s : Obstruction) : s.q = 2 → s.v 64 < s.v 136 → False :=
  fun a n => lt_asymm (s.up.2.2.2.1 a).2.1 n
lemma up22 (s : Obstruction) : s.q = 2 → s.v 136 < s.v 192 → False :=
  fun a n => lt_asymm (s.up.2.2.2.1 a).2.2 n
lemma up30 (s : Obstruction) : s.q = 3 → s.v 0 < s.v 208 → False :=
  fun a n => lt_asymm (s.up.2.2.2.2 a).1 n
lemma up31 (s : Obstruction) : s.q = 3 → s.v 64 < s.v 208 → False :=
  fun a n => lt_asymm (s.up.2.2.2.2 a).2.1 n
lemma up32 (s : Obstruction) : s.q = 3 → s.v 128 < s.v 208 → False :=
  fun a n => lt_asymm (s.up.2.2.2.2 a).2.2 n
lemma down10 (s : Obstruction) : s.p = 1 → s.v 9 < s.v 72 → False :=
  fun a n => lt_asymm (s.down.2.1 a).1 n
lemma down11 (s : Obstruction) : s.p = 1 → s.v 72 < s.v 138 → False :=
  fun a n => lt_asymm (s.down.2.1 a).2.1 n
lemma down12 (s : Obstruction) : s.p = 1 → s.v 72 < s.v 212 → False :=
  fun a n => lt_asymm (s.down.2.1 a).2.2 n
lemma down20 (s : Obstruction) : s.p = 2 → s.v 9 < s.v 136 → False :=
  fun a n => lt_asymm (s.down.2.2 a).1 n
lemma down21 (s : Obstruction) : s.p = 2 → s.v 74 < s.v 136 → False :=
  fun a n => lt_asymm (s.down.2.2 a).2.1 n
lemma down22 (s : Obstruction) : s.p = 2 → s.v 136 < s.v 212 → False :=
  fun a n => lt_asymm (s.down.2.2 a).2.2 n

lemma match0123 (v w : ℕ → ℝ) (h : ℕ → Prop) (a b c d : ℕ)
    (B : EfTwin.blocked v w h a b c d) :
    ready v a b c d → ready v b a c d → ready w c a b d →
    ¬ result h a b d → False := by
  intro u w0 w1 no
  let f : Fin 3 → Fin 4 := ![0,1,2]
  have r := B f 3 (by unfold f; decide) (by unfold f; decide) (by
    intro x y e
    fin_cases x <;> fin_cases y
    · exact (e rfl).elim
    · exact u.1
    · exact u.2.1
    · exact u.2.2
    · exact w0.1
    · exact (e rfl).elim
    · exact w0.2.1
    · exact w0.2.2
    · exact w1.1
    · exact w1.2.1
    · exact (e rfl).elim
    · exact w1.2.2)
  exact no r

lemma match0132 (v w : ℕ → ℝ) (h : ℕ → Prop) (a b c d : ℕ)
    (B : EfTwin.blocked v w h a b c d) :
    ready v a b c d → ready v b a c d → ready w d a b c →
    ¬ result h a b c → False := by
  intro u w0 w1 no
  let f : Fin 3 → Fin 4 := ![0,1,3]
  have r := B f 2 (by unfold f; decide) (by unfold f; decide) (by
    intro x y e
    fin_cases x <;> fin_cases y
    · exact (e rfl).elim
    · exact u.1
    · exact u.2.1
    · exact u.2.2
    · exact w0.1
    · exact (e rfl).elim
    · exact w0.2.1
    · exact w0.2.2
    · exact w1.1
    · exact w1.2.1
    · exact w1.2.2
    · exact (e rfl).elim)
  exact no r

lemma match0213 (v w : ℕ → ℝ) (h : ℕ → Prop) (a b c d : ℕ)
    (B : EfTwin.blocked v w h a b c d) :
    ready v a b c d → ready v c a b d → ready w b a c d →
    ¬ result h a c d → False := by
  intro u w0 w1 no
  let f : Fin 3 → Fin 4 := ![0,2,1]
  have r := B f 3 (by unfold f; decide) (by unfold f; decide) (by
    intro x y e
    fin_cases x <;> fin_cases y
    · exact (e rfl).elim
    · exact u.1
    · exact u.2.1
    · exact u.2.2
    · exact w0.1
    · exact w0.2.1
    · exact (e rfl).elim
    · exact w0.2.2
    · exact w1.1
    · exact (e rfl).elim
    · exact w1.2.1
    · exact w1.2.2)
  exact no r

lemma match0231 (v w : ℕ → ℝ) (h : ℕ → Prop) (a b c d : ℕ)
    (B : EfTwin.blocked v w h a b c d) :
    ready v a b c d → ready v c a b d → ready w d a b c →
    ¬ result h a c b → False := by
  intro u w0 w1 no
  let f : Fin 3 → Fin 4 := ![0,2,3]
  have r := B f 1 (by unfold f; decide) (by unfold f; decide) (by
    intro x y e
    fin_cases x <;> fin_cases y
    · exact (e rfl).elim
    · exact u.1
    · exact u.2.1
    · exact u.2.2
    · exact w0.1
    · exact w0.2.1
    · exact (e rfl).elim
    · exact w0.2.2
    · exact w1.1
    · exact w1.2.1
    · exact w1.2.2
    · exact (e rfl).elim)
  exact no r

lemma match0312 (v w : ℕ → ℝ) (h : ℕ → Prop) (a b c d : ℕ)
    (B : EfTwin.blocked v w h a b c d) :
    ready v a b c d → ready v d a b c → ready w b a c d →
    ¬ result h a d c → False := by
  intro u w0 w1 no
  let f : Fin 3 → Fin 4 := ![0,3,1]
  have r := B f 2 (by unfold f; decide) (by unfold f; decide) (by
    intro x y e
    fin_cases x <;> fin_cases y
    · exact (e rfl).elim
    · exact u.1
    · exact u.2.1
    · exact u.2.2
    · exact w0.1
    · exact w0.2.1
    · exact w0.2.2
    · exact (e rfl).elim
    · exact w1.1
    · exact (e rfl).elim
    · exact w1.2.1
    · exact w1.2.2)
  exact no r

lemma match0321 (v w : ℕ → ℝ) (h : ℕ → Prop) (a b c d : ℕ)
    (B : EfTwin.blocked v w h a b c d) :
    ready v a b c d → ready v d a b c → ready w c a b d →
    ¬ result h a d b → False := by
  intro u w0 w1 no
  let f : Fin 3 → Fin 4 := ![0,3,2]
  have r := B f 1 (by unfold f; decide) (by unfold f; decide) (by
    intro x y e
    fin_cases x <;> fin_cases y
    · exact (e rfl).elim
    · exact u.1
    · exact u.2.1
    · exact u.2.2
    · exact w0.1
    · exact w0.2.1
    · exact w0.2.2
    · exact (e rfl).elim
    · exact w1.1
    · exact w1.2.1
    · exact (e rfl).elim
    · exact w1.2.2)
  exact no r

lemma match1203 (v w : ℕ → ℝ) (h : ℕ → Prop) (a b c d : ℕ)
    (B : EfTwin.blocked v w h a b c d) :
    ready v b a c d → ready v c a b d → ready w a b c d →
    ¬ result h b c d → False := by
  intro u w0 w1 no
  let f : Fin 3 → Fin 4 := ![1,2,0]
  have r := B f 3 (by unfold f; decide) (by unfold f; decide) (by
    intro x y e
    fin_cases x <;> fin_cases y
    · exact u.1
    · exact (e rfl).elim
    · exact u.2.1
    · exact u.2.2
    · exact w0.1
    · exact w0.2.1
    · exact (e rfl).elim
    · exact w0.2.2
    · exact (e rfl).elim
    · exact w1.1
    · exact w1.2.1
    · exact w1.2.2)
  exact no r

lemma match1230 (v w : ℕ → ℝ) (h : ℕ → Prop) (a b c d : ℕ)
    (B : EfTwin.blocked v w h a b c d) :
    ready v b a c d → ready v c a b d → ready w d a b c →
    ¬ result h b c a → False := by
  intro u w0 w1 no
  let f : Fin 3 → Fin 4 := ![1,2,3]
  have r := B f 0 (by unfold f; decide) (by unfold f; decide) (by
    intro x y e
    fin_cases x <;> fin_cases y
    · exact u.1
    · exact (e rfl).elim
    · exact u.2.1
    · exact u.2.2
    · exact w0.1
    · exact w0.2.1
    · exact (e rfl).elim
    · exact w0.2.2
    · exact w1.1
    · exact w1.2.1
    · exact w1.2.2
    · exact (e rfl).elim)
  exact no r

lemma match1302 (v w : ℕ → ℝ) (h : ℕ → Prop) (a b c d : ℕ)
    (B : EfTwin.blocked v w h a b c d) :
    ready v b a c d → ready v d a b c → ready w a b c d →
    ¬ result h b d c → False := by
  intro u w0 w1 no
  let f : Fin 3 → Fin 4 := ![1,3,0]
  have r := B f 2 (by unfold f; decide) (by unfold f; decide) (by
    intro x y e
    fin_cases x <;> fin_cases y
    · exact u.1
    · exact (e rfl).elim
    · exact u.2.1
    · exact u.2.2
    · exact w0.1
    · exact w0.2.1
    · exact w0.2.2
    · exact (e rfl).elim
    · exact (e rfl).elim
    · exact w1.1
    · exact w1.2.1
    · exact w1.2.2)
  exact no r

lemma match1320 (v w : ℕ → ℝ) (h : ℕ → Prop) (a b c d : ℕ)
    (B : EfTwin.blocked v w h a b c d) :
    ready v b a c d → ready v d a b c → ready w c a b d →
    ¬ result h b d a → False := by
  intro u w0 w1 no
  let f : Fin 3 → Fin 4 := ![1,3,2]
  have r := B f 0 (by unfold f; decide) (by unfold f; decide) (by
    intro x y e
    fin_cases x <;> fin_cases y
    · exact u.1
    · exact (e rfl).elim
    · exact u.2.1
    · exact u.2.2
    · exact w0.1
    · exact w0.2.1
    · exact w0.2.2
    · exact (e rfl).elim
    · exact w1.1
    · exact w1.2.1
    · exact (e rfl).elim
    · exact w1.2.2)
  exact no r

lemma match2301 (v w : ℕ → ℝ) (h : ℕ → Prop) (a b c d : ℕ)
    (B : EfTwin.blocked v w h a b c d) :
    ready v c a b d → ready v d a b c → ready w a b c d →
    ¬ result h c d b → False := by
  intro u w0 w1 no
  let f : Fin 3 → Fin 4 := ![2,3,0]
  have r := B f 1 (by unfold f; decide) (by unfold f; decide) (by
    intro x y e
    fin_cases x <;> fin_cases y
    · exact u.1
    · exact u.2.1
    · exact (e rfl).elim
    · exact u.2.2
    · exact w0.1
    · exact w0.2.1
    · exact w0.2.2
    · exact (e rfl).elim
    · exact (e rfl).elim
    · exact w1.1
    · exact w1.2.1
    · exact w1.2.2)
  exact no r

lemma match2310 (v w : ℕ → ℝ) (h : ℕ → Prop) (a b c d : ℕ)
    (B : EfTwin.blocked v w h a b c d) :
    ready v c a b d → ready v d a b c → ready w b a c d →
    ¬ result h c d a → False := by
  intro u w0 w1 no
  let f : Fin 3 → Fin 4 := ![2,3,1]
  have r := B f 0 (by unfold f; decide) (by unfold f; decide) (by
    intro x y e
    fin_cases x <;> fin_cases y
    · exact u.1
    · exact u.2.1
    · exact (e rfl).elim
    · exact u.2.2
    · exact w0.1
    · exact w0.2.1
    · exact w0.2.2
    · exact (e rfl).elim
    · exact w1.1
    · exact (e rfl).elim
    · exact w1.2.1
    · exact w1.2.2)
  exact no r

/- Replay positive reverse unit propagation on ordinary implication proofs.
Each input is an explicit application of one of the geometric or order facts above.
The literals denote the propositions in those types. Each derived line is a function
from the complements of its literals to False, checked by the kernel. -/
open Lean Elab Term Mathlib.Tactic.Sat in
elab "efTwinRup " cnf:str ppSpace lrat:str ppSpace "[" hs:term,* "]" : term => do
  let txt := cnf.getString
  let cert := lrat.getString
  let .success _ (_, arr) := Mathlib.Tactic.Sat.Parser.parseDimacs ⟨_,txt.startPos⟩
    | throwError "invalid CNF"
  let .success _ steps := Mathlib.Tactic.Sat.Parser.parseLRAT ⟨_,cert.startPos⟩
    | throwError "invalid LRAT"
  let ts := hs.getElems
  unless arr.size == ts.size do throwError "missing hypotheses"
  let mut atoms : Std.HashMap Nat Expr := {}
  let mut clauses : Array (Array Int) := #[#[]]
  let mut bindings : Array (Expr × Expr) := #[]
  for i in [:arr.size] do
    let e ← elabTermAndSynthesize ts[i]! none
    let ty ← instantiateMVars (← Meta.inferType e)
    let mut rest := ty
    for l in arr[i]! do
      let .forallE _ t b _ := rest | throwError "expected implication at input {i}"
      if l > 0 && !t.isAppOfArity ``Not 1 then throwError "expected negation at {i}"
      atoms := atoms.insert l.natAbs (if l > 0 then t.appArg! else t)
      rest := b
    unless rest.isConstOf ``False do throwError "expected conflict at {i}"
    bindings := bindings.push (ty,e)
    clauses := clauses.push arr[i]!
  let atom := fun (_d : Nat) (l : Int) => atoms[l.natAbs]!
  let no := fun (d : Nat) (l : Int) =>
    if l > 0 then mkApp (Lean.mkConst ``Not) (atom d l) else atom d l
  let typ := fun (d : Nat) (ls : Array Int) =>
    (ls.mapIdx fun j l => no (d+j) l).foldr (mkForall `h default) (Lean.mkConst ``False)
  let nest := fun (bindings : Array (Expr × Expr)) (body : Expr) =>
    bindings.foldr (fun b e => Expr.letE `h b.1 b.2 e true) body
  for step in steps do
    let .add cid ls refs := step | continue
    unless cid == clauses.size do throwError "require contiguous addition indices"
    let n := bindings.size
    let mut active : Std.HashMap Int Nat := {}
    for i in [:ls.size] do
      active := active.insert ls[i]! (n + i + 1)
    let mut line : Array (Expr × Expr) := #[]
    let mut contradiction := none
    for ref in refs do
      let id := ref.toNat
      unless id > 0 && id < clauses.size do throwError "invalid RUP reference"
      let clause := clauses[id]!
      let d := n + ls.size + line.size
      let mut missing := (0 : Int)
      for l in clause do
        unless active.contains l do
          unless missing == 0 do throwError "nonunit RUP reference"
          missing := l
      let under := if missing == 0 then d else d+1
      let mut e := mkBVar (under-id)
      for l in clause do
        e := mkApp e (mkBVar (if l == missing then 0 else under-active[l]!))
      if missing == 0 then
        contradiction := some e
        break
      -- All other literals are already false. The unit must be true.
      e := mkLambda `u default (no d missing) e
      if missing > 0 then
        e := mkApp2 (Lean.mkConst ``Classical.byContradiction) (atom d missing) e
      line := line.push (no d (-missing), e)
      active := active.insert (-missing) (d+1)
    let some clash := contradiction | throwError "RUP without conflict"
    let pf := (ls.mapIdx fun j l => no (n+j) l).foldr (mkLambda `h default) (nest line clash)
    bindings := bindings.push (typ n ls, pf)
    clauses := clauses.push ls
  unless clauses.back!.isEmpty do throwError "expected final empty clause"
  Meta.mkAuxTheorem (Lean.mkConst ``False) (nest bindings (mkBVar 0))

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 48000 in
theorem impossible (s : Obstruction) : False := by
  exact efTwinRup "p cnf 2966 1384\n1 0\n2 0\n3 0\n4 5 6 7 0\n8 9 0\n-4 -10 0\n-4 -11 0\n-4 -12 0\n-5 -13 0\n-8 -14 0\n-5 -15 0\n-8 -16 0\n-5 -17 0\n-8 -18 0\n-6 -19 0\n-9 -20 0\n-6 -21 0\n-9 -22 0\n-6 -23 0\n-9 -24 0\n-7 -25 0\n-7 -26 0\n-7 -27 0\n20 28 29 30 22 31 32 16 33 34 35 18 0\n-43 -2 0\n-44 27 0\n-44 23 0\n-53 -54 0\n-55 -3 0\n-79 -80 0\n-82 83 0\n-85 86 0\n-95 21 0\n-95 15 0\n-96 26 0\n-96 17 0\n-98 -83 0\n-99 80 0\n-102 103 0\n-106 107 0\n-123 -103 0\n-124 125 0\n-130 -107 0\n-131 -125 0\n-133 -28 0\n-136 -2 0\n133 136 44 139 0\n-140 -142 0\n-140 -143 0\n-145 -54 0\n140 145 55 149 0\n-150 151 0\n-150 153 0\n-156 158 0\n-161 163 0\n150 156 161 166 0\n-167 -80 0\n-139 -149 -166 167 0\n-177 146 0\n-177 147 0\n-179 80 0\n-180 -151 0\n-181 182 0\n-185 186 0\n-185 107 0\n180 181 185 189 0\n-139 -149 -189 82 85 0\n-194 93 0\n-195 20 0\n-196 51 0\n194 195 196 197 0\n-199 -158 0\n-200 -103 0\n199 200 124 201 0\n-197 -149 -201 167 0\n-203 -107 0\n-211 -2 0\n-214 217 0\n-219 -3 0\n140 53 219 220 0\n-242 -83 0\n-243 -223 0\n-244 103 0\n243 244 106 248 0\n-249 14 0\n-250 41 0\n249 250 196 251 0\n-251 -220 -248 242 0\n-254 125 0\n-259 -125 0\n-261 24 0\n-265 -51 0\n-271 -54 0\n-274 -3 0\n265 271 274 275 0\n-283 284 0\n-286 18 0\n-288 -284 0\n-288 -86 0\n-289 290 0\n-289 107 0\n243 102 289 293 0\n-294 269 0\n249 195 294 295 0\n-295 -275 -293 98 0\n-296 297 0\n-296 125 0\n199 123 296 300 0\n-295 -275 -300 79 0\n-302 -290 0\n-302 -107 0\n-303 -297 0\n-303 -125 0\n-305 -40 0\n-305 -306 0\n-305 -29 0\n-308 -2 0\n305 308 44 311 0\n-312 -314 0\n-312 -143 0\n-316 -54 0\n312 316 55 320 0\n-321 322 0\n-321 324 0\n-321 60 0\n-327 67 0\n-327 158 0\n-331 74 0\n-331 163 0\n321 327 331 335 0\n-336 -337 0\n-336 -80 0\n-311 -320 -335 336 0\n-311 -320 -335 82 85 0\n-339 -343 0\n-345 22 0\n-346 317 0\n-346 318 0\n339 345 346 347 0\n-347 -320 -335 98 0\n-348 337 0\n-348 80 0\n-349 -322 0\n-349 -324 0\n-350 351 0\n-350 103 0\n-354 355 0\n-354 107 0\n349 350 354 358 0\n-359 -192 0\n-311 -320 -358 359 0\n-311 -320 -358 82 85 0\n-362 92 0\n-363 20 0\n-364 50 0\n362 363 364 365 0\n-365 -320 -358 98 0\n-368 -351 0\n-368 -103 0\n-370 -163 0\n-371 -355 0\n-371 -107 0\n-373 -375 0\n-377 -379 0\n-377 -31 0\n-377 -22 0\n373 377 44 381 0\n-382 -384 0\n-386 -146 0\n-386 -317 0\n382 386 55 390 0\n-391 392 0\n-391 324 0\n-396 158 0\n-396 397 0\n-400 163 0\n-400 401 0\n391 396 400 404 0\n-405 -337 0\n-381 -390 -404 405 0\n-381 -390 -404 82 85 0\n-408 -411 0\n-413 22 0\n-414 387 0\n408 413 414 415 0\n-415 -390 -404 98 0\n-417 -392 0\n-417 -324 0\n-417 -393 0\n-418 419 0\n-418 351 0\n-422 423 0\n-422 355 0\n417 418 422 426 0\n-427 -192 0\n-427 -428 0\n-381 -390 -426 427 0\n-381 -390 -426 82 85 0\n-430 174 0\n-430 343 0\n-431 20 0\n-432 143 0\n-432 383 0\n430 431 432 433 0\n-433 -390 -426 98 0\n-434 192 0\n-434 428 0\n-435 -158 0\n-435 -397 0\n-436 -182 0\n-436 -351 0\n435 436 124 437 0\n-415 -390 -437 427 0\n-433 -390 -437 434 85 0\n-438 -163 0\n-438 -401 0\n-439 -423 0\n438 439 131 440 0\n-433 -381 -440 405 0\n-433 -415 -440 98 0\n-441 -443 0\n-445 -33 0\n441 445 214 449 0\n382 316 219 450 0\n-451 324 0\n-451 452 0\n-451 223 0\n-455 229 0\n-455 158 0\n451 455 400 459 0\n-449 -450 -459 336 0\n-460 -462 0\n-464 22 0\n460 464 346 465 0\n-465 -450 -459 242 0\n-466 -324 0\n-466 -223 0\n-466 -452 0\n-467 468 0\n-467 351 0\n466 467 354 471 0\n-472 14 0\n-473 20 0\n472 473 432 474 0\n-474 -450 -471 242 0\n-474 -450 -471 434 85 0\n-475 -158 0\n-475 -456 0\n-476 -468 0\n-476 -351 0\n-476 -245 0\n475 476 254 477 0\n-465 -450 -477 427 0\n-474 -450 -477 336 0\n-474 -450 -477 434 85 0\n438 371 259 478 0\n-474 -465 -478 242 0\n373 308 261 479 0\n-480 -143 0\n-480 -482 0\n-484 -317 0\n-484 -18 0\n480 484 274 488 0\n-489 279 0\n-489 490 0\n-489 163 0\n451 396 489 493 0\n-479 -488 -493 336 0\n-479 -488 -493 82 283 0\n-494 485 0\n-494 18 0\n460 345 494 495 0\n-495 -488 -493 348 283 0\n-495 -479 -493 288 0\n-495 -479 -493 348 82 0\n-496 497 0\n-496 290 0\n-496 355 0\n466 350 496 500 0\n-479 -488 -500 82 283 0\n-501 269 0\n472 431 501 502 0\n-502 -488 -500 98 0\n-502 -479 -500 288 0\n-502 -479 -500 434 82 0\n435 368 296 503 0\n-495 -488 -503 427 0\n-502 -488 -503 336 0\n-502 -488 -503 434 283 0\n-502 -495 -503 288 0\n-502 -495 -503 434 348 0\n-504 -279 0\n-504 -163 0\n-504 -490 0\n-505 -497 0\n-505 -355 0\n-505 -290 0\n504 505 303 506 0\n-495 -479 -506 427 0\n-502 -479 -506 336 0\n-502 -479 -506 434 82 0\n-502 -495 -506 98 0\n-507 -511 0\n-513 -16 0\n-513 -2 0\n-516 517 0\n-516 519 0\n507 513 516 520 0\n-521 -3 0\n312 53 521 522 0\n-534 535 0\n-534 83 0\n-537 -538 0\n-541 16 0\n-541 515 0\n-543 -535 0\n-543 -83 0\n-544 -223 0\n-545 546 0\n-545 103 0\n544 545 106 549 0\n-520 -522 -549 359 0\n-550 14 0\n-551 40 0\n550 551 364 552 0\n-553 -529 0\n-554 -546 0\n-554 -103 0\n-555 556 0\n-555 125 0\n553 554 555 559 0\n-552 -522 -559 79 0\n-560 -556 0\n-560 -125 0\n370 130 560 561 0\n-552 -520 -561 79 0\n-562 -20 0\n-562 -564 0\n-566 -31 0\n-566 -16 0\n562 566 516 570 0\n382 145 521 571 0\n-572 153 0\n-572 223 0\n-576 530 0\n-576 577 0\n-576 158 0\n572 576 400 580 0\n-570 -571 -580 167 0\n-570 -571 -580 534 85 0\n-581 -583 0\n-585 16 0\n-585 31 0\n581 585 177 586 0\n-586 -571 -580 179 85 0\n-587 -153 0\n-587 -223 0\n-587 -573 0\n-588 589 0\n-588 546 0\n-588 182 0\n587 588 185 592 0\n-570 -571 -592 427 0\n-570 -571 -592 534 85 0\n-593 14 0\n-594 511 0\n-594 20 0\n593 594 432 595 0\n-595 -571 -592 543 0\n-595 -571 -592 434 85 0\n-596 -530 0\n-596 -158 0\n-596 -577 0\n-597 -182 0\n-597 -546 0\n596 597 555 598 0\n-586 -571 -598 427 0\n-595 -571 -598 167 0\n-595 -571 -598 434 85 0\n438 203 560 599 0\n-586 -570 -599 427 0\n-595 -570 -599 167 0\n-595 -586 -599 543 0\n-600 -603 0\n-605 -606 0\n-605 -33 0\n-605 -16 0\n-609 610 0\n600 605 609 613 0\n-614 -517 0\n382 53 614 615 0\n-616 223 0\n-616 617 0\n-620 530 0\n616 620 400 625 0\n-613 -615 -625 79 0\n-626 535 0\n-629 -1 0\n-632 16 0\n629 632 96 633 0\n-634 -535 0\n-633 -615 -625 634 0\n-633 -615 -625 99 85 0\n-635 -223 0\n-635 -617 0\n-636 546 0\n635 636 106 640 0\n-613 -615 -640 427 0\n-641 14 0\n-642 511 0\n641 642 432 643 0\n-643 -615 -640 634 0\n-643 -615 -640 434 85 0\n-644 -622 0\n-645 -637 0\n-646 647 0\n644 645 646 650 0\n-633 -615 -650 427 0\n-643 -615 -650 79 0\n-651 -556 0\n438 130 651 652 0\n-643 -613 -652 79 0\n-643 -633 -652 634 0\n-643 -633 -652 434 99 0\n-653 24 0\n562 513 653 657 0\n-658 -517 0\n480 271 658 659 0\n616 576 489 660 0\n-657 -659 -660 79 0\n629 541 286 661 0\n-661 -659 -660 543 0\n-661 -659 -660 99 283 0\n-661 -657 -660 288 0\n-661 -657 -660 99 534 0\n635 545 289 662 0\n-657 -659 -662 427 0\n641 594 501 663 0\n-663 -659 -662 543 0\n-663 -659 -662 434 283 0\n-663 -657 -662 288 0\n-663 -657 -662 434 534 0\n-664 665 0\n-664 297 0\n-664 556 0\n596 554 664 668 0\n-661 -659 -668 427 0\n-663 -659 -668 79 0\n-663 -659 -668 434 283 0\n-663 -661 -668 288 0\n-663 -661 -668 434 99 0\n-669 -665 0\n-669 -556 0\n-669 -297 0\n504 302 669 670 0\n-661 -657 -670 427 0\n-663 -657 -670 79 0\n-663 -657 -670 434 534 0\n-663 -661 -670 543 0\n-663 -661 -670 434 99 0\n-685 -3 0\n-697 684 0\n537 95 697 698 0\n-705 680 0\n550 363 705 706 0\n-707 125 0\n-712 -74 0\n-713 -107 0\n-714 -125 0\n712 713 714 715 0\n-706 -698 -715 98 0\n-717 -719 0\n-721 -35 0\n717 721 685 725 0\n-738 680 0\n593 431 738 739 0\n435 200 707 740 0\n-739 -725 -740 167 0\n-762 24 0\n373 43 762 766 0\n-767 -680 0\n-767 -770 0\n-772 -35 0\n-776 -763 0\n-776 -672 0\n767 772 776 777 0\n-778 779 0\n-778 780 0\n-778 279 0\n616 396 778 783 0\n-766 -777 -783 79 0\n-784 785 0\n-784 284 0\n-787 18 0\n629 95 787 788 0\n-788 -777 -783 98 0\n-789 -785 0\n-789 -284 0\n-788 -766 -783 789 0\n-788 -766 -783 99 82 0\n-790 290 0\n635 102 790 794 0\n-766 -777 -794 427 0\n-795 269 0\n641 431 795 796 0\n-796 -777 -794 98 0\n-796 -766 -794 789 0\n-796 -766 -794 434 82 0\n-797 297 0\n435 123 797 801 0\n-788 -777 -801 427 0\n-796 -777 -801 79 0\n-796 -777 -801 434 784 0\n-796 -788 -801 789 0\n-796 -788 -801 434 99 0\n-802 -779 0\n-803 -791 0\n-804 -798 0\n802 803 804 805 0\n-788 -766 -805 427 0\n-796 -766 -805 79 0\n-809 -2 0\n-816 -54 0\n-834 -835 0\n-834 -80 0\n-843 30 0\n-844 817 0\n-844 818 0\n-846 835 0\n-846 80 0\n-852 853 0\n-852 107 0\n-868 -107 0\n-870 -375 0\n-873 -874 0\n-873 -875 0\n870 873 44 877 0\n-878 -384 0\n-881 -817 0\n878 881 55 885 0\n-886 824 0\n-891 157 0\n-894 162 0\n886 891 894 897 0\n-877 -885 -897 82 85 0\n-907 882 0\n-920 -428 0\n-923 28 0\n-926 428 0\n-927 -397 0\n-933 -443 0\n-942 222 0\n-950 -952 0\n-963 28 0\n870 809 261 969 0\n-970 -142 0\n-970 -482 0\n-973 -817 0\n-978 490 0\n942 891 978 981 0\n-982 18 0\n950 843 982 983 0\n-983 -969 -981 846 82 0\n-984 290 0\n-984 853 0\n-989 268 0\n-992 -162 0\n-992 -490 0\n-993 -853 0\n-993 -290 0\n992 993 303 994 0\n-983 -969 -994 920 0\n-995 -375 0\n-998 -22 0\n-998 -30 0\n995 998 44 1002 0\n-1003 -384 0\n-1006 -317 0\n-1006 -817 0\n1003 1006 55 1010 0\n-1011 1012 0\n-1016 328 0\n-1016 397 0\n-1019 332 0\n-1019 401 0\n1011 1016 1019 1022 0\n-1002 -1010 -1022 82 85 0\n-1026 -1029 0\n-1031 22 0\n-1031 30 0\n-1032 1007 0\n1026 1031 1032 1033 0\n-1034 337 0\n-1035 -1012 0\n-1035 -1013 0\n-1036 1037 0\n-1036 351 0\n-1040 1041 0\n-1040 355 0\n1035 1036 1040 1044 0\n-1045 -360 0\n-1045 -428 0\n-1002 -1010 -1044 1045 0\n-1002 -1010 -1044 82 85 0\n-1048 29 0\n-1049 314 0\n-1049 1004 0\n-1051 360 0\n-1052 -397 0\n-1053 -1037 0\n-1053 -351 0\n-1053 -849 0\n1052 1053 124 1054 0\n-1033 -1010 -1054 1045 0\n-1055 -332 0\n-1055 -401 0\n-1058 -375 0\n-1064 -384 0\n-1074 397 0\n-1077 401 0\n-1102 -428 0\n-1105 19 0\n-1108 428 0\n-1109 -397 0\n-1112 -401 0\n1064 1006 219 1123 0\n-1124 452 0\n-1127 397 0\n1124 1127 1077 1130 0\n-1131 -462 0\n-1131 -952 0\n-1134 999 0\n1131 1134 1032 1135 0\n-1135 -1123 -1130 1034 85 0\n1058 998 261 1149 0\n-1150 -384 0\n-1153 -1007 0\n1150 1153 274 1157 0\n-1158 490 0\n-1158 401 0\n1124 1074 1158 1161 0\n-1162 485 0\n-1162 974 0\n1131 1031 1162 1163 0\n-1163 -1157 -1161 98 0\n-1163 -1149 -1161 288 0\n-1169 482 0\n-1169 1152 0\n1109 1053 296 1171 0\n-1163 -1157 -1171 1102 0\n-1172 -490 0\n-1172 -401 0\n-1173 -1041 0\n1172 1173 303 1174 0\n-1163 -1149 -1174 1102 0\n-1175 -29 0\n-1175 -564 0\n-1178 -30 0\n-1178 -16 0\n1175 1178 516 1182 0\n1003 816 521 1183 0\n-1184 823 0\n-1184 943 0\n-1184 524 0\n-1187 529 0\n-1187 577 0\n-1187 328 0\n1184 1187 1019 1190 0\n-1182 -1183 -1190 834 0\n-1182 -1183 -1190 534 85 0\n-1191 -952 0\n-1194 16 0\n-1194 30 0\n1191 1194 844 1195 0\n-1195 -1183 -1190 543 0\n-1196 -823 0\n-1196 -524 0\n-1196 -943 0\n-1197 546 0\n-1197 849 0\n1196 1197 852 1201 0\n-1182 -1183 -1201 1045 0\n-1182 -1183 -1201 534 85 0\n-1202 539 0\n-1203 29 0\n1202 1203 1049 1204 0\n-1205 -529 0\n-1205 -328 0\n-1205 -577 0\n-1206 -546 0\n1205 1206 555 1207 0\n-1195 -1183 -1207 1045 0\n-1195 -1183 -1207 846 85 0\n-1204 -1183 -1207 834 0\n1055 868 560 1208 0\n-1195 -1182 -1208 1045 0\n-1209 -375 0\n1064 881 521 1217 0\n-1221 577 0\n-1221 397 0\n-1225 -952 0\n-1228 874 0\n1225 1228 907 1229 0\n-1237 564 0\n-1237 1211 0\n-1239 -577 0\n-1239 -397 0\n-1240 -589 0\n1239 1240 555 1241 0\n-1229 -1217 -1241 1102 0\n-1243 -443 0\n-1243 -564 0\n-1246 -606 0\n1243 1246 609 1250 0\n1064 816 614 1251 0\n-1252 943 0\n-1252 617 0\n-1255 577 0\n1252 1255 1077 1258 0\n-1250 -1251 -1258 626 85 0\n-1259 -1 0\n-1262 1179 0\n1259 1262 844 1263 0\n-1263 -1251 -1258 846 85 0\n-1264 -943 0\n-1264 -617 0\n-1265 1198 0\n1264 1265 852 1269 0\n-1250 -1251 -1269 1102 0\n-1271 1245 0\n-1273 -622 0\n-1274 -637 0\n1273 1274 646 1275 0\n-1263 -1251 -1275 1102 0\n1209 1178 653 1277 0\n1150 973 658 1278 0\n1252 1221 1158 1279 0\n-1277 -1278 -1279 834 0\n-1277 -1278 -1279 534 283 0\n1259 1194 982 1280 0\n-1280 -1278 -1279 543 0\n-1280 -1278 -1279 846 283 0\n1264 1197 984 1281 0\n-1277 -1278 -1281 1102 0\n-1277 -1278 -1281 534 283 0\n1239 1206 664 1283 0\n-1280 -1278 -1283 1102 0\n-1280 -1278 -1283 846 283 0\n1172 993 669 1284 0\n-1280 -1277 -1284 1102 0\n1058 809 762 1345 0\n-1346 -719 0\n-1354 490 0\n1252 1074 1354 1357 0\n-1358 974 0\n1259 843 1358 1359 0\n-1359 -1345 -1357 846 82 0\n-1377 -2 0\n-1380 1381 0\n-1385 -3 0\n-1397 1398 0\n-1397 83 0\n-1405 -1398 0\n-1405 -83 0\n-1407 1408 0\n-1407 103 0\n-1416 -1408 0\n-1417 125 0\n-1422 -125 0\n-1424 -28 0\n-1437 1438 0\n-1453 238 0\n-1454 28 0\n-1456 -1438 0\n-1476 617 0\n-1488 -1 0\n-1494 -617 0\n-1500 238 0\n-1512 24 0\n1424 1377 1512 1516 0\n-1517 -1381 0\n970 271 1517 1518 0\n1476 1437 978 1519 0\n-1516 -1518 -1519 79 0\n1494 1407 289 1521 0\n-1516 -1518 -1521 920 0\n1500 1454 989 1522 0\n-1523 1524 0\n-1523 297 0\n1456 1416 1523 1527 0\n-1522 -1518 -1527 79 0\n-1528 -297 0\n-1530 -1426 0\n-1533 -22 0\n-1533 -32 0\n1530 1533 1380 1537 0\n1003 316 1385 1538 0\n-1539 323 0\n-1539 524 0\n-1542 328 0\n1539 1542 1019 1545 0\n-1537 -1538 -1545 336 0\n-1546 -462 0\n-1549 32 0\n-1549 22 0\n1546 1549 346 1550 0\n-1551 -524 0\n-1551 -452 0\n-1552 1553 0\n-1552 1408 0\n-1552 351 0\n1551 1552 354 1556 0\n-1537 -1538 -1556 1045 0\n-1557 539 0\n-1560 -328 0\n-1560 -1438 0\n-1561 -1553 0\n-1561 -351 0\n-1561 -1408 0\n1560 1561 1417 1562 0\n-1550 -1538 -1562 1045 0\n1055 371 1422 1563 0\n-1550 -1537 -1563 1045 0\n-1564 -375 0\n-1576 1438 0\n-1576 397 0\n-1580 -462 0\n-1591 1582 0\n-1594 -1438 0\n-1594 -397 0\n-1607 452 0\n-1607 617 0\n-1614 -1 0\n-1619 -452 0\n-1619 -617 0\n-1625 1616 0\n1564 1533 1512 1632 0\n1150 484 1517 1633 0\n1607 1576 1158 1634 0\n-1632 -1633 -1634 1397 283 0\n1614 1549 494 1635 0\n-1635 -1633 -1634 1405 0\n-1635 -1632 -1634 288 0\n1619 1552 496 1636 0\n-1632 -1633 -1636 1102 0\n-1632 -1633 -1636 1397 283 0\n1594 1561 1523 1638 0\n-1635 -1633 -1638 1102 0\n-1635 -1633 -1638 348 283 0\n1172 505 1528 1639 0\n-1635 -1632 -1639 1102 0\n-1640 -1643 0\n-1645 -1646 0\n-1645 -16 0\n-1645 -32 0\n-1645 -1648 0\n-1649 1650 0\n-1649 1652 0\n1640 1645 1649 1653 0\n-1654 -517 0\n-1654 -1381 0\n1003 53 1654 1655 0\n-1656 524 0\n-1656 617 0\n-1659 1661 0\n-1659 529 0\n1656 1659 1019 1664 0\n-1653 -1655 -1664 79 0\n-1665 535 0\n-1668 -1 0\n-1671 16 0\n-1671 32 0\n1668 1671 96 1672 0\n-1673 -535 0\n-1673 -1398 0\n-1674 -617 0\n-1675 546 0\n-1675 1408 0\n1674 1675 106 1679 0\n-1653 -1655 -1679 1045 0\n-1680 539 0\n-1681 510 0\n1680 1681 1049 1682 0\n-1683 -1661 0\n-1684 -1676 0\n-1684 -546 0\n-1684 -1408 0\n-1685 1686 0\n1683 1684 1685 1689 0\n-1672 -1655 -1689 1045 0\n-1690 -556 0\n1055 130 1690 1691 0\n-1672 -1653 -1691 1045 0\n-1682 -1653 -1691 79 0\n-1692 -1643 0\n-1692 -564 0\n-1692 -1426 0\n-1695 -1646 0\n1692 1695 1649 1699 0\n1064 145 1654 1700 0\n-1701 617 0\n-1704 577 0\n-1704 1438 0\n1701 1704 1077 1707 0\n-1699 -1700 -1707 167 0\n-1699 -1700 -1707 1665 85 0\n-1708 -1 0\n-1711 567 0\n1708 1711 177 1712 0\n-1713 -617 0\n-1719 583 0\n-1719 1710 0\n-1720 1643 0\n-1720 1694 0\n-1720 564 0\n-1722 -577 0\n-1722 -1438 0\n1112 203 1690 1725 0\n-1712 -1699 -1725 1102 0\n-1741 617 0\n-1752 -1 0\n-1756 -617 0\n-1762 13 0\n-1762 10 0\n-1774 1775 0\n-1774 654 0\n-1774 1513 0\n1692 1645 1774 1778 0\n-1779 -1775 0\n-1779 -1650 0\n-1779 -654 0\n1150 271 1779 1780 0\n1741 1704 1158 1781 0\n-1778 -1780 -1781 79 0\n1752 1671 286 1782 0\n-1782 -1780 -1781 1673 0\n-1782 -1780 -1781 99 283 0\n-1782 -1778 -1781 288 0\n1756 1675 289 1783 0\n-1778 -1780 -1783 1102 0\n1762 1720 1169 1784 0\n-1784 -1780 -1783 1108 283 0\n-1784 -1778 -1783 288 0\n-1785 665 0\n-1785 1524 0\n1722 1684 1785 1789 0\n-1782 -1780 -1789 1102 0\n-1784 -1780 -1789 79 0\n-1784 -1780 -1789 1108 283 0\n-1790 -1686 0\n-1790 -665 0\n1172 302 1790 1791 0\n-1782 -1778 -1791 1102 0\n-1784 -1778 -1791 79 0\n-1836 763 0\n1564 1377 1836 1840 0\n-1841 -1793 0\n1346 772 1841 1842 0\n1741 1576 1354 1843 0\n-1840 -1842 -1843 79 0\n1756 1407 790 1845 0\n-1840 -1842 -1845 1102 0\n-1854 1855 0\n-1865 -54 0\n-1868 -3 0\n-1877 86 0\n-1880 34 0\n-1883 1884 0\n-1883 107 0\n-1890 125 0\n-1896 -107 0\n-1897 -125 0\n870 136 1854 1899 0\n-1904 -146 0\n-1904 -34 0\n-1914 34 0\n-1916 1884 0\n-1916 186 0\n-1921 1863 0\n1453 923 1921 1922 0\n-1924 -1910 0\n-1925 -186 0\n-1925 -1884 0\n1924 1925 1897 1926 0\n-1922 -1899 -1926 167 0\n-1927 1855 0\n933 211 1927 1931 0\n1500 963 1921 1937 0\n-1943 -255 0\n1924 1896 1943 1944 0\n-1937 -1931 -1944 79 0\n-1945 24 0\n870 43 1945 1949 0\n-1950 -1953 0\n-1955 -1956 0\n-1955 -18 0\n-1955 -34 0\n-1955 -1958 0\n-1959 -1946 0\n-1959 -1855 0\n-1959 -1947 0\n1950 1955 1959 1960 0\n-1967 1968 0\n-1967 284 0\n-1970 18 0\n1488 95 1970 1971 0\n-1972 -1968 0\n-1972 -284 0\n-1973 290 0\n1494 102 1973 1977 0\n-1949 -1960 -1977 920 0\n-1978 268 0\n1500 923 1978 1979 0\n-1980 297 0\n927 123 1980 1984 0\n-1971 -1960 -1984 920 0\n-1979 -1960 -1984 79 0\n-1979 -1960 -1984 926 1967 0\n-1986 -290 0\n-1986 -1884 0\n995 308 1854 1989 0\n-1990 -314 0\n-1990 -1902 0\n-1993 -34 0\n1990 1993 1868 1997 0\n-1998 1910 0\n-2002 1994 0\n1546 345 2002 2003 0\n-2009 1862 0\n1557 1048 2009 2010 0\n1052 368 1890 2011 0\n-2003 -1997 -2011 1045 0\n-2012 -332 0\n-2012 -1910 0\n-2013 -355 0\n2012 2013 1897 2014 0\n-2010 -1989 -2014 336 0\n-2016 -384 0\n-2019 -387 0\n2016 2019 1868 2023 0\n-2024 1910 0\n-2024 401 0\n-2028 1994 0\n1580 413 2028 2029 0\n-2035 2018 0\n1591 1105 2035 2036 0\n1109 436 1890 2037 0\n-2029 -2023 -2037 1102 0\n-2038 -401 0\n-2039 -423 0\n2038 2039 1897 2040 0\n-2036 -2029 -2040 98 0\n1058 308 1945 2049 0\n-2050 -1953 0\n-2050 -482 0\n-2050 -1902 0\n-2053 -1994 0\n-2053 -1956 0\n2050 2053 1959 2057 0\n-2058 490 0\n1607 1074 2058 2061 0\n-2049 -2057 -2061 336 0\n-2049 -2057 -2061 82 1967 0\n-2062 485 0\n1614 345 2062 2063 0\n-2063 -2057 -2061 98 0\n-2063 -2049 -2061 1972 0\n-2063 -2049 -2061 348 82 0\n-2064 497 0\n1619 350 2064 2068 0\n-2049 -2057 -2068 1102 0\n-2069 1953 0\n-2069 2052 0\n-2069 482 0\n1625 1105 2069 2070 0\n-2070 -2057 -2068 1108 1967 0\n1109 368 1980 2071 0\n-2063 -2057 -2071 1102 0\n-2072 -490 0\n-2072 -1910 0\n-2075 2076 0\n-2075 1855 0\n1175 513 2075 2079 0\n-2080 -517 0\n1990 1865 2080 2081 0\n1656 1187 1998 2082 0\n-2079 -2081 -2082 79 0\n1668 541 1880 2083 0\n1674 545 1883 2084 0\n-2079 -2081 -2084 1045 0\n1680 1203 2009 2085 0\n-2086 1891 0\n1205 554 2086 2090 0\n-2085 -2081 -2090 1051 1877 0\n-2091 -556 0\n2012 1896 2091 2092 0\n-2083 -2079 -2092 1045 0\n1209 566 2075 2093 0\n2016 1904 2080 2094 0\n1701 1221 2024 2095 0\n-2093 -2094 -2095 167 0\n1708 585 1914 2096 0\n-2096 -2094 -2095 543 0\n1713 588 1916 2097 0\n-2093 -2094 -2097 1102 0\n1719 1237 2035 2098 0\n1239 597 2086 2099 0\n-2096 -2094 -2099 179 1877 0\n2038 1925 2091 2100 0\n-2096 -2093 -2100 1102 0\n-2098 -2096 -2100 543 0\n-2101 1928 0\n-2101 2076 0\n1243 605 2101 2105 0\n-2106 -610 0\n2016 1865 2106 2107 0\n1741 1255 2024 2108 0\n-2105 -2107 -2108 79 0\n1752 632 1880 2109 0\n1756 636 1883 2110 0\n-2105 -2107 -2110 1102 0\n1762 1271 2035 2111 0\n-2117 -647 0\n2038 1896 2117 2118 0\n-2109 -2105 -2118 1102 0\n-2111 -2105 -2118 79 0\n-2119 1946 0\n-2119 654 0\n1209 513 2119 2123 0\n-2124 -654 0\n-2124 -2076 0\n2050 1955 2124 2125 0\n1741 1221 2058 2126 0\n-2123 -2125 -2126 79 0\n-2123 -2125 -2126 534 1967 0\n1752 541 1970 2127 0\n-2127 -2125 -2126 543 0\n-2127 -2125 -2126 99 1967 0\n-2127 -2123 -2126 1972 0\n-2127 -2123 -2126 99 534 0\n1756 545 1973 2128 0\n-2123 -2125 -2128 1102 0\n-2123 -2125 -2128 534 1967 0\n1762 1237 2069 2129 0\n-2129 -2125 -2128 543 0\n-2129 -2123 -2128 1108 534 0\n-2130 665 0\n1239 554 2130 2134 0\n-2127 -2125 -2134 1102 0\n-2129 -2125 -2134 79 0\n-2135 -665 0\n-2135 -2087 0\n2072 1986 2135 2136 0\n-2127 -2123 -2136 1102 0\n-2129 -2123 -2136 79 0\n-2129 -2123 -2136 1108 534 0\n10 1648 -1643 0\n10 1958 -1953 0\n-1 -15 11 0\n-1 -2 375 0\n-1 -32 1426 0\n-1 -16 564 0\n-1 -1646 1643 0\n-1 -33 443 0\n-1 -17 12 0\n-1 -34 1902 0\n-1 -35 719 0\n-1 -18 482 0\n-1 -1956 1953 0\n952 30 -375 0\n952 817 -384 0\n462 22 -375 0\n462 317 -384 0\n-462 -1994 1902 0\n1029 1007 -384 0\n583 31 -375 0\n-583 -567 564 0\n411 378 -375 0\n11 1947 -1953 0\n-375 -23 12 0\n-375 -3 384 0\n-375 -1855 1902 0\n-375 -1946 1953 0\n-375 -763 770 0\n564 517 -384 0\n564 654 -482 0\n-1643 -1652 12 0\n1643 1650 -384 0\n-1643 -1775 482 0\n603 610 -384 0\n15 1947 -1956 0\n-2 -23 17 0\n-2 -3 54 0\n-2 -1855 34 0\n-2 -672 35 0\n-2 -24 18 0\n-2 -1946 1956 0\n32 1381 -54 0\n32 1793 -35 0\n-32 -1513 18 0\n-16 -519 17 0\n16 519 -17 0\n16 517 -54 0\n-16 -2076 34 0\n16 2076 -34 0\n-16 -654 18 0\n16 654 -18 0\n1646 1650 -54 0\n-33 -217 17 0\n-33 -1928 34 0\n606 610 -54 0\n-13 -2 19 0\n13 16 -1211 0\n13 1646 -1694 0\n13 17 -2966 0\n-13 -54 25 0\n13 34 -2018 0\n13 1956 -2052 0\n-1616 -317 25 0\n1616 1994 -2018 0\n-1710 -147 2966 0\n-1582 -387 25 0\n19 23 -2966 0\n-19 -3 25 0\n19 1855 -2018 0\n19 24 -1152 0\n19 1946 -2052 0\n-1211 -517 25 0\n1211 2076 -2018 0\n-1694 -1652 2966 0\n-1694 -1650 25 0\n-1245 -610 25 0\n630 26 -143 0\n-630 -684 680 0\n-14 -2 20 0\n14 16 -511 0\n14 18 -269 0\n-343 -22 20 0\n-343 -317 143 0\n343 317 -143 0\n-174 -146 143 0\n20 23 -383 0\n-20 -3 143 0\n20 672 -680 0\n20 24 -269 0\n-511 -517 143 0\n511 517 -143 0\n21 23 -2285 0\n-21 -3 26 0\n-515 -519 2285 0\n-515 -517 26 0\n22 23 -318 0\n-22 -3 317 0\n22 1855 -1994 0\n22 24 -485 0\n-238 -2 28 0\n238 34 -1863 0\n-28 -3 142 0\n28 24 -268 0\n-539 -2 29 0\n539 16 -510 0\n29 23 -1004 0\n-29 -3 314 0\n29 1855 -1862 0\n-510 -519 1004 0\n30 23 -818 0\n-30 -3 817 0\n30 24 -974 0\n-1179 -519 818 0\n-1179 -517 817 0\n31 23 -147 0\n-31 -3 146 0\n-567 -519 147 0\n538 26 -50 0\n-92 -2 40 0\n306 27 -50 0\n-40 -3 50 0\n-93 -54 51 0\n-41 -3 51 0\n-60 -107 74 0\n-67 -125 74 0\n-103 -125 107 0\n103 125 -107 0\n-103 -297 290 0\n103 297 -290 0\n-1408 -1524 290 0\n-546 -556 107 0\n546 556 -107 0\n546 2087 -1884 0\n-546 -665 290 0\n546 665 -290 0\n1676 1686 -107 0\n637 647 -107 0\n-222 -107 162 0\n-824 -853 162 0\n-157 -125 162 0\n-223 -103 158 0\n223 103 -158 0\n-223 -546 530 0\n223 546 -530 0\n223 245 -229 0\n-223 -107 163 0\n223 107 -163 0\n-223 -290 279 0\n223 290 -279 0\n-324 -351 158 0\n324 351 -158 0\n-324 -355 163 0\n324 355 -163 0\n-153 -182 158 0\n-153 -186 163 0\n-392 -423 163 0\n-158 -125 163 0\n158 125 -163 0\n-158 -297 279 0\n158 297 -279 0\n-530 -556 163 0\n-182 -125 186 0\n182 125 -186 0\n589 556 -186 0\n524 103 -328 0\n-524 -546 529 0\n-524 -107 332 0\n524 107 -332 0\n-323 -355 332 0\n-328 -125 332 0\n328 125 -332 0\n-529 -556 332 0\n-351 -125 355 0\n351 125 -355 0\n-351 -297 497 0\n379 27 -387 0\n-378 -3 387 0\n-617 -103 397 0\n617 103 -397 0\n-617 -1408 1438 0\n617 1408 -1438 0\n-617 -546 577 0\n617 546 -577 0\n-617 -107 401 0\n617 107 -401 0\n-617 -1884 1910 0\n617 1884 -1910 0\n-617 -290 490 0\n617 290 -490 0\n617 791 -780 0\n-943 -849 397 0\n943 849 -397 0\n-943 -853 401 0\n943 853 -401 0\n-452 -351 397 0\n452 351 -397 0\n-452 -355 401 0\n452 355 -401 0\n-452 -497 490 0\n452 497 -490 0\n1013 1037 -397 0\n1013 1041 -401 0\n573 182 -397 0\n573 186 -401 0\n393 423 -401 0\n-397 -125 401 0\n397 125 -401 0\n-397 -1891 1910 0\n-397 -297 490 0\n397 297 -490 0\n397 798 -780 0\n-1438 -1524 490 0\n-577 -556 401 0\n577 556 -401 0\n577 2087 -1910 0\n-577 -665 490 0\n577 665 -490 0\n-1661 -1686 401 0\n1661 1686 -401 0\n456 255 -401 0\n622 647 -401 0\n-419 -125 423 0\n-849 -125 853 0\n849 125 -853 0\n-1198 -556 853 0\n875 27 -882 0\n-999 -3 1007 0\n-1037 -125 1041 0\n" "1385 -1946 2125 2124 0 1 2 1160 1197 1183 995 1054 1132 0\n1386 2010 2009 29 0 2 605 1260 1030 814 0\n1387 -95 0 1 3 33 34 17 1249 11 1159 22 4 7 0\n1388 2135 -617 2136 2097 588 0 910 1104 977 1020 1342 1153 1080 0\n1389 2134 -577 617 2130 0 706 1339 1148 327 0\n1390 -617 2135 -290 2136 0 1019 1344 1153 1079 0\n1391 459 158 -103 400 0 229 1297 230 227 0\n1392 459 477 -158 -107 163 0 176 247 1313 1302 89 227 252 230 251 228 1301 0\n1393 459 471 158 354 400 0 229 230 225 236 1306 241 240 0\n1394 2135 2136 -1910 617 0 1080 1343 1153 1020 0\n1395 -556 -530 670 302 0 453 1317 455 293 0\n1396 106 546 543 -615 634 642 641 -663 658 635 289 0 2 3 319 406 1193 436 407 93 439 412 428 411 259 202 0\n1397 -617 2134 2130 -546 0 327 1338 1148 706 0\n1398 -662 -659 -657 -663 0 439 437 316 195 311 206 442 0\n1399 2135 2136 -1884 -617 0 1020 1342 1153 1080 0\n1400 817 1195 0 1 2 3 527 1267 1160 673 1170 674 671 0\n1401 853 1197 -401 1201 0 531 1350 681 678 0\n1402 1174 1044 -401 -125 0 113 652 654 653 598 1358 1384 595 596 600 0\n1403 242 23 -9 -478 0 1 2 16 18 1242 1252 1160 1235 243 233 1172 203 138 242 232 244 234 257 0\n1404 625 -556 616 670 302 0 1395 453 394 455 395 293 176 0\n1405 663 16 14 18 0 409 1237 1236 281 366 438 0\n1406 -14 0 2 10 1235 5 16 0\n1407 634 242 22 669 16 -125 -625 -107 -663 543 286 0 1 2 3 314 399 111 233 398 1160 79 1193 431 1181 1172 28 121 1203 459 168 232 390 455 224 391 293 402 176 1302 1313 400 227 229 35 36 230 22 13 1165 235 8 234 4 138 19 1252 0\n1408 23 242 -9 -107 -125 0 1 2 3 90 162 18 1403 1160 79 1193 233 1252 256 1181 1172 121 138 215 168 232 234 176 1302 1313 224 235 227 229 230 0\n1409 98 1034 1074 85 1124 -1123 1158 1077 1131 1127 -1163 0 1 2 3 641 629 1160 94 645 634 1181 636 638 637 591 1383 633 632 0\n1410 471 -452 397 401 0 238 1351 1353 240 147 241 0\n1411 -404 98 405 -390 27 413 0 1 2 3 26 180 186 1160 163 167 164 1332 184 1333 185 1178 182 0\n1412 -488 -493 -495 -479 0 268 274 131 98 141 96 273 0\n1413 387 415 413 0 1 2 3 184 1333 1160 185 1178 182 0\n1414 146 586 0 1 2 3 59 1272 1160 353 1176 354 351 0\n1415 -2075 2125 -16 0 1 2 1081 1082 1160 1131 1204 1182 997 1056 1132 0\n1416 423 426 -401 418 0 192 1361 194 189 0\n1417 1591 -2040 98 1855 19 22 0 1 2 1254 1225 622 183 1160 1043 1045 1172 1046 827 1052 1044 0\n1418 1591 98 2057 -2040 1616 19 22 0 1 2 1417 622 183 1160 1000 1182 1172 1056 827 1059 1057 1043 1220 1044 1045 1052 1046 0\n1419 423 426 -125 -401 0 1416 1378 190 0\n1420 -490 303 617 506 0 294 1345 298 297 0\n1421 365 50 363 0 2 3 155 1277 156 1275 153 0\n1422 74 335 -107 327 0 128 1280 130 125 0\n1423 -715 537 98 680 363 -630 0 1387 1406 464 1234 323 465 462 471 463 0\n1424 -680 777 20 0 2 481 1244 485 1195 486 483 0\n1425 74 335 -107 -125 0 1422 1281 126 0\n1426 98 26 -107 616 396 506 20 102 -125 -163 345 242 -502 350 -796 0 1 2 3 1387 1406 293 154 243 468 113 469 398 1160 29 79 94 1193 242 298 1181 121 295 296 297 168 276 147 1329 1309 501 224 240 144 236 149 279 241 283 245 244 202 120 259 1233 122 263 157 261 262 1421 137 1240 494 1274 135 495 313 139 140 1425 467 470 1423 1424 496 506 490 502 489 404 1305 0\n1427 98 242 -107 345 -163 -125 26 680 363 473 488 506 0 1 2 3 1406 293 113 469 468 1160 29 79 94 1193 242 298 1181 121 296 168 147 1329 1309 224 145 240 144 236 149 241 245 244 202 120 259 1233 122 263 157 261 1421 137 1240 1274 135 313 139 1423 140 470 1425 467 0\n1428 -125 163 493 -107 0 266 1313 1302 174 227 267 0\n1429 -488 -495 -503 -502 0 288 287 131 195 141 206 291 0\n1430 1053 -1010 1045 124 296 -397 1031 -1163 1102 0 1 2 3 609 624 649 613 1160 94 650 614 1181 636 638 637 591 1175 592 588 0\n1431 -490 397 617 506 0 1366 1420 112 0\n1432 471 -476 125 -158 0 249 250 1307 239 1330 236 241 147 0\n1433 98 471 397 125 -1163 -1123 1131 1034 85 0 619 628 1363 620 640 1410 1409 627 0\n1434 471 351 -397 125 0 240 1330 1352 147 238 241 0\n1435 -317 1053 124 -437 -397 1031 296 -1163 85 431 488 0 1 2 3 170 261 578 1160 29 94 263 1181 259 168 577 202 1239 171 580 200 204 214 207 602 621 1430 0\n1436 242 -465 163 -495 124 -107 195 473 296 -295 -503 -103 -502 0 1 2 3 1406 290 176 41 73 1160 29 79 94 1193 242 99 1181 50 93 121 32 168 224 235 1391 72 1392 108 74 253 195 206 255 291 244 142 202 30 57 49 109 51 95 75 92 70 1278 71 68 0\n1437 242 163 125 -107 464 -103 473 -295 1031 460 -495 -502 -1163 195 431 -397 0 1 2 3 1406 209 42 107 159 1160 79 94 1193 242 286 1181 121 1429 290 1436 168 99 234 224 32 137 261 263 259 202 244 245 1434 211 611 212 1435 0\n1438 242 -465 125 85 -158 -474 0 1 2 3 247 89 1160 79 1193 1181 121 168 224 245 1432 252 253 255 195 206 0\n1439 -149 -80 -300 -295 -201 195 0 2 3 30 57 75 94 1193 109 93 95 92 70 1278 71 68 0\n1440 98 106 -158 -220 242 -295 103 289 0 2 3 1406 39 83 1298 94 1193 85 82 93 84 102 88 105 95 92 70 1279 87 86 0\n1441 459 106 98 289 400 158 473 -295 242 354 0 1 2 3 1406 229 1391 1393 1160 79 94 1193 85 242 230 39 83 1181 28 93 121 227 168 82 224 84 102 245 105 244 95 202 92 49 70 1279 80 86 88 87 0\n1442 588 185 -158 242 543 103 98 -295 106 289 594 0 1 2 3 1406 1440 1298 1160 79 309 1193 365 357 1181 28 50 362 168 80 342 49 369 202 368 0\n1443 107 -149 -495 -295 -103 -223 434 195 -502 0 41 73 159 1297 1282 72 208 42 107 74 286 108 1439 291 142 0\n1444 588 543 103 106 506 289 -223 594 98 473 -295 242 0 1 2 3 1406 82 237 357 39 83 1160 79 94 309 1193 85 242 365 102 84 1181 28 50 93 121 105 168 95 342 224 92 70 1279 86 87 88 80 49 202 244 368 245 369 362 65 1283 1302 113 293 298 296 147 1329 241 240 0\n1445 98 223 -9 102 -163 158 350 242 0 1 2 1406 392 1303 16 18 20 174 1314 1160 242 409 201 136 1172 1245 1255 1408 232 281 504 270 19 1180 1192 282 505 272 8 13 302 4 1426 22 0\n1446 471 354 -397 351 0 240 1352 241 238 0\n1447 -2057 348 490 -495 368 -502 -2063 -397 0 209 624 1365 106 1014 286 1077 291 1078 207 621 0\n1448 -2057 -2068 -2070 -2049 1967 0 1071 1076 621 623 0\n1449 2040 426 -125 -401 0 1049 1419 972 1050 1051 0\n1450 588 242 103 506 107 -223 594 98 473 -295 543 0 40 101 1444 0\n1451 -351 242 -201 195 -397 -495 -502 -503 473 -158 125 -300 464 460 1031 -1163 -295 431 488 0 1 2 3 1406 211 250 611 290 208 247 42 89 107 1160 29 79 1193 242 212 99 252 1181 50 121 32 168 1435 224 137 234 253 1438 195 244 206 202 291 49 142 51 1439 0\n1452 98 242 -397 123 125 200 20 -502 -295 464 460 1031 -1163 -495 488 368 -158 0 1 2 3 1406 42 107 69 154 201 243 72 208 117 1160 29 79 1193 242 286 108 74 1181 50 121 1451 168 145 1330 1434 1307 224 147 245 144 244 149 202 203 49 120 1242 51 122 19 1180 1192 1439 157 8 13 142 1421 4 291 23 206 26 1276 150 115 151 118 0\n1453 98 242 -9 -158 -397 466 488 -103 0 1 2 3 1387 1406 209 41 73 159 16 18 20 398 117 1160 79 94 1193 85 242 409 69 154 201 243 136 233 589 1172 91 1245 1255 163 1181 121 232 630 258 103 281 504 270 642 168 104 282 505 272 644 224 1452 302 113 1282 1313 1408 293 19 1180 1192 298 8 13 295 296 297 4 276 147 1329 1284 22 145 1446 509 1427 279 245 510 1424 284 244 98 202 493 259 513 263 206 262 195 494 511 495 0\n1454 503 500 -158 125 0 107 208 286 158 145 1307 1330 236 278 279 0\n1455 503 500 506 -158 0 1454 113 1313 293 298 295 296 276 1329 1309 145 236 279 0\n1456 -496 303 493 396 506 0 276 277 295 298 292 264 1304 267 227 0\n1457 -466 303 493 396 506 0 236 237 225 267 264 292 1305 298 297 0\n1458 500 -125 493 396 506 0 113 1456 1457 279 145 146 1329 1282 296 1428 298 293 0\n1459 -488 98 -495 -479 -502 0 1429 1412 283 302 1455 174 1458 1314 266 267 225 236 1306 1308 145 278 279 0\n1460 459 354 125 158 473 -295 242 98 0 1314 176 1391 1283 40 101 1441 0\n1461 98 242 -158 -220 103 -295 125 0 1283 40 101 1440 0\n1462 98 242 464 460 -295 -502 125 466 351 -495 20 488 0 1 2 3 1406 145 240 1330 42 107 69 154 243 117 1160 29 79 94 1193 242 147 1181 28 50 121 241 168 224 245 244 202 203 49 120 259 1242 80 51 122 263 19 1180 1192 261 8 13 137 4 234 23 235 26 1460 72 208 1307 1461 144 41 73 159 149 108 74 286 157 1439 1421 142 1276 291 115 206 118 150 151 0\n1463 -477 98 85 1077 -1163 1124 473 1131 -317 1074 1127 1158 488 0 1 2 3 1406 261 578 1160 79 94 1193 242 263 1181 121 259 168 618 202 224 626 244 1409 254 593 131 0\n1464 98 242 -158 -9 125 -103 466 0 1 2 3 1406 41 73 159 72 208 247 42 89 107 16 18 20 117 1160 29 79 1193 85 242 108 74 286 69 201 243 136 233 589 1172 1255 91 1245 163 1181 50 121 232 630 270 642 258 103 281 168 272 644 104 282 224 1459 1452 1462 290 619 628 1363 250 1351 99 620 640 252 627 32 1463 137 234 1438 253 244 195 202 206 49 291 51 142 1439 0\n1465 242 98 -9 125 -158 466 0 1 2 3 1406 208 247 1464 42 89 107 16 18 20 117 1160 79 1193 85 242 1283 69 201 243 136 233 589 1172 1255 91 1245 163 1181 28 121 40 101 232 630 270 642 258 103 281 168 618 272 644 104 282 224 1459 1440 1462 80 158 211 250 611 49 286 212 252 202 290 244 99 254 245 32 131 1438 593 234 137 578 1435 626 1433 0\n1466 242 98 125 -9 466 0 1 2 3 1406 42 107 1465 16 18 20 117 1160 29 79 94 1193 85 242 174 229 1314 69 201 243 136 183 233 589 1172 1255 91 1245 163 1181 121 176 266 232 630 270 642 258 103 281 168 618 272 644 104 282 224 1459 1462 211 611 1306 173 225 178 267 230 274 235 99 234 32 137 138 170 261 578 1252 171 263 626 19 1180 1192 259 8 13 202 4 244 23 245 1411 179 593 1433 209 1435 212 0\n1467 -2057 -2070 351 1619 -2049 -397 -479 -495 -125 506 350 471 0 1352 1446 113 147 148 296 298 293 294 1428 1355 274 1069 98 1070 1004 1448 0\n1468 -2057 -351 348 506 -502 -2063 -397 -495 -125 0 158 1329 1447 113 296 294 298 0\n1469 -317 -7 -397 -125 -433 -495 471 -502 -479 -2049 98 22 -2063 0 1 2 3 21 23 302 44 1362 1459 183 170 261 1160 29 94 1224 1219 26 216 263 163 1181 622 836 260 168 1074 171 1075 205 1419 1449 217 218 220 1413 1222 1332 828 164 1418 167 219 179 141 1468 145 1352 1467 834 0\n1470 7 -23 0 1 2 19 1192 13 1165 4 8 0\n1471 23 242 -397 -9 -125 471 0 90 1362 1403 1408 216 256 148 161 1446 1329 0\n1472 -317 98 -397 -125 -495 -7 431 471 -479 -2049 -502 22 -2063 0 3 261 1459 1469 94 263 259 202 1239 204 200 0\n1473 242 -125 -397 -9 -474 98 0 1 2 3 1406 90 1362 16 18 20 833 117 1160 79 1193 242 216 201 136 233 91 992 1245 1255 163 617 1181 1172 121 258 1053 281 270 1064 168 232 282 272 1065 224 245 1471 1470 1472 137 234 257 256 161 147 1329 1446 0\n1474 335 -355 -125 506 0 296 113 298 293 129 1313 1308 127 124 130 0\n1475 459 242 -397 354 473 -295 -504 98 -125 0 293 294 1365 176 1313 229 1391 230 1285 227 100 1302 1441 40 0\n1476 459 289 163 354 158 473 98 242 -295 0 176 229 1441 230 40 227 1302 0\n1477 98 242 -220 -9 680 102 244 158 -125 289 26 350 354 459 0 1 2 3 1406 16 18 20 117 1160 94 1193 85 242 69 154 201 243 136 1172 91 1245 1255 163 93 232 258 103 281 270 104 282 272 1476 302 1459 1445 1427 82 40 102 84 105 88 95 92 70 1279 87 86 0\n1478 98 -125 -397 -9 242 103 0 1 2 3 1406 39 83 146 1473 1335 113 16 18 20 117 1160 29 79 94 1193 85 242 409 405 69 154 201 243 136 233 1172 91 1245 1255 163 1181 28 121 244 232 258 103 281 504 270 168 202 203 104 282 505 272 224 49 120 259 1242 302 1459 80 122 263 1470 261 22 137 1240 234 135 235 139 140 1474 147 1475 298 297 100 501 502 506 1424 1477 1440 1313 40 1427 0\n1479 242 98 -9 -397 466 0 1 2 3 1387 1406 1466 16 18 20 398 117 1160 79 94 1193 242 113 1473 1478 154 201 243 136 233 1172 91 1245 1255 163 1181 121 1282 244 232 258 281 270 168 1408 202 282 272 224 1470 259 302 1459 22 263 1453 261 262 174 1297 137 494 392 234 495 235 1391 176 293 1427 298 1424 297 496 1305 490 489 0\n1480 223 783 396 290 0 392 490 1305 489 0\n1481 -777 434 784 396 290 98 -788 -796 0 496 506 501 513 1480 404 502 39 41 1297 1284 208 509 510 0\n1482 242 98 -9 466 -163 0 1 2 3 1387 1406 293 1466 1479 16 18 20 398 117 1160 29 79 94 1193 85 242 409 113 175 69 154 201 243 136 233 1172 91 1245 1255 163 1181 28 121 232 258 103 281 504 270 168 104 282 505 272 224 302 1459 298 295 296 297 276 147 1329 1309 100 145 240 144 279 241 149 284 245 98 244 493 202 203 49 120 259 1242 80 122 263 1470 157 261 262 22 23 1421 137 494 26 1276 234 495 115 235 118 151 150 206 1481 1424 1427 40 1282 1440 39 83 1477 0\n1483 98 -125 158 466 107 400 -479 489 22 -495 506 -1163 397 -2063 431 242 473 488 -295 0 1 2 3 1406 40 101 148 113 183 233 175 619 628 1441 1160 29 79 94 1193 242 1181 1172 121 168 618 232 630 224 235 234 137 138 170 261 578 1252 171 263 626 1470 259 21 23 202 1239 1224 1219 244 200 245 204 241 205 240 1329 1351 1306 296 226 627 831 173 298 267 178 294 274 1411 186 639 1060 99 179 1413 1061 32 593 1222 1066 1409 828 620 1418 1449 0\n1484 -351 98 -125 22 400 426 -1163 85 -1123 -2063 25 -390 27 1616 506 397 158 0 1 2 3 1329 1351 1306 113 183 1224 175 619 628 1160 296 627 831 173 1172 298 178 630 294 1411 186 639 1060 179 1413 1061 593 1222 1066 1409 828 620 1418 1449 0\n1485 1034 98 397 85 401 -1123 471 1131 -1163 0 620 640 1410 619 628 627 1409 0\n1486 242 98 -9 466 0 1 2 3 1406 1466 1479 16 18 20 1482 833 117 1160 29 79 94 1193 85 242 113 175 619 69 201 243 136 183 233 589 91 992 1245 1255 176 266 1313 163 617 1181 1172 121 258 1053 103 281 270 642 1064 229 168 618 232 630 104 282 272 644 1065 224 302 1459 1483 1408 1302 1428 1470 227 274 21 23 230 98 99 1224 235 1004 32 622 234 137 170 261 578 1219 171 263 626 836 259 260 202 1239 1074 244 200 1075 245 204 205 1484 145 240 241 147 296 1308 298 173 294 178 1060 1411 186 179 1413 593 1222 1485 828 1449 1418 1066 1448 1061 831 834 1355 1070 1069 0\n1487 -2040 98 22 242 1607 -2063 397 455 451 25 391 396 506 505 -401 0 1 2 3 619 1363 183 233 1224 1160 29 79 1193 113 1181 1172 121 298 168 232 293 294 224 176 1060 230 178 1061 235 1066 234 137 170 1219 171 1418 186 828 1413 1222 0\n1488 98 -9 242 -125 -397 0 1 2 3 1406 1479 1473 1362 16 18 20 117 1160 29 94 1193 242 238 201 243 136 91 1245 1255 163 1172 121 1354 244 258 281 270 232 202 282 272 120 259 302 1459 122 1474 263 140 261 137 1240 139 135 0\n1489 -2040 98 -9 -401 25 158 242 0 1 2 3 1406 174 229 16 18 20 1486 833 117 1160 79 1193 242 201 136 233 589 91 1245 1255 236 238 163 1181 1172 121 258 281 270 642 1064 173 225 831 1354 168 232 630 282 272 644 1065 296 224 302 1459 1487 1488 209 1352 42 107 1314 158 211 611 212 286 176 290 230 99 235 32 234 1435 137 0\n1490 98 242 464 123 125 200 20 -502 -295 460 1031 -1163 -495 488 -401 -158 368 0 1363 1452 0\n1491 242 98 -9 -401 -2040 25 0 1 2 1406 1489 16 18 20 1486 117 1160 85 242 69 201 136 233 589 91 1245 1255 236 237 238 163 1172 258 103 281 270 642 1307 1298 1354 232 630 104 282 272 644 158 41 73 296 302 1459 1490 113 1313 298 293 0\n1492 324 -125 -158 506 0 113 1313 293 1309 298 296 0\n1493 -466 98 -125 464 242 401 460 27 1131 -1163 -479 -495 506 413 0 1 2 3 113 177 620 640 1362 236 238 1160 29 79 1193 175 619 628 173 225 1492 627 1181 121 1457 178 229 168 618 274 230 224 99 235 32 234 137 170 578 171 626 1411 1409 179 593 0\n1494 98 27 460 488 451 391 1031 1131 242 401 413 158 125 -495 464 473 431 -1163 -479 0 1 2 3 1406 174 229 177 42 107 1314 1160 29 79 94 1193 242 178 230 266 1181 121 267 168 618 274 224 99 235 32 234 137 170 261 578 171 263 626 1411 259 179 202 593 244 245 1485 1434 209 211 611 212 1435 0\n1495 -466 98 27 242 -495 464 401 460 -1163 1131 20 1031 413 -295 -479 -502 0 1 2 3 1406 620 640 1459 302 69 201 243 236 237 238 1160 29 79 1193 242 1493 173 225 627 1181 50 121 42 89 107 1494 168 72 208 247 1307 1298 224 158 250 41 73 286 252 108 1452 74 290 619 628 99 32 1463 137 234 253 1438 195 244 206 202 291 49 142 51 1439 0\n1496 2040 505 464 98 242 -401 460 506 431 -125 488 324 0 1 2 3 113 1492 298 1449 225 1160 29 79 94 1193 229 293 1181 121 176 168 230 224 235 234 137 170 261 171 263 205 259 202 1239 204 200 0\n1497 459 451 125 158 0 229 230 1314 176 0\n1498 98 242 -9 -7 0 1 2 3 1406 21 23 16 18 20 1486 117 1160 79 1193 85 242 69 201 136 183 233 589 1172 91 1245 1255 236 237 238 163 1181 121 232 630 258 103 281 270 642 225 168 104 282 272 644 224 1459 302 1495 1491 1354 296 1496 42 107 1330 1363 158 211 611 209 286 212 290 99 32 1435 137 234 235 1497 1298 41 73 1490 0\n1499 324 -465 -158 -502 -495 242 506 -474 223 0 208 1492 1298 1438 107 159 32 286 99 290 0\n1500 -83 -9 0 1 2 3 1406 37 81 16 18 20 1486 1160 79 1193 242 1498 201 243 136 233 1172 1245 1255 236 237 1181 121 1470 232 281 270 225 168 1252 1242 282 272 224 138 203 302 234 244 235 1499 229 1497 230 1408 176 1303 0\n1501 459 324 303 506 455 0 225 230 176 293 1309 298 296 0\n1502 520 -143 517 0 2 306 1247 305 303 308 0\n1503 -617 668 -546 664 0 327 1338 446 373 0\n1504 -1783 -2128 -2129 534 1108 283 -1784 0 1 2 3 942 1146 305 1160 1193 697 1181 93 1129 636 932 1128 931 0\n1505 -1946 1960 0 1 2 999 1197 995 1169 1002 994 0\n1506 1381 1537 0 1 2 3 759 1193 1198 795 1161 796 793 0\n1507 1689 1791 -401 -107 0 111 652 952 950 888 1292 1375 885 884 889 0\n1508 1756 1675 1645 1045 106 1674 -1655 -1778 289 1102 0 1 2 3 939 879 1160 1193 940 880 1181 93 636 932 930 857 1188 859 852 0\n1509 998 -1010 -401 82 -1163 -125 85 1102 44 261 0 1 2 1160 573 617 576 635 604 655 1402 0\n1510 -617 290 -546 668 0 1503 1290 443 0\n1511 1842 -35 32 0 1 483 1167 1199 752 957 958 0\n1512 610 613 0 1 2 3 388 1160 1193 1181 1211 1190 385 384 389 0\n1513 -1521 -28 920 1517 1512 0 2 3 770 1258 758 1193 780 556 93 786 782 0\n1514 16 2125 -34 0 1 997 1166 1205 1056 1131 1132 0\n1515 -31 -426 44 427 0 1 2 3 165 1272 1160 29 169 163 1181 167 168 197 171 0\n1516 -30 -125 85 -401 261 44 1102 82 -1163 0 1 2 3 575 1267 1160 29 1509 579 1181 580 577 0\n1517 -33 2105 2101 0 1 386 1164 1114 711 0\n1518 1653 1650 0 1 2 3 857 1160 1193 1181 1208 1188 853 852 859 0\n1519 -1946 2057 2050 0 2 999 1197 1059 1058 0\n1520 -617 -1408 1789 290 0 887 1286 1336 945 917 946 0\n1521 -617 -777 427 -788 290 -766 0 511 503 405 501 502 39 41 1284 1334 509 209 510 0\n1522 -1845 -35 1102 777 32 0 1 2 483 1511 758 1160 962 824 956 955 484 1184 486 482 0\n1523 -33 2105 34 0 1517 1210 1112 0\n1524 1789 -1438 617 490 0 917 1368 1337 945 887 946 0\n1525 -28 -1519 1517 79 1512 0 2 3 770 1258 758 1193 780 556 93 784 782 0\n1526 1438 33 31 777 18 29 34 32 1741 20 30 79 1517 16 1512 22 1354 1476 978 0 1 2 771 825 758 1160 783 959 824 1525 24 483 1511 960 956 955 484 1184 486 482 0\n1527 1778 -1779 0 1 2 3 929 930 1193 925 1208 853 1163 928 895 0\n1528 668 556 -107 -401 0 445 1288 1370 327 373 446 0\n1529 1756 -2125 350 545 290 534 -479 -502 -2123 466 0 277 1009 1141 279 1143 284 1004 98 0\n1530 -290 303 -223 506 0 297 1304 298 292 0\n1531 -617 920 466 350 290 -479 534 -502 -1949 -2125 102 545 0 1 2 777 922 1009 1529 1010 305 1160 1011 697 1505 1129 1127 0\n1532 -2125 103 534 466 82 -502 -479 -2049 -1949 350 290 0 1 2 39 320 277 305 1160 279 697 284 285 98 207 1004 547 1531 832 920 1345 1335 1060 619 700 1061 1133 1063 1135 1129 1127 1519 1183 1054 0\n1533 -1946 2057 0 1 2 1197 1519 1169 1054 0\n1534 2105 34 -16 0 1 387 1162 1204 712 1113 1114 0\n1535 1699 1650 0 1 2 3 857 1160 1193 1181 1208 1188 898 895 899 0\n1536 626 -1251 1255 1741 1243 85 1077 2024 79 -2105 1252 0 1 2 3 1117 719 1160 1193 1118 720 1181 964 1038 1116 1115 388 1211 714 713 0\n1537 668 -577 617 401 0 373 1369 1339 445 327 446 0\n1538 668 -546 -223 290 0 327 1299 1290 371 443 446 0\n1539 1778 517 18 0 1 2 3 1160 1193 1181 1203 1185 854 1206 896 926 928 0\n1540 1778 -32 18 0 1 855 1161 1200 897 927 928 0\n1541 -355 -324 303 506 0 296 1308 298 293 0\n1542 -2105 632 96 1880 1102 427 -401 -615 -107 0 1 1049 971 398 921 400 1119 418 1125 1124 1123 416 1293 1377 415 414 417 0\n1543 647 650 -401 -107 0 416 1293 1377 415 414 417 0\n1544 981 162 -107 -125 978 0 1294 1296 552 542 560 0\n1545 -125 853 1201 -401 0 1379 1401 680 0\n1546 570 517 562 0 2 3 306 341 1193 340 1203 0\n1547 598 556 -107 -401 0 329 1370 1288 373 375 376 0\n1548 -1284 -125 -1163 -401 1102 982 44 -1277 82 85 261 0 1 750 1516 721 740 673 0\n1549 1271 34 13 -16 -2118 79 0 1217 1534 1126 923 1045 1122 0\n1550 2134 -546 290 1239 0 327 1290 1148 1147 0\n1551 2126 546 1973 2058 2128 0 319 1141 922 920 1339 1133 699 0\n1552 -2129 -2125 -2123 79 290 2058 1967 534 0 1150 1135 1143 1009 1551 1550 706 699 1338 1133 920 0\n1553 -2129 1211 -16 290 534 79 -2118 1271 1967 2058 13 18 0 1 2 304 387 1162 1549 923 1206 1160 712 997 1166 1128 697 1056 1129 1552 1132 1131 1113 1229 1114 1045 1126 1122 0\n1554 -335 -29 82 85 44 0 2 3 116 1263 117 29 1193 118 119 121 134 122 0\n1555 636 -615 1102 -2105 635 1756 106 427 1883 0 1 2 3 407 1120 1160 1193 408 1121 1181 964 1512 1038 1115 1116 0\n1556 -617 290 -546 1789 0 886 1290 1338 944 916 946 0\n1557 598 1664 332 -401 -107 0 584 1323 1547 863 1328 867 866 0\n1558 1638 -1408 290 -617 0 819 1286 1336 788 829 847 0\n1559 -351 397 2061 2058 0 619 1351 1061 831 0\n1560 -625 143 -125 -16 2058 1102 1967 534 25 2069 18 -401 -107 44 669 82 79 -1163 85 570 261 653 0 1 2 3 1406 659 1162 971 561 652 1049 1224 202 1516 721 1160 1193 409 338 1212 673 697 1181 28 1546 923 740 735 168 390 1228 1246 750 391 705 410 749 396 1144 411 570 1512 419 1232 1543 730 1123 1553 1124 0\n1561 -290 2050 25 -401 1221 79 1955 605 562 143 1243 534 1967 -2123 85 598 670 400 576 490 279 0 1 2 3 1406 110 1304 1344 1049 1224 202 1060 1160 309 1193 409 344 392 920 1341 1212 1181 28 50 348 1133 971 1547 923 168 1135 1404 342 1132 350 1131 1546 1113 390 1228 1246 1114 391 1229 410 396 1045 411 1512 419 1232 1543 730 1123 1122 1124 1126 0\n1562 2134 -577 617 490 0 1372 1389 1147 0\n1563 16 13 -34 2058 290 2069 -2123 1967 534 79 0 1514 1213 1552 923 705 1144 0\n1564 -2129 -2125 1967 490 -2123 534 79 0 1150 1134 1060 1552 1344 920 1562 1133 699 0\n1565 -1237 570 25 0 704 705 338 1228 1546 0\n1566 -1211 570 25 0 1 2 3 1228 1193 1546 1203 338 1162 0\n1567 -617 545 490 662 0 405 1344 436 100 0\n1568 598 -577 597 401 0 373 376 1369 329 0\n1569 -1700 79 1077 1704 -1778 1701 167 1741 1158 0 1 2 3 933 904 1160 1193 934 905 1181 93 1535 636 930 932 0\n1570 598 -577 617 401 0 1568 1339 375 0\n1571 570 517 0 1 2 3 1546 1193 338 1203 1162 0\n1572 -30 658 834 -1279 653 0 1 2 3 658 1267 1160 558 697 1181 735 636 738 736 0\n1573 -31 2080 -2095 167 2075 0 1 2 3 339 1272 1160 974 697 1181 1098 1038 1101 1099 0\n1574 -33 626 1077 1255 85 2024 34 -1251 1741 1252 79 0 1 1164 1523 1536 711 0\n1575 1778 2125 -16 0 1 854 1162 896 928 926 1130 1206 996 1168 1132 1055 0\n1576 -18 2125 16 0 1 996 1168 1207 1055 1130 1132 0\n1577 -488 -125 283 396 -479 506 82 0 269 280 1458 0\n1578 -29 -125 327 82 506 85 44 0 2 3 116 1263 1554 117 29 1193 118 119 1474 121 122 147 1329 152 145 149 143 144 123 1309 130 129 0\n1579 335 471 -125 327 506 0 1474 147 1329 240 241 236 124 1309 130 129 0\n1580 185 158 85 400 -570 534 0 1 2 3 347 1160 309 1193 1181 50 168 342 350 364 348 343 356 1310 362 361 0\n1581 1756 1675 1102 1045 -1655 -1778 1674 289 106 0 1 2 3 939 879 1160 1193 940 880 1181 93 1518 636 930 932 0\n1582 -30 -1281 534 653 658 283 0 1 2 3 658 1267 1160 558 697 1181 735 636 745 736 0\n1583 -506 -495 82 -479 -502 0 301 299 206 195 0\n1584 -617 2097 546 2136 0 910 360 1388 1104 1152 977 1289 0\n1585 -2097 -31 2075 1102 2080 0 1 2 3 339 1272 1160 974 697 1181 1098 1038 1105 1099 0\n1586 -2084 28 16 546 22 102 20 1045 290 30 1102 -617 2105 2080 -1949 920 -766 427 32 1407 0 1 2 3 501 1009 314 405 777 922 319 921 305 1160 1193 502 961 1010 1141 697 964 503 1522 1011 1505 1127 1129 1142 1576 1514 1005 1194 1523 1136 1082 1154 1584 1585 24 656 1263 1083 1022 1090 1085 0\n1587 -44 0 26 27 23 1470 0\n1588 503 493 500 506 -107 0 1455 174 1458 1283 1314 1297 266 227 267 0\n1589 -488 -500 82 -502 -479 0 284 280 98 96 0\n1590 -18 -290 506 20 22 0 1 2 3 1406 14 262 1168 136 201 117 1160 94 242 5 260 163 1172 20 1500 263 232 91 1245 1255 31 258 281 270 282 272 1589 1429 1412 1455 174 1458 1314 266 267 227 1297 1530 1285 112 0\n1591 -290 -223 158 506 0 1297 1530 1285 112 0\n1592 -1842 772 -783 79 -1843 -766 0 1 2 491 960 758 1160 824 956 955 484 1184 486 482 0\n1593 -580 80 85 -2096 -2126 2080 -2127 -2095 -2123 0 1 2 3 38 61 1160 309 1193 1140 1181 50 311 168 1038 316 342 1103 355 1099 1414 974 0\n1594 -290 103 -158 506 0 1285 1298 112 1530 0\n1595 -506 460 345 18 427 0 1 2 271 1196 272 117 1160 91 299 163 258 0\n1596 -506 22 427 0 1 2 136 117 1160 163 1172 232 1595 14 5 20 91 1255 258 270 299 272 0\n1597 -2127 -2125 -2126 -2123 0 1139 1137 1007 316 1003 311 1135 0\n1598 -18 -290 506 22 0 14 1590 5 16 0\n1599 2071 -490 617 506 0 1431 1420 624 1335 112 159 1014 1077 0\n1600 -20 -660 534 658 -661 653 0 2 3 337 1243 305 1193 426 259 93 435 428 38 430 30 0\n1601 2071 -397 617 490 0 624 1335 1365 159 1014 1077 0\n1602 -1633 1789 617 490 -1632 -1782 -1780 -1635 1704 0 639 1524 832 920 825 933 839 936 843 875 98 761 96 840 0\n1603 434 -506 -9 0 1 2 1406 16 20 1500 117 1160 242 201 1245 91 31 163 281 258 301 282 0\n1604 -2119 -2063 617 490 -2127 1102 -2049 -2126 0 1127 1128 832 1060 1533 1130 1078 1385 1601 1137 619 317 1061 31 1062 1068 131 141 0\n1605 -2057 -2061 -2063 1967 -2049 0 1066 1063 37 31 0\n1606 495 22 494 0 1 2 136 272 1160 232 1172 0\n1607 -2119 2125 0 1127 1128 1385 1130 0\n1608 -2119 22 617 1102 541 506 1221 18 0 1 2 1005 1196 1127 920 136 1255 833 921 117 1160 1136 992 1533 1064 617 1053 1065 1078 1599 1060 1604 1133 0\n1609 -18 617 1102 -2057 22 506 0 1 2 14 1598 832 136 833 117 1160 5 1345 617 20 1060 992 1255 1053 1064 1065 1078 1601 619 1061 1067 1605 1007 1003 0\n1610 -2119 22 617 506 1102 0 1 2 1127 1128 1607 136 833 921 1533 1609 1005 1196 1206 1255 314 1064 1608 1136 1065 699 1149 1078 1562 1599 0\n1611 434 555 617 -577 554 -663 658 594 664 -661 0 1 2 3 1406 373 1339 1160 309 1193 365 446 375 1181 50 93 451 376 168 38 342 30 57 448 378 428 368 259 202 0\n1612 1979 28 24 0 2 1256 548 1259 778 1012 1013 0\n1613 189 166 125 158 0 54 1314 55 56 52 53 62 1310 1311 63 64 66 0\n1614 -1960 -654 -490 22 434 617 506 0 1 2 3 1406 1587 294 1345 1420 1431 398 46 305 29 1193 85 242 110 1598 112 113 209 550 1335 50 97 271 1196 1237 1206 106 444 1014 42 330 41 73 159 328 1606 425 103 281 314 1236 1405 1203 1015 286 431 366 427 1611 1373 452 455 459 460 316 317 38 311 31 30 57 458 1017 426 1612 337 45 1258 69 201 47 48 104 282 51 290 58 99 32 67 1613 72 108 74 1439 0\n1615 -2057 -2061 -2063 -2049 0 1067 1605 1007 1003 0\n1616 288 -661 -663 -103 489 664 -479 -495 0 450 274 328 446 372 174 1297 267 227 0\n1617 -139 -2125 125 85 554 2058 -2127 1967 158 658 434 -663 594 -661 664 -149 617 0 330 1611 920 699 1133 1138 1137 38 317 57 31 58 67 1613 0\n1618 166 189 158 163 0 55 54 56 52 53 62 1310 1311 63 64 66 0\n1619 434 158 -149 506 -2126 -479 501 -2125 -139 85 658 -660 -661 653 1967 -125 -2127 0 1406 1138 1137 113 242 38 316 317 57 311 31 58 1600 67 201 1618 282 293 285 298 295 296 276 1329 1309 145 236 279 0\n1620 471 355 -397 -125 0 147 1329 1446 0\n1621 -139 434 -149 85 506 2058 -397 594 658 283 -663 -661 664 158 -479 501 653 1967 -2125 -2127 617 489 0 1 2 3 1406 54 347 1335 393 920 1160 79 309 1193 242 365 328 429 1181 50 93 121 1617 168 113 342 224 1619 1133 699 373 446 451 449 38 428 57 259 58 202 1243 368 243 370 244 246 1620 296 298 293 55 56 53 356 1310 1311 361 64 362 0\n1622 -2057 -1960 617 18 506 22 434 -2125 926 -654 0 1 2 3 1406 1587 97 271 1005 1196 1237 832 1614 136 1255 1606 1206 398 833 921 46 117 1160 29 79 1193 85 242 91 425 992 103 281 265 1060 1064 314 1236 1405 1203 163 617 1181 50 93 121 258 1053 1065 1136 431 366 427 168 1615 224 1061 619 550 1335 1365 41 73 328 106 444 1014 1616 1015 98 99 96 1004 32 1018 1612 45 1258 47 48 51 1621 72 372 108 446 451 449 38 428 259 202 1243 69 243 104 244 1439 246 74 42 113 1620 1492 1541 0\n1623 -2119 22 617 506 0 1 2 3 1406 832 1127 1128 1607 1610 136 833 117 1160 94 242 1505 1533 621 163 617 207 549 1622 1614 14 262 1168 265 1060 5 260 16 20 1500 263 201 91 992 1245 1255 31 258 1053 281 270 1064 282 1606 1065 1429 285 1412 1615 1455 1061 174 619 267 1335 227 1297 0\n1624 -139 -149 158 167 85 125 82 0 67 1314 58 1618 0\n1625 -297 -397 506 505 0 112 1365 298 294 0\n1626 -24 0 2 20 1196 5 14 0\n1627 -18 0 1 2 3 1406 1626 14 262 1168 117 1160 94 242 91 5 260 163 258 16 18 1500 263 201 1245 1255 31 281 270 282 1606 1583 1429 1589 1412 1590 1455 277 174 1458 1314 266 267 225 236 1306 279 145 0\n1628 -488 -495 158 163 82 0 1 2 1406 1626 1627 266 174 117 305 1160 242 91 425 1237 163 258 281 1412 267 225 227 236 1306 1308 404 1297 1302 145 278 320 101 279 436 280 1589 96 282 98 201 16 337 5 426 12 441 1405 0\n1629 -20 -662 0 2 3 1406 1626 1627 16 337 1243 305 1193 425 5 426 259 93 12 1405 1203 1398 427 428 0\n1630 546 106 290 16 1045 102 22 -1655 1517 1883 1407 283 -617 534 427 289 920 545 1102 0 1 2 3 1626 1627 405 726 777 876 922 564 406 679 877 436 25 1160 1193 425 479 779 992 785 1089 743 1581 1629 163 534 1181 28 1203 480 993 1513 1540 168 390 427 1084 391 1582 1555 1586 0\n1631 -29 -358 82 85 0 2 3 1587 116 1263 117 29 1193 118 119 121 152 122 0\n1632 16 480 107 85 29 1102 -1700 1517 283 31 489 576 290 103 506 1045 920 427 -1655 -223 488 0 1 2 3 1406 1626 1627 314 871 1405 40 101 969 501 39 320 766 404 398 921 25 305 1160 94 1193 425 479 779 97 1005 1136 431 935 502 436 163 697 1181 263 93 523 1203 480 503 1629 618 636 261 390 427 1253 715 428 447 439 1538 316 311 397 869 1630 393 717 775 901 920 1623 1335 1339 1341 1345 429 1129 700 718 902 620 640 1042 559 753 1060 433 1133 737 904 38 1597 906 30 57 525 1514 1535 1574 1569 1572 930 1540 932 1526 947 1524 0\n1633 -22 -426 85 82 0 1 2 3 1587 166 1253 1160 29 170 163 1181 167 168 198 171 0\n1634 1778 107 617 290 1102 31 32 30 1517 -1700 283 576 489 22 29 103 506 1045 920 427 -1655 -223 488 85 82 0 1 2 3 1406 1626 1627 717 775 832 920 1623 1335 1341 1345 1527 1539 136 1255 872 101 501 39 320 404 833 921 25 117 305 1160 309 1193 365 479 779 992 97 619 700 620 640 1042 559 753 1060 390 1064 935 502 436 163 617 697 1181 50 93 523 480 1053 1061 1133 1065 503 1629 1129 168 618 636 932 1068 367 342 715 947 142 1524 30 57 903 1134 933 1575 936 1632 1514 874 259 1526 397 202 1574 368 718 378 1570 0\n1635 -595 107 617 -1778 -2063 -1700 82 290 103 0 1 2 3 1626 832 901 920 1345 1335 1341 117 1160 309 1193 992 639 1060 619 620 617 1181 50 1053 1061 168 1068 342 142 30 57 378 1569 1570 902 0\n1636 -617 1417 106 -1655 1517 -1778 1546 290 1045 1102 1549 289 0 1 2 3 1627 876 922 833 1160 760 1193 271 1581 841 1181 121 878 577 636 819 1336 1558 797 816 848 820 838 821 261 806 137 0\n1637 -143 107 576 1102 489 85 359 31 283 -1700 1517 29 290 103 506 1045 920 427 -1655 -223 488 0 1 2 3 1626 120 259 40 101 320 318 404 305 309 1193 425 1632 436 321 28 93 1162 310 338 322 426 1502 437 427 428 0\n1638 658 107 617 1102 82 1517 31 22 -1700 283 576 489 29 290 103 506 1045 920 427 -1655 -223 488 85 -595 0 1 2 1626 1627 717 832 1345 1335 136 1255 833 117 1160 425 992 639 1060 619 700 1064 617 1053 1061 737 1065 1068 1635 142 1540 1634 525 1572 0\n1639 -451 158 -495 1417 82 163 0 1 2 3 1406 1587 1626 1627 225 226 227 347 176 266 1628 921 25 117 1160 79 760 1193 242 365 91 992 97 1237 144 188 236 1306 1308 808 404 1297 1302 163 534 1181 28 50 93 121 258 993 281 145 191 240 811 147 193 278 812 39 320 766 40 65 101 969 168 577 618 636 241 149 194 279 436 224 797 1629 201 243 367 282 1583 285 284 1591 206 207 98 99 150 195 547 602 621 96 32 1515 813 1633 1631 1506 805 1172 781 861 803 862 900 1637 202 368 244 245 81 312 1580 1571 427 1638 1636 1531 1527 1540 1575 932 872 1630 935 1556 947 0\n1640 106 546 -535 -615 635 642 658 -663 289 0 1406 316 401 409 1396 0\n1641 -22 82 85 158 405 163 0 1 2 3 1587 166 1253 176 174 1633 1160 29 170 163 1181 167 168 171 180 178 172 173 187 1312 1306 192 191 194 0\n1642 -2084 -29 1045 2075 2080 0 2 3 656 1263 305 1193 1022 1083 964 1085 1090 0\n1643 -28 167 158 125 85 82 0 2 3 1587 45 1258 46 29 1193 47 48 50 1624 51 0\n1644 -1281 28 107 29 20 32 22 35 16 34 31 658 283 1102 -2107 1756 635 546 289 0 1 2 3 1406 1626 1627 40 969 1236 1405 406 1160 1193 425 410 1120 1181 28 1203 1121 168 390 1523 391 24 1640 1582 311 0\n1645 -617 1102 -495 163 29 -2123 22 20 16 546 658 283 32 28 -2107 -103 777 290 125 -1780 0 1 2 3 1406 1626 1627 872 405 726 922 233 589 1255 69 201 243 1245 314 319 406 679 1334 100 501 564 1009 921 1160 1193 85 242 425 97 1005 935 642 103 281 1136 743 1141 1172 1203 947 104 282 1154 1142 232 630 1084 1520 1584 1514 644 765 1194 961 1082 1522 1585 1644 1437 81 312 1582 24 1523 1121 1120 968 1399 1289 1152 0\n1646 -1762 0 2 3 923 924 1193 9 1212 1216 6 15 21 4 0\n1647 1756 -2129 545 1675 -1784 1108 283 289 1973 534 0 1141 1504 939 0\n1648 2136 -1910 617 577 0 1371 1394 1152 0\n1649 -506 -495 -502 0 1 2 1626 302 117 1160 91 37 163 258 31 1583 0\n1650 -1783 -662 1108 -1780 1720 283 658 -663 434 0 2 3 1646 942 440 1193 941 93 647 428 260 0\n1651 288 -495 -107 -502 506 0 1 2 1626 290 117 1160 91 163 258 284 274 1588 0\n1652 -1783 -662 1108 534 434 -1780 -663 283 658 0 2 1626 1650 442 305 425 915 426 338 0\n1653 -534 16 22 -556 -107 195 431 1031 473 -663 -1163 -401 0 1 2 1406 1627 311 312 111 233 314 453 398 1160 85 242 97 271 1237 316 401 81 431 1172 1606 103 281 459 232 104 282 455 293 1302 392 1404 1407 1363 1283 1437 0\n1654 -80 -149 199 123 200 195 296 124 0 1406 1627 108 74 85 1237 1439 103 104 0\n1655 -297 -397 -103 506 0 1625 1284 297 0\n1656 7 6 -17 0 1 13 1165 4 8 0\n1657 -1953 -4 1960 0 6 7 994 1158 1179 998 1001 1002 0\n1658 -2069 1960 0 3 1072 1073 1505 994 1657 1227 15 1224 21 4 9 11 1218 1191 995 1001 1002 0\n1659 -617 -290 -2123 534 -663 434 1108 2069 302 669 546 0 2 1626 1646 1344 1291 305 425 294 1151 455 1390 458 1156 426 1144 338 704 0\n1660 -617 546 534 -663 -2123 669 302 434 283 1108 2069 -1784 0 2 1626 1646 1659 405 922 319 877 305 425 100 1009 436 1647 442 1144 426 704 338 0\n1661 -1960 -490 434 -663 -482 22 302 617 669 534 506 0 2 1626 294 1614 305 425 455 1186 458 338 426 0\n1662 -2069 434 669 534 -663 -661 -2127 576 -2123 1221 283 302 617 22 506 658 0 2 3 1626 1072 1073 1074 1658 393 920 305 1193 425 1054 260 1661 93 428 265 1060 429 1133 433 1597 38 30 430 426 338 1186 1130 1132 1385 995 998 1227 1218 1158 15 1224 9 6 21 4 0\n1663 500 504 506 -401 -125 496 0 113 298 296 1329 1354 145 238 279 0\n1664 625 -556 163 616 0 176 1317 395 394 0\n1665 -490 2069 669 302 -2123 534 -663 1108 434 577 617 0 2 1626 1646 294 1079 1373 1345 305 425 455 1151 1019 458 1153 426 1156 338 1144 704 0\n1666 -613 642 125 195 200 -556 123 616 130 -80 -615 0 2 3 1406 30 42 107 420 29 1193 409 396 50 1664 215 1314 421 72 422 1654 411 51 202 49 0\n1667 -1784 29 617 20 125 16 34 -2105 22 30 -556 1108 434 2069 -2123 534 577 -1937 31 -107 0 1 2 3 1406 1626 1627 1646 89 1194 69 201 243 1245 1260 314 1236 1405 1261 393 775 920 699 718 902 453 891 43 111 971 1283 921 77 1160 79 1193 242 409 779 271 1005 986 281 504 881 1136 410 882 1665 41 73 1181 28 93 121 964 1203 1606 282 505 559 639 753 1060 168 636 1038 390 1649 933 1133 224 391 1651 1140 99 38 32 30 132 1666 1512 1115 1116 1118 1117 1041 1042 981 1648 616 1363 1156 892 209 1655 1144 509 705 510 1228 512 21 1470 1242 1262 203 607 244 883 254 246 894 1434 1518 250 930 252 932 248 948 934 1376 1524 1540 989 1198 990 781 991 1526 987 1164 551 0\n1668 -1910 1926 1897 617 0 981 1343 984 983 0\n1669 -490 -107 -125 506 669 -663 434 -661 -502 0 1 2 1626 294 113 1420 111 1340 117 1160 91 455 298 163 258 459 295 317 276 31 1663 285 0\n1670 500 -163 -125 506 0 293 113 298 295 296 276 1329 1309 145 236 279 0\n1671 434 555 594 596 664 -663 283 -546 658 167 0 1 2 3 1406 327 375 1160 309 1193 365 446 376 1181 50 93 449 168 428 342 259 378 202 368 0\n1672 663 0 1406 1627 1405 409 1237 12 281 5 438 16 367 0\n1673 -594 0 1406 366 367 1236 16 12 5 0\n1674 -20 -660 0 1 2 3 1626 1627 16 1243 398 1193 425 97 5 259 93 12 314 1203 431 427 1600 428 311 432 316 0\n1675 660 546 -504 662 0 292 294 319 264 1567 393 1339 429 346 0\n1676 -670 -661 -657 0 1672 456 459 195 316 206 311 458 0\n1677 660 546 617 670 662 0 1675 393 1339 346 429 265 1373 1345 452 110 455 0\n1678 -490 -661 617 670 -659 658 554 0 1672 1673 294 1345 110 455 452 453 443 1373 329 373 1611 446 206 447 195 0\n1679 -659 -661 -668 0 1672 447 450 195 98 206 96 449 0\n1680 -659 660 617 670 -661 658 662 0 393 1677 1679 327 1678 265 429 345 346 371 1372 446 443 0\n1681 -617 662 668 490 0 1344 1567 1510 319 0\n1682 -617 504 670 -546 668 0 1503 1510 443 110 452 455 0\n1683 -20 0 1 2 3 1626 1627 16 337 1243 1629 1674 398 305 1193 425 97 5 426 259 93 12 314 1203 431 427 1676 428 1679 1680 405 1681 294 1682 319 436 100 110 1291 455 452 0\n1684 -1791 -297 82 1172 505 -1782 504 0 1 2 1406 1626 1627 1683 112 792 833 117 1160 242 91 779 271 1237 201 298 850 163 824 258 281 282 1583 301 1606 207 794 621 837 953 851 1540 841 804 0\n1685 -1561 1636 1619 125 0 817 818 809 1330 844 278 0\n1686 -22 1619 125 -2136 283 158 1594 1523 1397 -1984 82 79 -1791 1237 1720 488 0 1 2 3 1387 1406 1587 1626 1627 1646 1683 166 794 1253 174 1314 776 833 117 305 1160 29 94 1193 242 91 779 271 1005 1237 201 170 261 176 163 697 824 1181 258 1006 281 282 263 167 837 168 636 260 171 647 1074 941 1144 954 1155 1540 1129 804 1198 1127 841 781 1505 838 1016 846 547 1685 207 847 285 849 141 179 180 178 173 236 1306 1308 145 278 279 0\n1687 -1791 668 1619 -661 -2136 -490 -290 -670 0 1 2 1387 1406 1626 1627 1646 1672 1683 294 651 297 1676 459 398 921 25 117 305 1160 242 409 91 425 479 97 271 494 1237 201 426 317 163 697 258 480 495 281 504 282 505 338 31 762 704 915 1162 871 935 1684 444 509 789 1014 1285 1366 41 328 209 550 830 446 510 1015 372 514 174 1297 1316 498 227 392 264 489 96 267 490 269 500 38 30 57 132 300 298 113 1686 1606 1616 99 32 1643 1612 1017 1505 1658 1127 1144 1129 1155 0\n1688 -490 1619 668 -290 -665 0 1 2 1406 1626 1627 1672 1683 452 951 1151 110 297 1019 294 651 1079 398 117 305 1160 242 91 425 97 271 1237 201 952 1153 455 163 258 281 282 1687 431 314 12 1162 5 338 18 1500 426 1606 31 457 1583 30 298 142 112 275 444 1285 328 446 372 174 1297 1316 227 264 267 0\n1689 -617 -290 668 0 1344 835 1688 443 1291 1503 0\n1690 1264 -1207 80 -801 125 -1163 1178 1031 296 1175 85 -397 0 1 2 3 1387 1406 1626 1627 1683 38 530 42 398 1160 29 309 1193 409 425 494 1237 201 697 1181 523 735 495 504 505 577 636 515 661 207 693 602 621 1400 558 579 580 1430 612 680 1348 1380 678 531 565 681 743 682 744 660 736 306 427 0\n1691 1264 -1207 85 -103 296 125 -801 -598 -397 -1163 1031 -668 -16 0 1 2 3 1406 1672 1673 1683 12 659 1162 42 41 73 1160 29 309 1193 365 69 5 657 1181 50 93 1500 1690 168 312 30 57 342 448 378 368 202 49 259 51 428 1654 427 72 1571 347 1297 1314 350 344 176 348 0\n1692 -490 1264 -668 -290 125 -103 296 283 -397 1031 -1163 -801 85 665 0 1 2 3 1406 1627 1673 443 1291 1373 330 707 398 721 1160 309 1193 365 97 561 375 690 373 689 1181 50 93 523 691 746 376 168 577 636 1691 342 661 314 672 1203 431 740 427 1679 428 259 202 368 378 57 530 693 748 1400 736 558 0\n1693 -1284 -2136 -428 125 -1010 -1984 1031 -1163 296 -397 0 1 2 1387 1587 1626 1627 547 602 621 42 721 776 921 305 1160 425 561 1005 1430 573 697 1006 610 611 1016 596 1357 1330 1505 595 599 1127 600 1129 603 1154 576 1136 575 314 673 659 740 735 750 0\n1694 -670 434 -668 85 125 -397 -1984 -2136 283 -801 0 1 2 3 1387 1406 1626 1627 1646 1672 1683 449 89 398 305 1160 79 1193 242 409 425 97 494 1237 201 243 697 1181 93 121 495 504 505 168 515 224 38 30 57 132 457 426 338 704 1162 1185 314 427 431 428 459 259 260 317 202 1074 31 244 1144 254 246 1155 1434 1129 250 1127 252 1505 247 1017 1643 1612 0\n1695 -490 1264 -668 -290 1031 -495 -1163 -303 0 1 2 3 1387 1406 1626 1627 1683 112 113 294 651 1079 110 570 1019 721 776 921 305 1160 29 242 425 561 1005 1237 201 106 509 1014 1285 1366 697 1181 1006 281 282 41 159 209 550 577 286 510 1015 290 98 99 96 32 1692 452 1151 749 455 1153 1694 207 547 621 1693 1016 580 1505 579 1127 1267 1129 673 1154 740 1136 750 314 735 659 0\n1696 -506 -495 0 1 2 1406 1626 1627 1683 117 1160 242 91 1237 201 163 258 281 282 1583 302 31 37 0\n1697 -490 1264 -668 -290 -495 22 0 1 2 1626 589 1255 1696 294 297 1160 642 298 1172 1695 630 644 0\n1698 -617 -290 555 1239 -1280 664 -428 -2123 -2127 658 0 1 2 3 602 621 1019 1344 1154 1160 309 1193 1079 1153 1181 523 1151 577 636 1291 1373 661 690 689 746 691 747 692 736 1400 558 0\n1699 -433 -474 125 85 -390 -397 434 0 1 2 3 209 42 214 1160 79 1193 212 1181 121 211 168 1434 224 246 0\n1700 -617 -290 -495 0 1 2 3 1387 1406 1627 1683 1696 297 1344 1689 726 721 776 921 305 1160 29 94 1193 242 561 1005 1237 201 243 294 1697 697 1181 1006 281 282 298 18 1253 1238 168 112 113 5 170 261 200 106 444 1014 1285 1366 330 12 171 41 159 209 550 707 314 672 1203 286 1015 1136 740 427 290 1429 99 263 32 259 202 244 204 1699 207 547 1698 1016 1129 1505 1127 0\n1701 -617 -290 -2123 -428 0 1 2 3 1626 1627 547 621 570 1019 1344 1700 721 921 522 1160 1193 91 271 561 1005 568 1079 1606 534 1181 555 18 636 5 12 314 672 1203 1136 740 427 1154 1153 1151 443 1291 1373 690 706 746 1698 747 330 736 113 558 571 1267 1171 572 526 553 562 0\n1702 983 30 0 1 2 1627 526 1160 561 1170 562 553 0\n1703 -617 2134 -290 665 0 1147 1291 1397 0\n1704 -617 -290 -428 0 1 2 1387 1627 1672 547 621 1701 110 297 1344 1700 398 776 921 305 1160 97 271 1005 294 651 1606 697 1006 18 1129 5 1127 1607 12 1505 314 871 1016 1136 431 935 1149 1703 452 951 455 952 459 317 31 1684 1014 1285 1366 41 550 1015 0\n1705 -617 -290 0 1 2 3 1406 1626 1627 1672 1683 297 1344 1689 1700 1704 398 117 1160 29 1193 242 91 97 271 1237 201 243 294 1606 207 163 1181 93 258 281 282 18 1253 1238 168 5 170 200 12 171 314 1203 431 427 450 1679 451 99 428 38 32 259 132 202 300 244 204 298 112 113 1366 1699 0\n1706 430 434 85 125 -390 -397 432 0 1406 1683 242 201 243 204 244 1699 0\n1707 789 635 790 797 435 0 1 2 1387 1406 1626 1627 1683 398 25 1160 409 479 494 1237 201 163 480 495 504 505 507 514 502 510 39 41 0\n1708 -617 103 85 125 434 283 0 1 2 3 1406 1626 1627 1672 1673 1683 39 320 1283 405 1705 330 25 1160 309 1193 365 409 479 1237 201 40 101 501 163 1181 28 50 93 480 504 505 436 502 168 440 508 342 31 1500 5 12 1236 1203 410 390 427 391 428 259 202 411 368 413 379 407 406 375 1338 376 373 0\n1709 -617 167 -546 658 434 283 664 555 0 1672 1673 1338 1671 373 0\n1710 -617 125 504 16 85 777 283 -397 296 -1984 79 167 434 664 0 1 2 3 1387 1406 1587 1626 1627 1646 1672 1673 1683 314 1236 42 89 330 768 405 726 922 1705 1708 209 398 305 1160 79 309 760 1193 242 365 409 425 97 271 494 1237 201 243 431 410 100 564 1009 41 159 1284 697 1181 28 50 93 121 964 1203 495 281 504 282 505 286 509 168 577 636 1038 390 427 860 289 510 342 224 797 391 1709 862 515 319 406 679 877 38 436 743 939 132 440 428 259 260 202 647 1074 411 368 244 413 379 254 246 407 1434 40 211 250 611 818 43 111 1288 1340 212 252 420 453 216 247 455 421 127 1306 1314 457 459 422 124 129 426 316 317 1512 130 338 311 31 1115 1554 704 915 1582 1643 1116 1144 941 590 1268 1170 1612 1647 643 631 1017 623 644 1505 602 621 1435 1127 137 1173 1253 1129 803 805 1606 806 821 820 815 1327 1557 868 1518 930 932 1645 940 1540 0\n1711 -617 125 434 504 85 664 -397 296 797 1980 0 1 2 1387 1406 1626 1627 1672 1683 209 550 405 726 1705 330 398 305 1160 409 425 494 1237 201 100 501 495 504 505 1707 497 498 492 96 1708 41 1015 510 513 515 38 30 57 1710 12 1162 5 338 18 1500 426 589 1255 1172 312 457 642 630 442 644 436 319 375 690 1338 1682 373 689 376 691 1691 0\n1712 -617 288 434 -397 296 124 555 664 83 797 0 1 2 3 1387 1406 1626 1627 1646 1672 1683 31 312 762 209 405 726 835 922 1705 398 25 305 1160 29 94 1193 242 409 425 479 779 271 494 1237 201 100 277 501 564 1009 163 824 1181 480 495 281 504 282 505 1707 577 636 508 498 502 96 39 41 159 510 286 515 289 290 38 1606 57 18 794 1253 5 837 261 578 12 263 580 1203 260 427 647 1074 1709 319 679 877 436 743 939 442 1582 426 590 1268 1170 338 643 631 704 915 644 1144 941 1647 943 623 1540 602 621 1198 1430 781 611 838 811 846 844 0\n1713 -617 434 664 504 296 -397 125 797 1523 1980 0 1 2 3 1406 1626 1627 1646 1672 1683 42 330 1711 209 830 405 922 1705 398 833 305 1160 79 1193 242 425 97 271 1237 201 243 32 100 501 1181 93 121 281 282 99 1707 168 636 1712 498 224 81 1500 96 5 12 314 1203 431 427 450 1503 319 877 436 939 440 441 428 426 259 260 338 202 647 915 244 941 245 943 1434 1527 1540 158 818 932 804 1198 286 847 942 841 781 290 623 1606 621 1253 848 261 838 0\n1714 484 -1632 1102 1619 125 1594 32 1523 0 1 2 3 1627 804 833 1160 1193 271 841 1181 1198 636 781 838 848 845 847 1685 0\n1715 -617 546 504 1045 -1778 16 1102 0 1 2 3 1626 1627 319 877 314 871 876 922 1705 398 870 907 921 305 1160 1193 425 97 1005 1136 431 935 100 1009 697 1181 28 93 1203 953 939 1141 577 636 860 1084 940 862 932 1581 930 931 40 1535 1128 76 111 1288 1340 1129 453 891 625 1507 1154 1142 455 918 890 1584 1514 1676 919 873 1194 426 35 1082 338 22 1585 1470 1176 1271 1177 60 908 909 0\n1716 -617 125 -22 504 1045 1102 1239 664 1523 1594 0 1 2 3 1626 1627 18 794 1253 835 330 721 1160 309 1193 779 561 5 261 824 1181 523 12 837 577 636 672 1203 1714 661 740 427 1540 1715 690 1338 746 689 747 691 736 692 558 1400 0\n1717 -617 -546 -397 1045 664 125 1102 296 1031 -1163 0 1 2 3 1587 1627 690 1338 42 330 707 721 1160 29 309 1193 561 746 689 573 1181 523 691 577 636 661 692 1400 558 579 580 1430 610 611 612 596 1357 1330 680 1348 1380 595 599 678 531 600 681 603 682 576 575 673 740 747 736 427 306 1203 1185 659 657 660 0\n1718 1201 849 125 -397 0 680 1348 1380 678 531 681 0\n1719 1208 -617 546 -107 0 533 1288 1340 333 616 695 0\n1720 -617 517 1102 125 -397 1031 85 -1163 1045 296 546 534 1178 1175 0 1 2 3 306 1571 42 360 660 1160 29 309 1193 1181 50 523 168 577 342 661 364 350 683 1718 612 1430 580 579 1400 696 1719 65 362 356 357 343 1303 1300 176 345 348 0\n1721 -617 546 -16 504 -397 296 -1163 1031 1102 1045 125 427 0 1 2 3 1626 1627 1672 12 304 659 854 1162 1206 405 726 876 922 1705 319 679 877 398 1160 1193 425 97 5 338 657 896 926 100 564 436 697 1181 28 735 1500 426 928 743 577 636 744 312 441 99 32 1720 427 860 736 862 558 1508 1400 40 111 1288 1719 453 696 455 660 456 307 431 1201 315 1251 1250 22 1470 1656 1248 17 0\n1722 647 1275 -107 -401 0 416 1293 1377 732 731 733 0\n1723 -617 1045 1896 -2083 -29 545 2091 2075 2080 0 2 656 1642 876 305 1083 1089 1097 968 1096 1342 1034 0\n1724 35 28 16 1102 -107 1980 427 -617 1045 546 32 22 283 125 0 1 2 3 1626 1627 1672 1683 971 1340 314 399 136 589 1255 726 922 1705 319 679 1288 1363 1283 721 833 870 921 305 1160 1193 425 1005 69 201 243 1049 1136 642 1064 564 1009 743 1095 624 159 697 1181 1172 28 523 1203 1065 1141 1077 168 618 630 390 427 1084 1078 644 391 715 1533 1653 1127 1582 1129 1142 1154 1514 1584 967 1194 1088 1119 1082 1723 1585 24 1523 1125 1542 1124 35 36 1123 22 1202 1722 1470 734 1266 528 1269 723 722 0\n1725 -617 125 504 1980 797 -397 664 1523 0 1 2 3 1387 1406 1626 1627 1672 1683 107 405 726 777 876 922 1705 1713 209 550 707 830 398 776 921 25 305 1160 1193 425 479 779 97 494 1005 100 501 564 1009 206 207 163 697 1181 28 93 480 495 1006 1707 195 547 602 621 168 577 636 1521 498 1716 96 589 1255 1172 642 630 644 1717 319 406 679 1721 1141 743 314 871 1236 1715 1203 1136 935 410 1527 1540 390 427 860 1084 932 1198 391 862 947 781 1520 765 785 961 1513 1522 1724 40 969 1640 1089 1555 311 1582 1630 39 41 1015 1016 1505 1127 1129 1142 1154 1514 1584 1194 1523 1082 1585 1642 24 0\n1726 -1783 -427 -662 534 658 -1780 283 0 1672 195 196 206 623 1652 0\n1727 1883 106 1102 29 31 2125 546 534 32 34 283 -662 28 -617 35 1045 0 1 2 3 1626 1627 1683 406 679 877 872 405 726 835 876 922 1705 921 1160 1193 425 779 97 935 100 277 564 824 1181 28 93 1198 939 743 168 577 636 781 861 862 1581 1527 1539 1575 932 390 427 947 391 1726 1582 1520 1555 810 1523 844 24 794 1253 837 261 845 838 0\n1728 16 -1283 973 1102 0 1 2 3 1627 672 721 1160 1193 561 740 1181 1203 747 636 427 736 0\n1729 107 -401 992 1045 -125 -1782 534 -546 -1635 -617 1102 1517 1239 664 -1655 0 1 2 3 1587 1626 1627 1672 690 1338 113 405 876 922 1705 40 101 1282 1287 721 305 522 1160 309 1193 91 425 561 746 689 1556 320 329 534 1181 93 523 555 947 436 691 577 636 932 661 1527 692 1581 1400 878 558 1558 1728 848 12 659 1162 838 5 338 657 261 18 1500 426 1173 589 1255 31 442 441 630 642 207 99 644 547 32 1516 673 1702 740 572 747 571 736 569 427 1545 306 682 660 0\n1730 -617 992 -125 29 1239 32 283 2125 1102 1045 31 -401 34 534 664 107 0 1 2 3 1387 1626 1627 1672 804 872 405 777 876 922 1705 40 101 969 1282 398 833 921 25 1160 1193 479 779 97 271 494 841 935 501 320 766 163 1181 28 93 1198 480 495 436 785 961 577 636 781 861 862 1729 877 1581 939 1527 1539 932 427 1726 1521 1522 1727 1513 547 207 623 1652 0\n1731 -617 32 107 1045 664 1239 1102 -2123 34 283 31 -125 -401 992 29 0 1 2 3 1406 1672 40 101 1282 405 922 1705 1160 309 1193 409 320 1009 1181 28 523 1141 168 577 1142 661 1730 311 312 316 401 1500 5 12 1236 1203 410 390 427 391 1396 690 1338 1287 746 689 329 1728 691 558 692 1400 0\n1732 -617 1239 16 107 1045 664 658 -546 0 1 2 3 1406 1627 1672 1673 375 690 1338 1503 1287 314 398 1160 309 1193 365 97 746 373 689 329 431 1181 50 93 523 376 691 450 1679 168 577 99 428 342 661 32 259 692 202 1400 368 558 379 1728 207 621 0\n1733 -617 -1778 107 16 504 1045 664 658 -662 -615 1239 283 -1655 0 1 2 3 1406 1672 1236 1732 405 876 922 40 101 1160 1193 410 877 1715 1640 1181 93 879 939 621 311 636 880 207 623 1518 1652 930 932 0\n1734 992 -794 -125 -401 517 1045 -662 0 1 2 3 1406 1587 1626 1627 1672 1683 306 113 25 305 522 1160 309 1193 409 91 425 479 1237 201 163 534 1181 523 1203 555 480 504 505 577 1185 12 659 661 338 657 5 660 426 18 1500 682 441 589 1255 1172 31 1545 99 642 630 508 569 32 644 207 571 547 621 572 1516 1702 0\n1735 107 -401 1045 664 1239 -16 658 -125 1102 -617 -1655 0 1 2 3 1587 1626 1627 1672 12 304 854 1162 1206 40 101 1282 405 876 922 721 1160 309 1193 91 425 561 5 338 896 926 320 1181 523 18 1500 426 928 436 577 636 589 1255 1172 31 441 1508 661 642 630 99 877 644 32 690 1338 1287 1516 746 689 329 673 691 740 692 747 1400 736 558 0\n1736 107 -401 31 34 664 -617 1045 1102 283 1239 -125 29 992 504 0 1 2 3 1406 1626 1627 1672 40 101 1282 405 777 922 1705 25 305 1160 1193 992 39 320 501 1009 534 697 1181 28 93 993 502 1010 436 168 577 636 1734 390 427 860 391 862 1735 1236 1732 1733 410 877 1640 1527 1540 939 311 932 1731 1129 1127 1505 1011 547 207 623 1652 0\n1737 107 -401 34 -617 664 1239 283 504 1045 31 -125 29 992 0 1 2 3 1406 1626 1627 1672 1683 1736 40 101 1282 405 922 1705 25 1160 1193 409 479 1237 201 621 39 320 501 163 1181 28 93 480 504 505 207 623 502 436 168 577 636 508 440 1734 31 390 427 860 1500 391 428 862 5 259 12 1246 1732 1733 410 877 1640 1527 939 311 932 1652 0\n1738 -617 29 107 504 664 -125 -397 31 34 283 992 0 1 2 3 1406 1626 1627 1646 1672 1683 40 101 1282 405 922 1705 707 113 1362 398 25 117 305 1160 79 1193 242 409 91 425 479 97 1237 201 243 39 320 501 1737 163 1181 28 93 121 258 480 281 504 282 505 502 436 602 168 636 207 623 224 508 440 31 81 1500 5 12 314 1236 1203 431 410 390 427 391 428 259 260 202 647 244 411 245 1620 296 298 300 132 38 451 1503 406 877 1640 407 939 311 413 1652 442 32 932 426 99 1527 338 943 915 941 0\n1739 -490 669 -125 -107 -661 434 0 1 2 1406 1626 1627 1672 1683 111 294 117 1160 242 91 1237 201 455 163 258 281 282 460 1669 38 300 132 0\n1740 -617 -490 -1778 -107 -125 546 16 0 1 1627 314 1288 294 398 97 431 453 1739 207 602 621 1715 0\n1741 -670 1264 34 -16 636 -125 1756 1172 -662 -2096 -556 -401 0 1 2 3 1587 1626 1627 1672 12 304 340 659 1162 1204 1534 453 1095 1049 1160 309 1193 91 425 561 5 338 657 712 1081 697 1181 523 964 18 1500 426 1098 735 577 618 1038 589 1255 1172 31 312 441 458 661 642 630 99 207 644 32 602 621 1548 1110 749 1109 569 983 531 1545 1381 968 682 727 1120 660 728 1121 306 1116 390 1115 715 388 1211 729 714 713 0\n1742 -2105 16 -401 1880 1102 30 427 -107 0 1 2 3 971 1049 399 721 921 1160 1193 1119 1181 28 523 1203 1125 168 618 390 1124 391 715 1123 1542 1722 35 36 734 22 1202 1470 1266 528 1269 723 722 0\n1743 -490 546 -125 283 -107 -401 -617 31 34 29 0 1 2 3 1387 1626 1627 1672 1683 319 406 679 1288 967 976 353 111 652 405 726 777 835 922 1705 294 398 907 921 25 1160 1193 425 479 779 97 494 453 1102 100 277 501 564 455 163 824 1181 93 480 495 436 743 636 1741 314 871 1740 1203 431 935 1527 1540 427 459 1739 932 1198 316 317 206 207 781 311 762 195 547 621 1582 1521 1742 947 1523 1520 765 810 785 961 844 1513 1522 24 794 1253 837 261 846 838 0\n1744 16 -1283 1206 31 -401 -428 -107 1205 -1789 0 1 2 3 1627 602 621 871 625 76 1728 870 907 921 1160 309 1193 97 935 558 1181 28 93 523 1203 947 1400 577 636 860 932 661 862 930 1527 692 1535 953 691 1507 329 890 891 873 918 35 36 919 22 1202 1470 1271 60 1273 909 908 0\n1745 -490 31 -125 16 1206 -401 -107 -1283 1205 -1789 -668 0 1 2 3 1627 1672 1673 314 1744 398 1193 97 431 207 1203 450 1739 451 427 98 452 453 38 96 443 1373 329 1288 57 373 1671 0\n1746 -490 -397 -125 664 34 -617 31 283 29 0 1 2 3 1406 1587 1626 1627 1683 294 568 113 1738 1705 1340 707 398 721 117 305 522 1160 309 1193 242 91 425 97 271 561 1237 201 111 1743 277 163 534 1181 523 258 555 281 282 690 1338 1503 1556 577 636 746 689 661 1745 12 659 1162 5 338 657 18 1500 426 589 1255 1172 1606 31 642 630 1696 1651 644 1663 99 285 32 206 207 195 547 602 621 1516 673 1702 740 572 747 571 569 1545 682 660 306 307 427 1201 736 558 1400 692 691 329 453 455 456 431 315 1251 1250 22 1470 1656 1248 17 0\n1747 -517 23 -657 504 31 -107 -17 -401 427 -519 0 1 2 3 1627 1271 111 353 398 1160 309 1193 97 60 1181 1176 50 168 351 342 354 377 1547 453 455 1676 431 315 1251 1250 22 1248 1656 17 0\n1748 -617 -490 1239 -16 -401 664 -125 31 283 0 1 2 3 1406 1587 1626 1627 1683 12 304 659 1162 294 568 113 726 1705 398 117 522 1160 309 760 1193 242 91 425 97 271 1237 201 5 338 657 277 564 163 534 697 1181 28 121 523 258 555 281 282 18 1500 426 735 577 636 589 1255 1172 1606 31 312 797 661 642 630 1696 644 1663 298 284 285 295 296 99 206 207 1356 147 1329 32 195 547 602 621 808 811 1516 812 1702 813 572 1506 571 861 569 862 1379 1545 680 682 743 660 745 306 307 427 1201 1735 736 1747 111 558 1470 1400 22 692 1251 315 431 456 455 452 453 1373 329 1288 689 691 690 0\n1749 -490 31 -125 16 556 -107 -401 1239 -617 0 445 1528 1370 1288 1705 689 690 1556 746 1745 0\n1750 -490 -107 -125 1980 1239 -2125 927 31 16 -401 -617 0 1 2 1387 1626 1627 1749 314 777 922 1705 398 776 921 25 305 1160 992 97 1005 453 1136 431 1009 534 697 993 1006 1739 207 547 621 1149 1550 319 1141 1142 1129 1127 1505 1016 1011 1015 1010 41 39 0\n1751 -1977 546 -2125 1967 658 106 -2128 -662 1756 289 635 283 642 -615 0 1 2 3 1626 1672 877 1640 25 305 1160 1193 992 939 311 534 697 1181 93 993 1143 636 1129 1127 1128 1505 931 1011 932 547 207 623 1652 0\n1752 -617 -490 31 664 -397 -125 1967 1980 283 29 0 1 2 3 1406 1627 1672 1673 1746 405 777 922 1705 550 707 1362 398 1160 309 1193 365 97 100 1009 1748 1181 28 50 93 314 1236 1203 1514 168 431 410 390 427 1750 342 391 40 1282 39 320 1010 436 1141 1751 375 1338 1503 1287 1732 373 450 1679 329 602 376 99 428 207 32 259 379 202 368 0\n1753 -617 664 434 -125 -546 107 283 0 1 2 3 1406 1626 1627 1672 1683 1282 1503 1287 405 1705 398 25 1160 1193 409 479 97 1237 201 39 329 501 163 480 504 505 502 508 31 1500 5 12 314 1203 431 427 451 1709 38 57 0\n1754 -617 -490 16 434 -546 664 -125 283 0 1 2 3 1627 1672 314 1753 1503 398 1193 97 431 1739 1203 451 453 427 38 329 1709 57 0\n1755 -490 -401 -125 434 664 -546 -617 283 0 1 2 1406 1626 1627 1683 1754 1705 294 117 1160 242 91 1237 201 12 277 163 258 281 282 5 1500 1603 31 1663 285 0\n1756 -381 426 -125 -401 -9 -390 427 504 496 0 1 2 1406 1626 1627 1683 18 1500 113 117 1160 242 91 1237 201 1596 31 163 258 281 282 298 1663 296 284 193 1329 99 191 32 194 181 187 188 172 1492 1309 174 176 178 0\n1757 -617 -490 -31 -401 283 664 -546 -125 1239 0 1 2 3 1587 1627 690 1338 1755 165 339 1272 1049 910 1705 294 746 907 921 1160 29 309 1193 1005 689 206 207 169 277 1550 163 697 1181 523 195 602 621 167 168 577 1515 171 661 1756 5 12 314 352 1203 1728 1136 1084 558 1149 1400 1514 692 976 1194 691 1102 1082 329 1098 1585 1095 1110 1109 982 978 1318 1104 361 0\n1758 -381 426 82 -390 504 496 -125 506 -401 0 1 2 1406 1626 1627 1683 1663 113 117 1160 242 91 1237 201 298 163 258 281 282 296 284 193 1329 99 191 32 194 181 187 188 172 1492 1309 174 176 178 0\n1759 -22 -1636 1517 1102 0 1 2 3 1626 794 1253 1160 779 261 824 1181 837 636 845 838 0\n1760 -31 546 -434 504 -617 -397 -125 0 1 2 3 1406 1587 1627 1672 1683 206 207 319 113 405 835 1705 1362 165 1272 921 1160 29 79 1193 242 97 243 195 602 621 100 277 169 163 1181 93 121 1515 436 167 168 636 224 171 1756 5 12 871 1203 1715 935 427 1527 1540 932 1198 947 781 1520 810 844 1759 1596 1758 298 31 296 81 317 1620 245 439 244 428 202 259 0\n1761 434 496 -397 -125 659 506 504 0 1 2 3 1406 1626 1627 1683 1362 113 117 1160 79 1193 242 91 1237 201 243 1663 298 163 1181 93 121 258 281 282 284 296 168 285 99 1620 224 31 32 246 1500 244 5 202 12 259 1203 428 427 0\n1762 -490 546 -125 -107 434 -661 0 1288 1739 453 0\n1763 -490 -31 -125 797 -397 -617 664 0 1 2 3 1387 1406 1587 1626 1627 1646 1672 1683 294 209 707 1362 405 726 777 922 1705 398 117 305 1160 29 1193 242 409 91 425 97 271 494 1237 201 100 277 501 564 1009 163 573 617 697 1181 28 93 258 495 281 504 282 505 1707 168 577 498 96 1004 1757 319 679 1760 436 1141 743 440 1761 1696 1603 300 1606 5 132 574 1253 12 38 635 576 578 314 1236 1203 515 580 431 410 390 427 510 1762 391 428 41 40 260 39 1640 1074 1010 311 1751 442 1582 1607 426 590 1268 1170 1129 338 643 631 704 644 1144 1146 623 602 621 603 655 1402 0\n1764 -490 -401 -29 16 1967 -125 283 434 664 -617 0 1 2 3 1406 1626 1627 1646 1672 1755 314 1236 405 777 876 922 1705 398 305 1160 1193 425 97 319 431 410 100 1009 697 1181 28 93 1203 436 1141 1762 168 390 427 1084 440 40 969 1282 391 428 1640 1089 39 260 311 1010 1074 442 1751 426 1607 1514 338 1129 1194 704 1082 1144 1642 1146 602 623 0\n1765 358 546 -125 -29 -397 504 427 1102 -617 16 1045 0 1 2 3 1406 1587 1626 1627 1672 1683 319 113 1362 1715 405 835 1705 871 921 117 1160 79 1193 242 91 97 1237 201 243 1527 1539 1540 100 277 935 163 1181 93 121 258 281 282 427 1198 436 168 636 781 224 932 947 1520 810 844 1759 1596 1663 298 284 296 99 147 1329 1620 32 145 149 144 1492 127 1578 31 81 317 245 439 244 428 202 259 0\n1766 -617 -490 297 0 2 3 1587 444 509 789 1014 1366 294 405 1705 117 29 1193 1725 209 707 1362 501 121 1763 1707 498 96 1004 1748 1752 1764 1203 116 1263 206 207 427 118 119 150 195 602 621 122 151 1765 690 1338 1556 1732 746 1744 689 0\n1767 -617 -490 -401 -546 -125 0 1 2 3 1406 1626 1627 1683 690 1338 405 1705 1766 25 1160 1193 409 479 1237 201 689 706 501 1556 1290 1510 1284 163 480 504 505 443 39 746 502 507 498 96 1755 1757 207 1748 1745 602 1203 1732 427 0\n1768 -1278 1264 397 -1277 984 1158 283 534 1102 0 739 700 744 737 743 716 680 1347 0\n1769 -1002 1040 1019 1036 -1010 1016 82 85 1045 0 587 603 586 600 581 594 0\n1770 -617 -490 -546 -125 0 1 2 3 1406 1587 1626 1627 1672 1683 690 1338 1767 113 405 726 1705 294 568 1766 25 305 522 1160 29 309 1193 409 91 425 479 1237 201 689 706 585 640 1362 1340 1369 100 501 564 1284 163 534 573 697 1181 523 555 480 504 505 583 532 329 445 39 320 577 636 691 746 502 436 661 507 498 96 1753 206 207 195 547 602 621 692 1400 558 579 1728 580 12 659 1162 5 735 338 657 18 1500 426 1596 31 312 441 298 1768 99 295 296 736 32 1331 599 427 597 1769 306 576 660 575 682 670 1702 572 571 569 1379 680 681 676 677 662 1321 668 667 0\n1771 -617 -490 -16 -125 0 1 2 3 1406 1587 1626 1627 1672 1683 12 304 659 854 1162 1206 113 1770 405 876 922 1705 294 568 651 1766 398 25 117 1160 309 760 1193 409 91 425 479 97 271 561 1237 201 5 338 657 896 926 319 679 877 100 501 454 1284 163 697 1181 28 121 523 258 480 504 505 18 1500 426 928 436 39 735 577 589 1255 1172 1606 31 441 502 797 661 642 630 1696 508 99 644 298 206 207 32 295 296 195 602 621 1356 1331 147 193 808 191 811 812 813 1506 861 862 1508 40 111 1340 455 1548 1734 1676 457 749 431 30 569 315 142 1401 1251 275 682 22 1428 660 1470 1309 307 188 1201 194 1747 1515 0\n1772 -617 -490 1045 -401 -107 34 -125 31 0 1 2 3 1406 1626 1627 1683 971 1767 967 1194 405 1705 1771 1766 870 25 1160 1193 409 479 1237 201 319 1288 1082 501 314 1203 1284 163 480 504 505 1095 1088 1084 39 1723 502 1743 507 96 498 0\n1773 -617 107 16 22 1517 546 102 1407 534 1102 427 1045 920 545 0 1 2 3 1406 1626 1627 1683 40 101 969 405 1705 25 1160 1193 409 479 1237 201 501 163 1181 28 1203 480 504 505 502 577 860 507 862 498 1630 96 0\n1774 -617 -490 -125 506 83 0 1 2 3 1406 1626 1627 1683 31 312 113 1770 1771 294 1766 405 835 1705 921 25 117 305 1160 760 1193 242 409 91 479 992 1005 1237 201 298 319 314 1284 277 501 163 534 617 697 1181 121 1203 258 480 993 1053 281 504 282 505 295 296 1136 39 146 766 502 577 1084 1356 1331 147 508 797 238 808 811 206 207 1532 812 844 195 547 602 621 1607 1514 813 1129 1194 1506 1154 1082 781 1584 1759 1773 1585 1340 1772 0\n1775 -617 -490 -125 506 0 1 2 3 1406 1672 1683 1774 113 1770 1771 294 1766 405 1705 1160 79 1193 242 243 81 317 298 319 100 1181 93 121 1203 295 296 436 168 427 1356 1331 147 439 224 238 240 428 241 259 245 202 244 0\n1776 -617 103 1045 -83 16 546 504 99 669 0 1 2 3 1406 1626 1627 1646 1672 1673 1683 37 81 317 405 777 876 922 1705 319 360 314 1236 39 766 398 921 25 305 1160 309 1193 85 365 409 425 479 779 97 1005 1237 69 201 100 501 1009 436 1136 431 410 163 697 1181 28 50 93 1203 480 103 504 104 505 785 502 961 1010 1141 439 459 168 390 427 1084 507 506 428 455 342 391 498 259 260 111 96 1004 202 1074 40 65 969 1751 368 1640 1442 1089 1607 1514 369 311 347 1129 1194 362 1082 357 1642 392 1305 264 429 435 426 338 704 1144 1146 623 547 621 1715 1154 1540 1584 1198 1522 1585 781 1727 1513 0\n1777 -617 99 504 103 16 546 1045 -22 669 0 1 2 3 1406 1626 1627 1683 1776 405 835 1705 871 39 921 25 1160 1193 409 479 97 1237 201 31 277 501 935 163 1181 93 480 504 505 502 636 508 207 621 1715 1527 1540 932 1198 947 781 1520 1759 810 844 0\n1778 -617 -490 -125 0 1 2 3 1406 1626 1627 1646 1672 1683 1770 1771 1775 294 1766 405 777 922 1705 398 25 117 305 1160 1193 242 409 91 425 479 97 271 1237 201 319 314 1236 1696 454 1284 100 501 1009 163 697 1181 28 93 1203 258 480 281 504 282 505 436 431 410 1606 39 502 1010 1141 168 390 427 300 507 391 132 498 38 96 1004 1777 602 207 623 440 1739 428 40 260 1640 1751 1074 311 1607 442 1129 426 1146 338 1144 704 0\n1779 -617 103 -615 125 428 -661 658 642 0 1 2 3 1406 1626 1627 1646 1672 1683 207 623 405 777 922 1705 39 320 1283 25 305 1160 1193 409 425 479 1237 201 100 501 1009 436 40 163 697 93 480 504 505 502 1010 1141 507 498 96 1004 1708 440 32 428 99 260 450 441 1074 1510 426 1751 1640 338 1607 311 704 1129 1144 1146 0\n1780 1883 546 504 2125 29 106 1102 920 283 -662 -617 1045 -1845 777 -1521 16 2136 0 1 2 3 1406 1626 1627 1672 1514 405 1705 1715 1584 1236 1160 1193 779 1194 100 1539 1540 410 1181 28 1082 390 427 1084 1198 1522 168 1585 391 781 1640 1513 311 1727 0\n1781 -617 103 504 125 16 0 1 2 3 1387 1406 1626 1627 1683 314 1236 405 777 876 922 1705 39 320 766 1283 398 921 25 305 1160 1193 409 479 992 97 494 1005 1237 201 1136 431 410 100 501 1009 502 1010 436 40 969 163 534 697 1181 28 1203 480 993 495 504 505 785 961 1141 507 1089 168 390 427 1084 498 391 96 1779 196 547 602 621 1521 1011 1505 1127 1129 1142 1154 1514 1194 1082 1642 1780 1338 1287 706 445 1732 0\n1782 -617 -490 0 1 2 3 1406 1626 1627 1683 294 1766 1778 405 1705 25 1160 760 1193 409 479 271 1237 201 112 1284 768 1283 100 501 163 1181 28 121 480 504 505 39 1781 40 148 577 502 12 854 1162 1206 797 5 896 926 18 1500 928 805 1606 1172 31 1696 803 508 298 207 295 602 621 1356 1331 808 811 812 813 1506 781 861 1636 862 0\n1783 -617 1045 -1381 1417 -1778 106 1546 1102 1549 0 1 2 3 781 861 1705 1160 1193 100 1181 28 1636 577 862 0\n1784 524 103 1019 1190 0 664 1321 668 667 0\n1785 -617 103 427 125 973 460 82 464 1045 -2063 -1778 106 1546 1102 1549 534 85 185 1178 1175 354 283 -546 -1163 1031 0 1 2 3 1406 1626 1627 1683 89 107 768 1283 146 726 1705 1782 1287 117 1160 79 94 309 760 1193 242 91 425 992 1237 201 243 1783 277 564 639 1060 445 163 617 697 1181 121 523 258 735 1053 281 282 1506 1717 168 577 636 1363 1768 224 797 661 177 585 736 813 427 306 1571 660 1580 670 247 1298 1784 237 807 279 812 1589 811 250 1559 252 1068 253 141 234 131 137 254 261 244 263 202 259 0\n1786 -1537 107 -495 489 351 1045 82 103 0 1 2 3 1626 811 148 117 1160 760 1193 91 163 1181 121 258 577 797 813 812 807 808 799 1321 1324 226 1352 800 584 175 801 267 802 275 131 141 0\n1787 524 973 1102 85 1178 1175 534 103 -1283 1040 1036 82 1045 -1010 107 0 1 2 3 1587 1627 1321 1324 721 1160 309 1193 561 582 584 573 1181 523 1784 1769 577 636 576 661 575 670 673 660 740 306 747 427 736 0\n1788 658 107 -16 973 -1655 1102 1045 664 283 1239 -617 -125 0 1 2 3 1626 1735 12 659 726 1705 1160 425 640 1362 5 564 697 1181 735 1500 636 312 736 1768 0\n1789 106 1016 -598 85 -1357 359 -1207 82 517 103 506 -125 354 1040 1036 401 1045 185 534 0 1 2 3 1406 1587 1626 1673 177 585 1571 146 320 721 522 1160 29 309 1193 365 479 1580 573 617 1181 28 50 523 751 1492 1298 168 577 144 318 342 661 149 321 692 1631 1400 685 1260 579 684 580 1769 576 575 526 1268 755 756 757 529 530 524 57 694 378 686 368 606 202 119 1502 310 322 0\n1790 -794 185 -401 -853 1239 1102 85 82 1195 592 -125 -1163 556 517 1045 -662 0 1 2 3 1587 1626 329 1400 1734 1160 29 309 91 539 567 534 1181 1516 543 1295 1296 538 618 673 1170 541 542 540 698 671 701 544 674 545 528 537 1266 535 536 1470 702 23 1382 546 703 710 709 708 359 1320 362 1360 358 0\n1791 -662 -617 -16 -546 1045 504 103 107 106 0 1 2 3 1406 1626 1627 1672 1683 39 65 148 532 1287 12 304 659 854 1162 1206 405 1705 1782 1338 375 690 833 25 1160 29 309 1193 409 425 479 271 1237 201 329 445 5 338 657 896 926 501 265 753 373 689 706 376 746 691 163 1181 28 50 523 480 504 505 18 1500 426 928 502 168 577 507 136 233 589 805 1255 1606 1172 31 312 441 342 661 498 642 1064 1696 232 630 803 508 99 692 96 1065 644 206 207 32 1400 150 195 621 558 579 1785 580 113 298 296 599 1329 597 1786 1787 1506 677 861 862 1788 427 306 1571 660 364 682 681 680 1379 1790 1362 1349 583 619 716 1789 754 0\n1792 -617 1045 504 -546 106 -662 -16 107 0 1791 1287 1705 1334 1284 1282 445 509 789 1014 1725 0\n1793 -617 -401 -1163 125 1045 1102 1031 -546 0 107 1363 1717 1782 1365 444 0\n1794 -517 1278 302 -16 -1208 1206 504 1045 1205 0 1 2 3 1626 1627 427 304 659 1162 398 1160 309 1193 425 97 338 657 1181 523 426 577 636 661 736 558 1400 692 696 691 660 329 307 453 1201 455 1676 431 315 1251 1250 22 1470 1656 1248 17 0\n1795 -617 -16 504 106 -546 -662 1045 0 1 2 3 1587 1626 1627 1672 12 304 659 1162 690 1705 1338 1792 721 522 1160 29 309 1193 91 425 561 5 338 657 1290 689 706 111 533 1340 534 697 1181 50 523 555 18 1500 426 443 746 616 652 735 168 538 577 618 589 1255 1172 31 312 441 442 342 661 642 630 99 207 644 32 547 621 1793 113 334 1516 1548 695 673 1702 1170 740 572 671 701 747 1794 306 1571 660 364 696 683 1400 674 1545 539 528 569 540 698 1266 749 571 1470 453 567 23 329 543 1296 1295 542 541 544 545 537 535 536 702 1382 546 703 710 709 708 359 1320 64 1360 362 358 0\n1796 158 85 534 163 -570 0 1 2 3 347 176 1160 309 1193 1580 1181 50 64 168 1311 342 343 350 348 0\n1797 -617 106 -1778 1045 460 464 82 -2063 125 427 1546 1102 1549 534 85 1178 1175 283 -546 -1163 1031 0 1 2 3 107 330 1705 1338 1793 690 1160 309 1193 1290 689 1340 1181 523 443 691 65 148 577 1717 661 1334 692 1785 1400 558 0\n1798 -617 -16 1102 664 658 85 283 -1283 1045 1239 -125 -1655 973 0 1 2 3 1587 1626 1627 12 1788 721 1160 91 561 5 1340 1181 18 1500 636 589 1255 1172 31 736 642 630 747 644 740 1516 673 0\n1799 -617 -662 -16 1045 -546 106 0 1 2 3 1587 1626 1627 1646 1672 1795 690 1338 1705 1782 12 304 340 659 854 1162 1206 833 117 1160 309 1193 91 425 271 293 689 706 1372 1556 1060 5 338 657 896 926 163 1181 28 93 523 258 176 443 18 1500 426 928 577 636 746 136 233 589 805 1255 1606 1172 31 312 1398 441 442 661 642 1064 1696 232 630 803 98 99 206 207 1065 644 96 1004 32 195 621 1797 1313 127 1796 1578 1571 341 1260 427 860 307 881 428 862 1201 259 260 1798 647 1074 558 1400 692 691 329 453 891 1287 1369 1317 43 1302 1428 616 394 392 275 892 395 142 30 1560 21 1470 1656 1262 15 607 1265 1223 882 883 894 1518 930 932 948 941 913 914 852 1230 859 858 0\n1800 570 -1789 -125 -16 1102 2058 1205 1278 -401 85 -107 1206 1045 1967 659 0 1 2 3 1587 1626 1627 1646 1672 1571 12 304 340 854 1162 616 43 111 533 334 117 1160 309 1193 91 425 271 427 5 338 695 163 1181 93 523 258 428 18 1500 426 341 1794 577 636 259 260 589 1255 1606 1172 31 312 307 293 661 736 647 1074 642 1696 630 1201 1302 1428 1313 558 644 392 275 127 1400 142 1578 692 30 1260 691 457 881 329 1404 453 891 1560 892 21 1470 1656 1262 15 607 1265 1223 882 883 894 1518 930 932 948 941 913 914 852 1230 859 858 0\n1801 -125 163 85 -570 534 0 1313 1796 0\n1802 -617 -662 -16 1045 -546 0 1 2 3 1406 1587 1626 1627 1672 1673 1799 690 1338 12 304 659 1162 1705 1782 721 117 522 1160 29 309 1193 323 365 91 425 271 561 40 689 706 1372 5 338 657 1556 559 1060 534 697 1181 50 121 523 555 735 43 111 533 1340 443 18 1500 426 168 577 616 652 746 589 1255 1606 1172 31 312 1398 442 441 342 661 642 1696 630 207 98 99 644 547 621 1004 32 1793 113 334 1548 1516 695 673 1702 1170 740 572 671 747 1800 1801 160 293 335 298 1794 296 306 147 1329 1309 660 145 144 696 683 149 674 1545 1631 528 569 685 1260 1266 749 571 684 1470 453 567 23 329 1547 1544 691 563 529 530 524 30 57 694 378 686 368 606 202 119 1502 122 336 152 118 114 115 324 1276 325 155 0\n1803 -125 -103 -397 -16 85 1205 978 -1283 -570 1045 1206 0 1 2 3 1406 1587 1626 1627 1673 1683 113 334 12 659 1162 1362 1282 721 117 522 1160 29 309 1193 242 323 365 91 425 271 561 1237 201 5 657 216 616 652 43 76 111 533 163 534 697 1181 50 121 523 258 555 735 281 282 18 1500 380 695 168 577 589 1255 1606 1172 31 312 342 661 642 1696 630 1801 644 160 293 1670 335 298 285 296 206 207 147 193 1329 1309 150 195 547 621 145 191 144 188 381 1548 1516 149 194 673 1702 1631 1515 740 572 685 1260 353 1176 747 684 351 1794 354 306 60 660 1271 683 1470 1545 23 569 749 571 453 567 329 1547 1544 691 563 529 530 524 30 57 694 378 686 368 606 202 119 1502 122 336 151 118 114 115 324 1276 325 155 0\n1804 1264 1205 125 596 -16 -801 -103 -668 -397 1206 597 0 1 2 1406 1626 1627 1683 107 330 159 209 12 1160 242 271 1237 201 286 376 691 5 281 282 18 589 1255 1606 1172 642 290 630 99 644 32 1691 0\n1805 -2118 -610 25 -16 290 1967 2058 2069 79 570 0 2 3 1627 1646 1224 12 1232 1566 1565 1212 5 730 1144 1500 1553 312 0\n1806 570 29 -16 -668 -1789 1967 2058 -107 290 -401 163 -125 0 1 2 3 1406 1626 1627 1646 1672 1673 1428 1302 1260 12 340 854 1162 1571 43 971 616 1049 117 1160 309 1193 365 409 91 271 392 881 5 338 390 427 163 1181 28 50 93 258 18 1500 341 168 636 1606 31 307 342 391 275 1201 142 30 57 448 428 259 260 202 1246 647 1074 368 410 378 411 1547 419 891 1664 1543 892 396 1123 1512 1124 1805 21 1470 1656 1262 15 607 1265 1223 882 883 894 1518 930 932 948 941 913 914 852 1230 859 858 0\n1807 -517 -125 -401 -16 -1283 302 -163 1205 1206 85 1045 -1208 0 1 2 1406 1587 1626 1627 1683 293 12 1794 721 117 1160 242 91 271 561 1237 201 5 163 258 281 282 18 1500 589 1255 1606 1172 31 642 1696 630 1670 644 285 207 621 1516 747 673 740 0\n1808 -617 -546 -16 1045 0 1406 1587 1627 1683 375 690 1338 12 405 726 1705 1782 1556 1802 242 271 1237 201 373 689 706 1372 5 100 501 1510 559 1060 436 281 282 443 18 1500 320 746 1606 31 41 159 1334 1284 1696 209 106 509 286 510 1707 290 1804 498 99 334 1362 1282 1004 32 616 111 533 1803 695 1571 1807 1313 1806 127 1578 0\n1809 -519 -517 -515 -17 0 1251 1250 22 1470 1656 1248 17 0\n1810 -617 1045 -517 -16 0 1 2 3 1626 1627 1672 427 860 1084 12 304 340 659 854 1162 1206 1808 726 876 922 1705 1782 398 870 921 1160 309 1193 425 97 1005 5 338 657 896 926 1128 319 679 877 100 564 1009 697 1181 28 50 93 1500 426 928 1129 1567 1141 743 939 735 168 577 636 1038 862 312 441 442 342 98 99 206 207 96 1004 32 195 621 745 1143 1508 940 736 1415 40 932 558 1083 1098 111 971 1340 1288 1719 930 1400 453 1095 1518 696 660 307 1201 1809 315 1136 431 1154 1676 1584 1395 455 1105 345 293 1099 176 1302 974 975 344 1414 967 348 377 355 1088 61 1097 30 1096 868 1033 1557 0\n1811 -617 517 1102 1031 534 163 1045 -1163 546 85 427 1178 1175 0 1 2 3 1571 360 1160 309 1193 1801 1796 1181 50 107 1720 168 1363 1334 342 1340 1298 363 65 357 362 0\n1812 -617 517 1102 125 1031 534 1045 -1163 546 85 427 1178 1175 0 1 2 3 107 1720 1811 1571 360 1160 309 1193 1363 1334 1314 1181 50 1340 1298 168 65 357 342 362 363 0\n1813 588 -163 107 592 0 65 1303 362 357 0\n1814 -617 1045 -16 0 1 2 3 1587 1626 1627 1672 12 304 659 1162 1808 1810 1782 1160 309 1193 91 425 561 5 338 657 319 360 679 306 1571 697 1181 50 523 18 1500 426 1567 660 735 168 577 589 1255 1172 31 312 441 442 342 661 642 630 99 206 207 682 644 32 195 621 364 1811 1812 1813 1340 1288 652 1548 1401 453 569 749 0\n1815 -617 -163 1045 534 85 1102 -107 -125 546 0 1 2 3 1387 1406 1587 1626 1627 1672 1683 319 877 777 835 922 1705 1782 111 1340 1288 293 113 1814 398 921 25 117 305 1160 1193 242 91 479 779 992 97 271 494 1237 201 1567 100 277 501 1009 453 314 871 1715 163 617 697 1181 93 1203 258 480 1053 495 281 282 939 1141 455 431 935 1527 1540 636 427 459 932 1198 317 947 781 31 1520 765 810 785 961 844 1759 589 1255 1172 1606 642 630 1696 1651 644 1670 298 98 1516 285 295 296 96 207 1069 147 193 1329 1309 1726 547 145 191 144 188 1521 1513 1070 149 194 1522 1071 1631 1515 1533 1127 1129 1142 1514 967 24 1742 1523 0\n1816 434 -163 -125 82 0 1 2 1406 1626 1627 1683 117 1160 242 91 1237 201 163 258 281 282 285 301 1670 0\n1817 288 -163 -107 1045 -125 -617 0 1 2 1387 1406 1626 1627 1672 1683 1814 111 1340 293 1705 398 25 117 1160 242 91 479 97 271 494 1237 201 314 163 258 480 495 281 282 431 284 450 1670 1510 1528 1696 300 453 1606 132 455 38 459 1777 317 328 1284 31 444 500 446 372 174 1297 1480 0\n1818 -617 -543 -107 -163 -125 1045 0 1 2 3 1587 1626 316 317 1817 1340 1705 293 1814 1160 29 91 311 31 99 277 163 1181 1816 32 168 577 206 207 195 621 1815 690 1338 1556 1290 689 706 443 746 1744 1728 165 1272 1515 558 167 169 1267 1171 171 590 1268 631 1758 643 644 1596 574 1253 1509 578 580 0\n1819 -617 -163 1045 -125 -107 0 1 2 3 1406 1627 1672 1673 1817 1818 293 111 1340 1814 398 1160 309 1193 365 97 99 314 1203 1181 50 93 523 32 431 427 168 577 459 342 661 455 452 453 443 329 1370 1547 1288 1528 689 706 690 1679 746 691 428 692 259 1400 202 558 368 1728 379 621 207 0\n1820 -617 -163 1045 -107 0 293 1819 1340 1705 1814 1781 1363 1284 444 509 789 1014 1725 0\n1821 -617 1045 664 -546 555 1239 0 1 2 3 1406 1627 1672 1673 375 690 1338 1808 1503 398 1160 309 1193 365 97 746 373 689 314 1203 1181 50 93 523 376 691 431 427 168 577 450 1679 342 661 99 428 692 32 259 1400 202 558 368 1728 379 621 207 0\n1822 182 592 125 -397 0 361 1319 1359 64 358 362 0\n1823 434 143 125 -146 85 -397 0 1 2 3 169 1241 202 1160 29 199 1181 1706 168 171 0\n1824 1756 1675 289 1169 1108 2069 534 1973 283 545 434 -662 0 2 1626 1646 1672 939 1141 442 305 425 426 338 704 915 1144 941 1504 0\n1825 1675 -662 125 428 -397 658 -599 289 1973 283 1756 545 0 1 2 3 1406 1626 1646 1672 1673 207 623 440 939 305 1160 1193 365 425 1181 93 636 428 259 260 202 647 1074 368 1824 311 316 383 1414 1823 32 99 441 426 338 915 941 1650 943 932 1527 0\n1826 -1783 -1725 16 1102 -1778 1045 31 -107 -401 0 1 2 3 1627 940 871 870 907 921 1160 1193 97 935 1181 28 93 1203 953 577 636 932 860 1507 862 930 890 1535 873 919 35 36 22 1202 1470 1271 60 1273 909 908 0\n1827 -617 1045 -107 125 0 1 2 3 1387 1626 1627 330 1283 76 1340 405 777 835 922 1705 1782 1334 1814 398 776 921 25 305 1160 1193 479 779 97 494 1005 41 216 625 100 277 501 1009 1284 209 550 707 314 871 163 697 1181 93 1203 480 495 1006 444 509 1014 1821 1136 935 636 427 1084 1707 1015 319 877 1288 498 1567 1141 939 333 891 96 380 918 1825 196 547 621 1521 1016 1505 1127 1129 1154 1142 1584 1514 1194 1082 1585 1826 1527 1540 932 1198 947 781 1520 765 810 785 961 844 1513 1522 1759 1724 0\n1828 32 34 31 -401 35 427 -107 1102 30 28 22 16 29 0 1627 1683 967 1742 24 1523 0\n1829 -617 1984 -103 0 41 1705 1334 1284 550 1014 1015 0\n1830 -1783 -662 428 -1780 534 283 658 0 1672 207 623 1652 0\n1831 -617 35 427 32 -107 1102 28 22 -2123 1045 546 0 1 2 3 1626 1627 1672 1683 971 1340 589 1255 726 922 1705 1814 1820 1827 319 679 1288 870 921 117 1160 1193 91 425 271 1005 69 201 243 642 564 1009 314 1428 1141 743 1095 163 1172 1203 258 1606 1136 274 1142 630 427 1084 1154 98 1514 644 1584 96 967 1194 1653 1088 1082 1582 1723 1585 1828 0\n1832 -617 1102 32 22 -107 1045 -1780 0 1 2 3 1387 1626 1627 1672 1683 872 1340 777 922 1705 1782 589 1255 1814 1820 1827 398 776 921 25 117 305 1160 1193 91 479 779 992 97 271 494 1005 69 201 243 935 100 501 1009 642 1428 163 534 697 1172 1203 1198 258 480 993 1606 495 1006 947 274 630 427 781 1556 1520 98 644 319 877 1288 765 96 1653 1567 939 785 961 1726 1830 1521 547 1522 1513 1831 1129 1127 1505 1011 1016 1010 1829 39 0\n1833 -617 -1780 22 -662 428 283 -107 16 0 1 2 3 1406 1626 1627 1646 1672 1673 1683 207 623 922 1705 1340 589 1255 305 1160 309 1193 242 365 425 271 1237 69 201 243 440 100 642 1181 1172 50 93 1203 1606 281 282 168 630 427 1696 1651 342 644 428 99 259 260 32 202 647 368 379 1547 1653 1652 442 939 426 877 338 1556 915 949 941 0\n1834 -617 22 -1780 1778 -107 1045 0 1 2 3 1626 1627 1646 1672 1539 1540 405 1705 1782 1814 1820 1827 117 1160 1193 91 271 427 1832 100 1428 163 93 258 1606 621 274 207 623 98 96 1833 436 1681 319 449 1556 428 949 260 647 941 913 914 895 1189 925 928 853 856 1208 1214 1157 1231 9 1212 6 21 15 4 0\n1835 -1645 -1643 6 7 -1694 0 853 856 1214 1157 9 6 4 0\n1836 -1694 7 6 -1643 1653 0 1656 1835 852 859 858 1187 1230 8 1215 4 9 0\n1837 -1694 16 22 327 -125 -1691 7 -1643 85 -478 -474 79 0 1 2 1587 1627 1470 852 233 1252 1160 271 138 1172 1606 232 1696 234 257 81 31 1578 1260 1262 881 1261 607 882 883 894 1836 15 1212 1223 1214 1230 853 858 859 0\n1838 -617 1045 -125 22 662 327 85 1055 130 -478 283 -1780 0 1 2 3 1406 1627 1646 1683 1814 1705 1782 398 870 921 1193 242 97 271 1237 201 243 314 871 1567 1681 93 1203 1606 281 282 431 935 319 320 1679 427 1338 1556 1290 159 1334 1284 428 706 947 443 209 106 259 260 1821 621 286 202 647 329 207 623 291 244 891 949 142 892 941 30 913 914 1837 21 22 1231 35 1518 873 893 0\n1839 -617 1045 -107 -1780 22 0 1 2 1626 1627 922 1705 43 162 1340 1820 1834 1814 1827 921 117 1160 91 97 271 100 216 616 1313 1428 871 90 163 258 1606 127 274 935 256 98 99 96 32 1838 1833 621 947 940 1556 939 877 0\n1840 -662 -1149 283 658 -1174 -1783 -1780 534 -1281 0 1 2 1626 1830 1160 425 621 1582 655 590 1268 1170 643 631 644 0\n1841 -617 503 -103 0 159 1334 1782 209 1365 286 106 0\n1842 -1719 2966 585 586 0 911 912 351 1221 354 60 0\n1843 -1174 -1780 546 16 -599 283 -1149 163 -617 -107 0 1 2 3 1406 1646 1672 1673 319 360 679 877 1288 352 399 1302 726 922 1705 1782 1340 398 907 1160 309 1193 365 1567 1095 392 100 564 1009 1049 1181 28 50 93 1203 1664 939 743 1141 168 390 427 342 391 1840 311 316 401 439 402 428 400 259 260 35 36 202 1074 22 1656 368 1470 15 369 383 1212 1223 1842 1213 705 1144 1145 1514 976 1217 1102 1045 1106 1111 1109 982 64 1360 362 358 0\n1844 16 1175 -2134 598 -401 -107 2091 1045 -96 79 2069 1640 -1694 0 1 2 3 1646 35 36 314 971 870 305 1160 1193 22 1656 1181 28 1203 1470 15 577 860 1212 1223 862 1213 1214 1230 705 853 858 1144 859 1150 868 1514 1557 967 1194 1033 1088 1082 1096 1083 1097 0\n1845 -617 1045 -1780 -107 0 1 2 3 1387 1406 1587 1626 1627 1646 1672 1673 43 76 1340 1814 1705 1827 1839 1820 398 870 921 25 1160 29 309 1193 365 91 479 97 494 216 616 314 871 334 1313 574 1253 1302 163 573 617 1181 50 93 1203 480 495 431 935 380 174 635 576 578 168 577 427 1480 580 342 499 603 498 1402 96 1843 1338 1556 1510 1290 706 947 1679 450 443 1821 1550 621 428 99 329 207 623 259 260 32 891 1095 451 949 202 647 1074 892 38 941 368 30 913 914 915 379 852 657 1844 873 893 1518 1231 21 1470 1836 15 1212 1223 1214 1230 853 858 859 0\n1846 23 16 29 1682 0 2 1260 1262 881 1261 607 882 883 0\n1847 23 -2083 -1653 79 -556 2075 16 1045 -107 -1691 0 1 2 3 971 1095 894 305 1160 1193 1846 1181 28 1203 656 577 860 1083 862 1097 868 1096 1033 584 1323 1328 863 866 867 0\n1848 1713 2966 -107 1045 -580 16 1206 -1653 -401 -1789 34 -125 -783 -668 1205 -556 23 -1283 13 0 1 2 3 1387 1626 1627 1672 967 976 1194 1217 314 352 43 616 1049 891 1095 1213 398 870 907 25 1160 309 1193 479 97 494 1088 1102 1082 1045 431 892 705 163 1181 50 1203 480 495 1847 450 168 1084 30 99 342 38 61 32 451 500 355 207 31 1842 621 1744 317 1106 1585 1111 1109 982 978 1318 1104 361 0\n1849 -617 1045 -546 -107 2966 23 13 -2129 0 1 2 3 1627 1672 690 1338 1808 910 1705 1782 1827 1820 1340 1845 398 921 1160 1193 97 1005 689 706 1372 314 1556 1510 176 1302 1313 1181 93 1550 443 1136 431 344 174 347 636 932 1821 746 348 1480 930 329 1518 1848 1514 1149 1150 621 30 207 38 451 0\n1850 -2128 588 -401 2966 2091 16 543 -2129 13 -599 -595 0 1 2 3 383 1049 1213 352 1145 907 1160 309 1193 1842 705 1514 1181 50 976 1217 168 1102 1045 342 1106 369 1111 1109 982 64 1360 362 358 0\n1851 -617 1045 23 13 -107 2966 -2129 0 1 2 3 1387 1406 1626 1627 1673 1683 1814 1242 76 1849 922 1705 1827 1820 1340 1845 398 921 25 305 1160 1193 365 479 494 1005 314 203 319 360 877 1288 100 1009 334 1302 1313 216 625 163 697 1181 93 1203 480 495 1136 368 1141 939 891 1095 174 380 636 932 1084 918 1850 1480 931 1527 316 499 1128 311 498 1129 1146 1004 623 1143 621 1514 1826 1154 1194 1584 1082 1585 0\n1852 -617 -482 -661 658 654 0 2 3 1626 1672 260 1186 1782 305 1193 425 338 93 426 428 1679 1398 1681 0\n1853 -617 1045 -107 -96 0 1 2 3 1627 1646 35 36 1814 1845 398 1160 1193 97 22 1656 314 1203 1181 93 1470 15 431 427 636 932 1212 1223 931 1851 1213 1852 705 1074 1144 0\n1854 -617 1045 -107 0 1 2 3 43 1340 1853 1814 1845 870 1160 1193 616 871 1181 93 873 636 932 930 1518 893 892 891 329 445 1370 1288 1821 706 0\n1855 -617 1045 -546 0 1338 1854 1782 706 1372 1287 443 329 1821 0\n1856 -284 790 635 664 596 -661 0 1 2 1406 1626 1627 1672 1683 98 498 25 1160 409 479 1237 201 450 163 480 504 505 446 507 328 502 39 0\n1857 -617 -428 -2125 0 1 2 1387 1626 1627 547 602 621 777 922 1705 776 25 305 1160 992 1005 1855 1009 534 697 993 1006 319 1141 1142 1129 1127 1505 1011 1016 1010 1829 39 0\n1858 -284 290 664 -661 635 0 1 2 1387 1406 1626 1627 1683 498 501 398 25 1160 409 479 494 1237 201 1856 163 480 495 504 505 372 499 507 174 502 1480 39 1297 0\n1859 -617 1045 283 0 1 2 3 1387 1406 1626 1627 1672 1814 1854 1855 405 777 876 922 1705 1782 398 921 25 305 1160 1193 479 779 97 494 1005 314 871 1236 1203 40 101 969 319 877 501 163 697 1181 28 93 480 495 1136 935 410 390 427 860 1084 1567 1089 939 879 168 577 636 391 862 880 1640 1518 311 930 932 1830 1726 547 621 1857 1521 1581 947 1607 1514 1540 1520 1129 1194 1198 765 1154 1082 781 785 961 1584 1642 1513 1522 1585 1727 0\n1860 -617 1045 0 1 2 1406 1626 1627 1683 1814 1859 405 1705 398 25 1160 409 479 97 1237 201 314 96 501 163 480 504 505 431 498 1858 507 444 502 1284 39 0\n1861 -2128 -662 534 434 543 2069 1108 0 1 2 1626 1646 1672 442 305 1160 425 426 697 338 704 1144 1145 1146 1607 1129 0\n1862 434 556 -401 -661 -595 -107 0 1 2 3 1672 1547 1528 1160 309 1193 451 1181 50 38 168 57 342 378 0\n1863 -2128 634 -125 -107 16 2069 543 -595 -643 -617 0 1 2 1627 1646 43 76 1340 334 314 352 399 1860 398 907 97 216 1049 380 431 602 383 207 1862 420 1095 421 423 400 35 36 22 1656 1470 15 1212 1223 1213 1842 705 1144 1145 1850 1514 361 976 1217 1318 1102 1045 982 1106 1109 1111 0\n1864 -617 103 0 1 2 3 1406 1626 1627 1672 1673 1683 39 320 405 922 1705 1782 1860 398 25 1160 1193 365 409 479 97 1237 201 1567 100 501 1009 602 163 1181 28 93 480 504 505 502 1141 207 623 168 508 507 31 498 317 1500 96 439 5 12 314 1236 1203 431 410 390 427 391 428 1779 259 260 202 1074 368 411 1861 311 401 1863 40 1640 1290 1753 443 0\n1865 -617 106 16 555 0 1 2 3 1387 1406 1627 1672 1683 314 1236 405 922 1705 1782 1860 1864 398 1160 1193 409 97 494 1237 201 431 410 100 1009 602 41 1334 1284 1181 28 93 1203 495 504 505 207 623 209 444 509 168 390 427 1858 510 391 96 515 38 57 1709 319 877 1640 1567 311 440 428 260 647 1074 1824 0\n1866 -617 107 0 1 2 1626 1672 40 101 405 726 1705 1782 1860 1864 305 425 602 41 1334 1284 1282 207 209 509 330 510 1865 12 1162 5 338 1500 426 312 442 436 1681 319 375 690 1338 373 689 1804 0\n1867 -617 -16 0 1 2 1406 1587 1626 1627 1672 1683 12 304 1162 1814 405 726 1705 1782 1864 1866 117 1160 242 91 425 271 1237 201 5 338 602 100 501 1060 41 1334 1841 1284 1340 163 258 281 282 18 1500 426 207 209 509 1606 31 312 1603 1707 510 290 285 442 498 99 436 1681 1004 32 319 375 690 1338 1556 373 689 1804 1670 1313 1801 127 1806 1578 0\n1868 -1237 -1789 29 79 -1691 1169 16 570 0 1 2 3 1646 705 1565 1160 1193 1213 21 1181 93 1212 1470 636 15 1846 894 1518 930 932 948 941 913 914 1836 0\n1869 -1694 1653 -1643 7 0 2 852 1470 1836 15 1212 1223 1214 1230 853 858 859 0\n1870 -29 -335 336 0 2 3 1587 116 1263 117 29 1193 118 119 121 133 122 0\n1871 -617 662 0 1 2 3 1406 1626 1627 1646 1672 1673 1683 405 1705 1782 1860 1864 1866 1867 398 117 1160 79 309 1193 242 365 91 97 1237 201 243 1681 1567 602 1334 1284 43 76 1340 314 1203 163 573 1181 28 50 93 121 258 281 282 319 207 623 707 444 216 616 431 427 860 168 577 636 1556 1550 451 1858 450 1679 862 342 224 38 96 99 428 30 57 132 32 259 260 1709 300 202 647 1074 329 330 244 368 333 891 972 246 379 380 892 1620 382 1035 1474 1870 1868 1144 1150 1514 1194 963 1264 1021 1029 1386 1037 1036 1033 1557 868 1518 930 932 949 941 913 914 1231 1869 21 0\n1872 -617 -1789 -7 0 1 2 3 1387 1406 1626 1627 1646 1672 1673 1683 21 22 405 1705 1782 1860 1864 1866 1867 1871 398 117 305 1160 79 309 1193 242 365 409 91 425 97 494 1237 201 243 1224 1216 35 1060 602 41 1334 1284 43 111 1340 314 399 1236 1203 163 573 697 1181 28 50 93 121 258 495 281 504 282 505 1226 400 207 623 209 444 509 216 431 410 427 860 168 577 636 648 1858 510 862 342 224 96 1004 515 440 38 428 30 57 132 259 260 300 202 1074 244 368 411 1862 378 420 453 421 423 401 311 442 426 338 915 941 948 932 930 931 1518 1128 868 1129 1557 1660 1563 1033 1510 1709 1194 450 330 963 99 972 1021 32 246 1620 1035 1474 1036 1870 1037 1264 1386 1029 0\n1873 -617 125 0 1 2 3 1387 1406 1627 1683 330 405 922 1705 1860 1864 1866 1867 1871 398 1193 409 97 494 1237 201 100 1009 602 41 1334 1284 76 1340 314 1203 495 504 505 207 209 444 509 216 431 427 1858 510 96 515 38 57 1709 319 877 1288 1825 333 380 0\n1874 -617 546 0 1 2 3 1406 1627 1672 1673 319 877 405 922 1705 1860 1864 1866 1867 1871 1873 398 1193 365 409 97 100 1009 602 1284 314 1236 1203 93 1141 207 623 444 431 410 427 1858 96 440 428 259 260 202 647 1074 368 411 1824 311 316 401 1863 0\n1875 -617 0 1 2 3 1406 1626 1627 1646 1672 1683 405 1705 1860 1864 1866 1867 1873 1874 398 117 1160 79 1193 242 91 97 1237 201 243 602 1334 1284 43 1340 314 1203 1510 1556 163 1181 93 121 258 281 282 207 623 444 616 431 427 451 450 1679 1872 168 636 1858 38 99 428 1470 224 96 30 57 132 32 259 260 1709 300 202 647 329 244 891 246 892 1620 1474 1870 1846 894 1518 930 932 949 941 913 914 1869 0\n1876 -1720 1653 0 913 914 1518 1231 1869 21 0\n1877 -22 1789 490 -1635 -1780 -1782 1517 0 1 2 3 1626 1875 794 1253 1524 1160 779 261 903 824 1181 837 636 1602 838 0\n1878 1438 33 1221 29 777 2024 22 34 32 16 1354 978 834 167 1158 79 0 2 3 1626 1627 1683 1875 1194 1193 425 779 717 775 901 920 1082 1198 1203 737 1100 781 427 1084 1572 1573 1526 0\n1879 -778 397 805 0 1875 487 488 516 1367 1346 518 517 519 0\n1880 1789 1684 490 -577 0 916 1372 946 944 0\n1881 -22 -1635 -1634 1517 283 0 1 2 3 1626 794 1253 1160 779 261 824 1181 837 636 838 842 840 763 761 0\n1882 471 355 -125 -401 0 147 1329 1354 240 238 241 0\n1883 471 598 -125 336 1664 506 -107 -401 1855 0 1 2 1882 963 972 1557 117 1160 1035 1474 1033 573 1870 1036 1021 1264 1037 1029 1386 0\n1884 -1700 -80 1077 1704 -1778 1158 0 1875 30 57 901 920 1569 0\n1885 434 401 -1778 -1782 1158 283 80 -1280 -517 -661 -1279 0 1 2 3 1672 1875 38 530 620 390 427 721 1160 1193 717 920 451 742 1181 523 1537 618 636 715 718 902 736 719 933 558 938 527 1270 99 722 32 723 724 0\n1886 1108 598 -577 16 283 336 -125 1169 -107 79 -401 2069 -1691 570 434 -474 554 490 1684 0 1 2 3 1406 1626 1627 1646 1672 1683 1875 373 1372 1562 1880 314 1571 398 117 1160 79 1193 242 91 97 1237 201 443 431 860 163 1181 28 93 121 258 281 282 446 168 577 636 862 300 450 224 99 32 246 1882 1474 1870 1868 1144 1150 1514 1194 1883 868 1518 1876 930 941 932 949 0\n1887 1719 13 577 543 80 2038 2091 -580 16 -1778 1158 2058 0 1 2 3 1627 1875 699 902 1213 314 352 871 907 921 305 1160 1193 97 1005 901 920 1133 933 705 1136 935 697 1203 1137 938 1084 1607 1514 99 1129 976 1217 32 1102 1045 1593 1106 1100 1111 1041 1109 1343 983 0\n1888 -29 -2082 79 2080 2075 0 2 3 656 1263 305 1193 1083 1022 964 1087 1085 0\n1889 -490 99 401 434 -661 0 1672 1875 294 1345 460 451 110 455 1537 452 1373 0\n1890 -490 920 -1782 1102 -2127 -665 -661 0 1 2 1387 1627 1672 1875 452 951 1151 294 651 1079 1345 776 305 1160 1005 110 297 1019 697 1006 455 952 1153 459 1154 317 1129 31 1127 1684 1505 1014 1366 1285 1016 550 41 1015 0\n1891 -490 99 107 16 0 1 2 3 1627 1875 1341 314 871 1345 398 921 1160 309 1193 97 1005 1136 935 1181 523 431 577 1889 661 207 547 602 621 1890 443 1291 1373 690 1287 689 706 329 691 746 692 1728 1400 558 0\n1892 -490 -428 16 1205 1206 1239 0 1 2 3 1626 1627 1875 547 602 621 314 871 568 1345 398 921 522 1160 309 1193 91 97 1005 1136 935 570 534 1181 523 555 431 1890 577 443 661 746 1728 558 1267 1400 1702 692 572 691 571 330 113 0\n1893 -490 99 -107 434 -661 0 1672 460 111 294 1889 451 455 1528 453 0\n1894 -490 -506 0 1 2 1406 1626 1627 1683 1875 1696 1345 398 921 117 1160 242 91 97 271 1005 1237 201 1606 163 258 281 282 18 300 5 132 12 38 314 871 1891 1136 431 935 1893 207 547 621 1890 1291 1373 690 689 706 1892 0\n1895 -490 -428 -1782 16 -661 0 1 1627 1875 314 1345 1894 547 621 921 1005 1136 1431 1890 707 1291 1373 690 689 1892 0\n1896 -490 -661 -16 1045 1102 0 1 2 3 1626 1875 12 304 1162 294 1345 1894 1160 29 309 1193 425 5 338 110 1420 1431 1181 523 18 426 112 113 209 1335 577 589 1255 1172 1676 106 444 509 42 330 41 328 661 642 630 455 510 644 452 1291 1373 375 690 373 689 446 1804 691 725 692 1348 1400 612 579 1430 580 0\n1897 -490 -661 -428 0 1 1627 602 621 921 97 1896 871 1895 935 0\n1898 -490 -661 -16 0 1 2 3 1387 1406 1626 1627 1672 1673 1683 1875 12 304 1162 1897 294 1345 1894 398 1160 29 309 1193 242 365 409 425 271 494 1237 69 201 5 338 207 110 1420 1431 1181 50 495 281 504 282 505 18 1500 426 112 113 209 1335 168 1606 312 1676 106 444 509 42 330 41 73 159 328 342 455 510 286 452 515 290 1291 1373 38 99 375 373 1611 32 376 427 379 1571 368 202 49 51 1654 72 1314 1796 0\n1899 -490 -661 22 0 1 2 3 1387 1406 1627 1672 1673 1683 1875 1897 1898 294 1345 1894 398 921 305 1160 1193 409 494 1005 1237 201 207 623 314 1203 110 1420 1431 1623 697 495 504 505 1136 427 112 113 209 1335 1129 444 509 330 41 328 1611 510 346 699 1373 514 452 498 455 96 459 316 311 1665 1662 0\n1900 -490 -661 0 1 2 3 1387 1406 1587 1626 1627 1646 1672 1673 1683 1875 1897 1898 1899 294 651 1079 1345 1894 398 833 305 1160 29 94 1193 242 409 425 271 494 1237 201 207 1203 166 1253 1238 110 1019 1420 1431 163 1181 495 281 504 282 505 427 167 170 261 200 112 113 209 830 1335 168 636 171 106 444 509 789 330 41 159 328 1611 510 286 1373 514 515 452 951 1151 498 38 455 952 1153 96 30 1676 289 426 263 338 259 260 915 202 647 1706 941 32 954 99 1540 450 804 1198 1687 446 841 781 834 372 838 1352 174 1314 818 1306 176 847 173 849 178 141 180 179 0\n1901 -665 993 -397 125 1031 -1163 296 -1984 -1277 534 -657 2072 1172 1986 504 302 0 1 2 3 1627 1672 452 1151 721 1160 29 561 455 749 1153 1181 458 577 207 621 1693 750 580 740 579 673 1267 0\n1902 1053 -1207 124 -428 -397 296 1031 -1163 0 1 2 3 602 621 1160 29 309 1193 1430 1181 523 577 661 580 692 579 1400 0\n1903 -490 0 1 2 3 1387 1406 1626 1627 1672 1673 1683 1875 294 651 1079 1345 1894 1900 398 305 1160 29 309 1193 242 365 409 425 97 271 494 1237 69 201 110 297 570 1019 1420 1431 1625 431 697 1181 50 495 281 504 282 505 113 209 550 1335 106 444 509 1014 314 168 42 330 41 73 159 328 510 1015 12 659 1162 342 286 514 5 735 338 498 18 1500 426 96 589 1255 1172 1606 312 642 630 290 644 99 1901 32 1291 1373 375 690 373 689 446 1804 376 691 725 1348 612 1902 207 379 515 368 38 202 57 49 1671 51 427 1654 1571 72 1314 1796 0\n1904 570 -515 -16 0 1 1571 340 1162 338 341 307 1201 1809 0\n1905 434 -570 -495 506 -125 82 534 0 1 2 1406 1626 1627 1683 1816 1801 117 1160 242 91 1237 201 1313 32 163 258 281 282 174 99 285 274 1458 0\n1906 288 500 1417 163 82 506 -495 0 1 2 1406 1626 1627 1683 266 117 1160 242 91 1237 201 163 258 281 282 274 290 1455 174 1639 267 0\n1907 434 -474 125 85 -158 0 1 2 3 247 89 1160 79 1193 1181 121 168 224 246 255 1432 252 0\n1908 662 -149 163 434 -495 -223 0 1406 1627 1683 404 1302 85 242 1237 69 201 101 103 281 104 282 436 1443 320 0\n1909 662 434 534 163 506 -570 -495 82 0 1 2 3 1406 1626 1627 1683 1905 117 1160 29 1193 242 91 1237 69 201 243 42 107 768 163 50 258 281 282 285 1906 99 32 1796 72 1907 1455 244 291 202 142 49 51 1908 1298 41 73 1654 0\n1910 -149 -80 199 124 296 -103 0 1683 41 73 69 1654 0\n1911 434 -541 0 1 2 3 1406 1626 1627 1672 1683 314 315 117 305 1160 29 1193 242 91 425 271 1237 201 243 12 1162 1904 163 50 258 281 282 5 338 18 1500 1603 426 1606 31 312 1905 442 285 42 107 1909 1314 72 1454 290 291 99 142 32 1907 244 202 49 51 1910 146 1298 1594 237 277 279 0\n1912 434 103 283 -158 506 85 0 1 2 3 1406 1626 1627 1672 1683 146 320 1298 1594 117 1160 79 1193 242 91 1237 201 243 237 404 100 277 163 1181 93 121 258 281 282 436 279 168 440 285 224 31 1500 5 12 1203 427 428 259 202 244 1907 246 113 1492 1541 147 1329 241 240 0\n1913 434 -163 85 506 158 0 1 2 3 1406 1627 1683 1875 1903 347 293 1314 1911 398 1160 79 1193 242 97 243 393 265 429 113 1816 431 1181 93 121 298 31 168 296 317 1500 224 147 1329 1309 432 5 240 236 12 241 1203 246 427 244 428 202 259 0\n1914 434 -103 -163 283 -125 167 596 506 658 0 1 1627 1672 1673 113 1816 1911 1282 293 398 97 298 31 431 111 297 317 1284 459 444 455 453 329 1288 1671 0\n1915 434 -158 -80 85 125 -103 0 2 3 1406 1683 42 107 1907 72 29 1193 242 243 1910 244 50 51 202 49 0\n1916 434 -163 85 -80 283 506 0 2 3 57 1913 1193 372 1912 1915 1816 1914 31 427 1500 1203 5 12 0\n1917 471 303 158 506 -324 0 236 1541 1306 147 240 241 0\n1918 465 1405 -1700 283 355 -125 -80 471 598 0 1 2 3 1627 1875 1903 30 57 1882 1620 833 1160 1193 271 832 901 920 639 620 1570 826 1181 902 839 636 1569 1540 804 1198 841 781 1881 842 233 1172 838 232 261 234 137 0\n1919 543 1897 577 29 -107 16 -2127 336 2013 0 1 2 3 1627 1875 1903 666 699 672 721 117 1160 309 1193 561 717 920 639 1060 1133 737 740 573 1181 523 1203 1137 741 577 636 427 1514 736 661 1194 558 963 1264 1400 1021 1029 675 1386 1037 1036 1033 584 1323 668 664 0\n1920 2013 598 -125 -103 283 79 336 405 16 434 543 -404 29 167 400 158 0 1 2 3 1406 1587 1627 1673 1683 1875 1903 328 1297 1282 314 334 972 347 398 921 1160 29 309 1193 242 365 97 1005 243 393 265 344 43 76 1136 431 429 163 1181 50 93 1203 348 1919 432 168 427 689 706 916 1372 1339 1570 428 342 443 944 690 886 216 616 1547 259 260 349 746 946 380 891 202 647 1074 892 368 244 1886 383 623 1414 1744 169 165 171 167 180 0\n1921 1405 16 -125 336 283 405 -80 543 434 242 506 85 0 1 2 3 1406 1627 1673 1683 1875 1903 113 972 30 57 1916 314 672 398 721 833 921 117 1160 79 309 760 1193 242 365 97 271 561 1005 243 393 717 832 920 265 639 1060 176 1313 1136 431 740 573 1181 50 93 121 523 1203 127 174 229 347 168 577 618 636 427 860 429 342 224 797 661 900 432 428 259 202 368 244 378 245 1917 1579 173 1501 1870 178 235 1918 1035 1920 1335 700 826 1133 737 839 1137 741 1514 736 1194 558 963 1264 1400 1021 1029 675 1386 1037 1036 1033 584 1325 1326 1784 798 800 1323 801 1341 802 620 1570 1506 902 781 1884 1540 804 841 1881 842 233 1172 838 232 261 234 137 0\n1922 -404 -22 405 0 1 2 3 1587 166 1253 1160 29 170 163 1181 167 168 180 171 0\n1923 324 98 405 242 400 455 396 0 1 2 3 173 225 1160 29 79 1193 178 230 1181 121 1922 168 183 233 1172 224 232 235 234 137 138 170 1252 171 1470 1411 23 0\n1924 98 405 163 85 125 -474 242 434 0 1 2 3 176 1907 1160 79 1193 174 229 1181 121 1923 168 236 1308 1306 224 147 240 246 241 0\n1925 434 -83 405 283 85 -80 336 506 0 1 2 3 1406 1627 1672 1683 1875 37 81 317 764 1500 1911 1916 398 1193 242 97 243 5 431 93 12 459 1203 1921 427 1924 244 202 259 428 432 439 1680 0\n1926 434 506 125 -158 -80 283 85 0 1912 1915 0\n1927 32 626 397 125 22 16 30 29 34 167 2080 85 1255 79 -1251 1221 396 28 0 1 2 1406 1626 1627 1683 1875 1903 826 1363 1194 25 1160 409 479 1237 201 393 717 901 920 753 959 620 1042 1082 163 480 504 505 1574 1100 1573 521 24 1879 483 1511 490 1592 0\n1928 -35 725 0 1 3 473 1167 461 472 474 0\n1929 -29 158 85 82 163 0 1587 1631 1554 127 129 130 123 124 143 1308 1306 147 145 149 0\n1930 -1251 28 1077 555 22 2024 -397 29 2080 -2123 658 -1700 -80 434 664 85 707 0 1 2 3 1406 1626 1627 1672 1673 1683 1875 1903 209 1335 1365 30 57 525 1911 398 921 1160 1193 365 409 425 97 1237 201 717 901 920 639 1060 41 73 328 509 431 1181 93 504 505 477 510 1611 636 512 699 718 902 1424 737 1133 1100 933 1569 475 1572 1134 1527 1540 1575 476 1514 932 872 478 1194 935 1928 1082 936 1573 874 24 397 1574 0\n1931 -1780 29 397 125 22 34 577 32 16 167 2080 85 30 79 -1251 396 28 0 1 1627 1875 1903 699 718 902 872 1927 921 97 920 639 933 935 397 936 874 0\n1932 434 555 -577 664 283 658 167 0 1672 1673 1875 373 1339 1671 0\n1933 28 -1251 125 1077 22 664 2024 85 2080 -1700 -80 396 283 434 658 -2123 29 0 1 2 3 1626 1627 1875 1903 330 466 30 57 525 1160 1193 425 717 920 639 1060 1930 1932 1181 93 700 902 636 737 1133 1884 1572 1134 1527 1540 1575 1514 932 1931 0\n1934 -664 28 1077 396 22 85 -1251 2080 125 -2123 658 -1700 -80 29 0 1 2 3 1626 1627 1875 1903 443 444 30 57 525 1160 1193 425 717 920 639 1060 1372 1365 1181 93 699 902 636 737 1133 1884 1572 1134 1527 1540 1575 1514 932 1931 0\n1935 434 29 125 534 1077 22 28 85 283 506 -80 0 1 2 3 1406 1626 1627 1646 1672 1683 1875 1903 1256 554 1911 330 466 1926 1916 1623 30 57 525 398 921 305 1160 1193 365 409 425 97 1005 1237 201 393 717 920 265 639 1060 778 1136 431 174 347 1796 697 1181 50 93 523 504 505 429 1571 1129 618 390 427 860 1084 715 900 1934 1933 1932 1041 1042 699 902 1648 616 1341 1370 1363 737 1133 1884 1155 1154 43 111 1283 453 891 209 1365 1572 1134 1540 1575 621 892 41 73 1662 509 1514 623 477 1144 510 1257 704 1565 512 979 338 21 1424 988 426 1470 475 430 1846 476 428 894 478 259 260 1876 1928 1823 647 941 1272 1667 24 1523 0\n1936 -1237 32 449 22 35 16 30 29 28 34 125 85 -397 434 -660 79 570 0 1 2 3 1626 1627 1683 704 705 1565 1571 305 1193 425 338 1213 21 427 93 426 1212 430 15 428 1656 259 1823 1272 24 222 1164 1209 221 78 223 0\n1937 32 16 125 22 167 29 30 35 79 577 -2107 -2123 2069 449 28 85 -397 434 -660 570 0 2 1627 1646 1683 1875 1903 699 718 1571 901 920 1060 1133 1084 1134 1514 1194 1936 1082 1144 1155 1648 1041 1100 1117 1573 1118 24 1523 0\n1938 35 16 125 2069 1877 -397 -2123 79 554 570 29 28 22 30 -1691 -2107 167 449 85 434 -660 0 1 2 3 1627 1646 1672 1673 1875 1903 314 871 330 1365 1571 685 1260 398 870 1160 1193 97 864 920 639 1060 431 444 427 860 1084 881 1261 1181 28 93 964 1611 882 577 636 699 902 1937 862 1133 933 1540 1134 934 1514 932 1194 930 1264 1518 1029 894 868 1091 883 1846 606 1470 1022 21 22 1085 1565 35 1144 873 1155 893 1648 601 1364 608 1092 1094 1093 687 688 866 1327 867 584 0\n1939 1004 1682 1680 -519 0 607 1265 883 882 0\n1940 434 405 125 -80 1877 283 1967 336 -495 85 0 1 2 3 1406 1626 1627 1646 1672 1673 1683 1875 1903 330 466 768 1911 30 57 525 1696 1925 398 305 1160 79 309 1193 365 409 425 97 1237 201 393 717 920 265 639 1060 431 1916 1926 31 312 697 1181 28 50 93 121 964 504 505 176 229 347 1929 1796 1641 1643 1639 1935 168 636 1038 429 1260 1571 1623 1612 230 620 342 224 881 390 427 1129 231 616 1049 1341 1363 391 43 971 1283 209 550 1365 41 73 328 444 509 1014 1316 1015 477 1611 510 1017 699 902 1370 512 1658 737 1133 933 891 1664 1424 1572 1134 892 396 475 1512 476 1115 478 1116 1928 1938 340 387 1162 1575 338 712 934 426 341 932 430 457 307 930 428 1518 259 894 202 1246 1939 368 410 1262 379 411 1470 419 21 1543 1216 1232 1228 1565 1123 730 1144 1124 1549 1553 997 1166 1561 1056 0\n1941 434 -34 -1778 22 577 534 -80 283 506 29 570 0 1 2 3 1627 1646 1672 1875 1903 346 699 902 1260 1623 30 57 1911 975 1571 398 921 305 1160 1193 97 1005 901 920 639 1060 1133 933 881 1136 431 427 860 1084 697 1181 50 93 934 1129 618 636 1038 932 1134 900 1099 930 1514 1884 1518 340 1162 1415 620 1098 338 616 1341 1370 1101 341 43 111 453 891 1100 307 1662 892 1041 894 1648 1939 1155 1262 1144 1470 1565 21 0\n1942 2111 2076 25 -610 -517 0 1646 1228 1232 1229 730 1045 1122 0\n1943 1653 1169 79 -1789 0 1 2 3 1646 1518 1876 1160 1193 930 941 1181 93 948 636 932 0\n1944 -2118 -610 -16 1955 2050 79 -2123 534 1967 2069 570 29 1682 0 1 2 1646 1903 340 387 1162 1571 1260 338 712 881 341 307 1939 1262 1470 21 1565 1144 1564 1132 1131 1113 1942 1114 1126 0\n1945 570 -34 -577 283 85 -125 -2123 82 336 79 534 1967 434 163 0 1 2 3 1406 1627 1672 1673 1683 1875 1903 373 916 1372 1562 1339 997 1166 1313 1571 1911 398 921 1160 309 1193 242 365 409 97 1005 243 393 443 944 327 886 1056 1929 390 427 1136 431 1181 28 50 93 446 1611 946 168 449 329 342 391 428 891 1369 1664 1287 259 260 616 1049 396 43 971 202 1246 647 1074 1512 892 368 244 410 1943 894 379 411 419 1543 1123 1124 1944 1886 1514 623 1149 621 0\n1946 434 -34 22 85 570 283 506 534 -125 -80 336 82 1967 0 1 2 1875 1903 1623 30 1816 305 1160 920 1060 1313 697 1929 1129 1945 699 1941 1133 1134 1514 1575 0\n1947 471 598 -125 336 -401 1664 506 1855 0 1875 1341 1883 0\n1948 598 -1700 401 -1778 -80 0 1875 620 640 30 57 1570 901 920 1569 902 0\n1949 434 1855 -16 -125 336 506 -80 2125 85 -1700 658 -660 -1655 0 1 2 3 1406 1626 1673 1683 1875 1903 304 1162 1575 30 1160 79 309 1193 242 365 425 243 920 639 338 1181 50 93 121 426 168 636 430 342 224 428 259 260 202 647 368 244 379 246 1948 1947 868 1518 1943 930 1524 932 903 934 933 0\n1950 500 355 -401 -125 0 278 1329 1354 145 238 279 0\n1951 332 577 -401 -1655 79 -1778 0 1 2 3 1875 1903 902 1370 584 1328 1160 1193 864 920 639 933 866 1181 93 934 867 636 932 868 930 1518 0\n1952 434 332 -577 -1655 658 79 283 0 1 2 3 1627 1672 1673 1875 1903 373 916 1372 1339 584 1911 398 1193 97 864 443 944 327 886 431 93 446 1611 946 449 329 428 1328 260 866 647 867 1943 868 0\n1953 1522 28 0 2 1626 1256 773 1259 778 566 787 0\n1954 -28 167 163 82 85 158 0 2 3 1587 45 1258 46 29 1193 47 48 50 51 67 58 1618 0\n1955 434 34 -1522 -401 29 22 -1655 336 -125 506 -80 -1700 85 2024 658 -615 283 500 0 1 2 3 1626 1627 1875 1903 1194 1623 113 972 1670 30 57 525 1911 1950 921 25 117 305 1160 1193 479 1005 393 864 920 265 559 639 753 1060 963 1264 1313 1136 296 1035 163 573 697 1181 93 964 480 1021 1029 174 347 298 1129 1038 1386 429 292 1037 489 1036 490 1033 491 584 1952 699 718 1370 1951 1133 1117 1328 1664 1540 1597 866 396 1198 1949 867 1512 781 868 1115 1116 1118 1523 1878 774 1337 1368 1524 767 788 1943 790 647 791 557 782 0\n1956 -35 32 -783 -1843 79 0 1 2 1626 483 1511 25 1160 479 1592 163 480 0\n1957 -659 -1251 401 34 2024 85 79 -33 -660 -661 0 1875 1679 432 620 717 920 1537 316 718 397 1574 0\n1958 434 2024 22 -1843 85 79 34 -1251 658 -660 -783 28 401 30 29 16 31 1778 0 1 2 3 1406 1627 1673 1683 1875 1527 1540 620 640 1911 871 398 921 1160 309 1193 365 97 717 920 1956 431 935 1181 50 93 24 168 636 932 1957 342 428 259 202 368 379 1570 718 902 1574 933 397 936 874 0\n1959 434 -495 -503 0 1 2 3 1406 1626 1627 1672 1673 1683 1875 1903 1696 1911 398 25 46 117 305 1160 1193 242 409 91 425 479 97 1237 201 393 717 901 920 265 639 753 1060 431 163 534 697 1181 28 50 523 258 480 281 504 282 505 168 577 618 290 291 98 99 141 142 96 1004 32 966 131 179 30 57 525 1916 1925 1940 521 1313 31 312 972 174 347 1929 1641 1905 1954 285 429 1946 1623 1571 1256 548 1953 1194 1129 390 427 860 1084 772 1257 963 1082 715 391 862 900 979 973 980 985 1668 1041 1955 620 1362 700 826 1879 737 1133 1100 959 490 1572 1135 1573 1949 1958 1569 902 1372 1339 1369 443 327 329 1611 0\n1960 434 517 -495 163 0 1 2 3 1626 1672 1571 1696 305 1160 1193 425 1181 1203 1185 12 338 5 426 1500 31 312 442 1909 0\n1961 570 -34 -16 -125 -577 506 434 0 1 1627 1672 1875 1903 12 373 1372 1339 1911 398 97 5 443 327 431 18 1500 446 31 312 451 450 38 98 99 132 96 1004 32 1946 0\n1962 434 -495 -577 0 1 2 3 1406 1627 1672 1673 1683 1875 1903 373 916 1372 1562 1339 1696 1911 398 921 1160 79 309 1193 242 365 97 1005 243 443 944 327 886 1136 431 1181 28 50 93 121 446 946 168 577 451 1679 450 342 224 38 98 99 30 57 132 96 32 1916 1960 427 860 1611 428 862 329 330 259 260 1952 333 891 1287 1369 202 647 1074 615 43 76 216 368 244 1943 892 380 379 382 246 868 1883 1194 1961 1514 1886 1149 623 621 0\n1963 500 493 163 -495 82 158 0 1696 174 266 1458 267 768 1639 0\n1964 16 -495 83 570 85 79 434 0 1 2 3 1406 1626 1627 1683 1875 1903 31 312 1962 1959 1571 1696 25 46 117 1160 1193 242 409 91 425 479 1237 201 393 717 901 920 265 639 753 346 699 902 390 427 860 1084 163 534 1181 28 50 523 258 480 281 504 282 505 429 737 168 577 618 285 521 391 862 715 900 1455 174 1913 1963 1929 274 275 98 99 141 142 96 1004 966 131 179 57 525 1940 1641 1954 1572 972 1946 1256 548 1953 1194 772 1257 963 1082 979 973 980 985 1668 1041 1955 1100 620 1362 1573 1884 826 1879 959 490 1958 0\n1965 465 317 0 1 2 3 137 1253 1160 233 1172 234 232 0\n1966 543 -125 577 79 2069 16 -2127 570 -401 -595 163 471 -335 0 1 2 3 1406 1627 1646 1875 1903 216 1341 1882 314 352 399 1236 346 699 1370 1571 266 334 972 398 907 305 1160 1193 409 97 393 901 920 1060 43 76 1035 431 410 429 1133 420 427 1084 697 1181 93 380 432 1137 421 1038 383 428 1607 1514 1414 259 1129 976 974 202 1102 1099 411 1103 1100 1041 1648 1155 1154 1144 621 705 1565 207 1213 21 1212 15 1656 36 400 424 38 132 1870 1919 0\n1967 543 -125 163 577 85 98 570 16 -2127 471 2069 79 -595 242 506 0 1 2 3 1626 1627 1875 1903 176 1313 113 672 699 1571 721 1160 79 1193 561 717 639 127 174 229 1917 740 737 427 1181 121 1579 1923 1501 741 168 618 636 1966 179 736 224 1362 593 558 235 1267 1171 1965 590 1268 631 578 643 644 1485 626 0\n1968 434 543 577 506 85 -125 79 570 98 16 242 0 1 2 3 1406 1627 1673 1683 1875 1903 113 1911 346 1571 398 921 1160 79 1193 242 365 97 1005 243 393 265 1136 431 429 427 1181 93 121 432 168 428 224 259 260 202 1074 368 244 246 1967 293 1913 298 1492 296 236 147 1329 241 240 0\n1969 471 -324 158 163 0 236 1308 1306 147 240 241 0\n1970 434 79 -495 570 85 16 0 1 2 3 1406 1626 1627 1683 1875 1903 1571 314 672 1962 1696 1964 398 721 1160 29 79 1193 242 97 561 243 393 717 265 639 427 431 740 346 699 37 81 317 1181 93 121 429 737 1968 168 618 636 432 741 224 428 736 259 558 202 1267 1171 244 590 1268 631 246 1907 643 644 229 1913 176 1969 1924 225 179 230 593 235 1965 170 578 1239 171 626 200 1433 1706 0\n1971 503 288 -495 0 1 2 1406 1626 1627 1683 1903 1696 117 1160 242 91 1237 201 265 163 258 281 282 274 284 1455 174 267 1458 225 1314 236 1308 1306 278 145 279 0\n1972 434 -324 158 658 85 -660 163 0 1 2 3 1406 1626 1627 1683 236 1308 1306 1911 1969 398 117 1160 79 1193 242 91 97 1237 201 243 278 145 431 163 1181 93 121 258 281 282 279 168 285 224 31 246 317 244 432 202 428 259 0\n1973 -659 434 -495 158 0 1 2 1626 1627 1875 1903 347 1696 1959 1911 398 305 425 97 393 265 429 1971 431 432 98 99 316 317 96 32 311 433 1913 1796 38 30 430 1964 426 1162 338 0\n1974 434 158 -495 -16 0 1 2 3 1406 1626 1627 1672 1683 1875 1903 12 304 854 1162 1206 347 1696 1959 1962 1911 398 921 117 1160 1193 242 91 425 97 1005 1237 201 393 920 265 1060 5 338 896 926 1128 429 1971 699 1136 431 163 697 1181 28 50 258 281 282 18 1500 426 928 1129 98 99 1133 577 618 31 312 1597 96 1004 32 966 285 435 442 1913 38 1909 1963 1960 1929 132 1941 275 427 860 1194 141 862 900 1949 179 1940 0\n1975 434 -495 16 80 -595 163 -493 0 1 2 3 1626 1627 1875 1903 38 142 314 352 399 672 871 176 1960 1959 1962 398 721 921 117 1160 1193 91 97 561 393 717 920 639 1060 431 740 935 390 1971 346 699 902 163 1181 28 93 258 98 99 737 933 168 636 275 96 32 937 391 31 932 317 1527 1885 216 1049 1341 1862 76 1302 333 1095 1664 380 344 403 383 348 400 35 36 22 1656 1470 15 1212 1223 1887 1842 0\n1976 434 158 -495 0 1 2 3 1406 1627 1673 1683 1875 1903 174 347 1973 1974 1696 1959 1160 309 1193 85 365 1237 69 243 393 265 429 1971 1181 50 93 1203 103 104 99 168 427 32 342 428 1913 259 176 1972 202 225 368 267 1975 30 57 1970 349 1796 348 311 312 343 344 316 37 81 1310 1297 1302 361 1450 0\n1977 434 -495 0 1 2 1406 1626 1627 1672 1683 1696 1959 1976 1911 398 117 1160 242 91 97 1237 201 1971 208 1455 431 163 258 281 282 98 99 285 96 32 31 1912 317 159 459 286 106 454 1284 1315 110 292 455 0\n1978 434 -500 85 506 -158 -163 98 0 1 2 3 1387 1406 1626 1627 1683 208 1977 293 398 117 1160 94 242 409 91 271 494 1237 201 243 1606 163 258 495 281 504 282 505 1253 284 283 261 98 263 96 259 1912 1916 202 41 38 244 515 1907 510 113 509 298 1284 297 0\n1979 -659 543 658 -661 0 1672 1875 439 432 459 1680 0\n1980 434 -158 -125 85 506 -163 98 0 1978 1670 0\n1981 434 504 670 -595 -401 0 1 1627 1875 1341 1911 398 97 111 431 455 1862 453 0\n1982 98 -163 -158 434 -125 471 543 0 1 2 3 1406 1626 1627 1672 1673 1683 1875 1903 293 1816 1911 1977 398 721 117 1160 79 1193 242 365 91 97 271 561 1237 201 717 639 31 431 1606 163 617 1181 93 258 281 282 1500 459 574 1253 618 636 5 635 578 12 626 672 1203 740 427 1979 428 259 202 368 1981 620 1362 619 628 700 1410 737 627 741 641 736 558 1267 1171 590 1268 631 643 644 646 99 32 1980 1409 300 593 131 0\n1983 471 -163 -158 543 434 98 0 1 2 3 1406 1627 1672 1673 1683 1875 1903 293 1982 247 1911 1977 398 921 305 1160 79 1193 242 365 97 271 1005 243 920 639 1060 89 1432 1136 431 1606 697 1181 93 121 252 459 18 168 636 5 224 12 871 1203 935 427 1979 428 259 202 368 244 1981 1907 254 32 132 99 38 450 1537 699 902 1133 933 1137 938 1607 1527 1129 932 1139 937 1008 96 0\n1984 288 543 99 577 -1782 -2127 0 1 2 3 1875 1903 699 902 305 1160 1193 920 639 1060 1133 933 697 1181 93 1137 938 636 1607 1527 1129 932 1139 937 1008 96 0\n1985 434 -83 -158 0 1 2 3 1406 1627 1672 1683 1875 1903 37 81 317 1500 247 372 1911 398 921 1160 79 1193 242 97 1005 243 5 1136 431 1181 93 121 12 168 871 1203 224 935 427 1979 428 259 202 244 245 1983 1313 89 1432 1907 252 32 254 99 132 450 38 1984 1372 1339 443 327 446 0\n1986 668 -577 0 1875 1903 373 1372 1339 443 327 446 0\n1987 288 -1632 596 -1782 -661 0 1 1627 1672 1875 1903 450 833 271 832 920 639 1986 902 933 938 1540 804 841 843 839 826 1335 1365 328 444 446 0\n1988 434 -158 0 1 2 3 1406 1626 1627 1683 372 1985 1911 1977 398 921 117 1160 94 242 91 779 97 271 1237 201 243 31 431 1606 163 824 258 281 282 301 285 18 794 1253 1455 5 837 261 12 871 935 1987 98 99 96 32 289 263 259 202 244 1907 1816 1313 0\n1989 434 -163 85 -1279 -1781 283 0 1 2 3 1406 1626 1627 1672 1673 1683 1875 1903 293 1911 1977 1988 398 721 921 117 1160 1193 242 365 91 97 271 561 1237 201 393 265 639 431 1606 347 1314 1913 163 1181 93 258 281 282 18 429 1816 300 636 5 31 132 12 317 38 672 871 1203 459 432 740 935 427 428 937 259 932 202 1527 368 1885 1981 0\n1990 434 80 1967 85 577 283 0 1 2 3 1406 1627 1672 1673 1875 1903 38 346 699 902 1911 1977 398 721 921 305 1160 1193 365 97 271 561 1005 393 717 920 265 639 1060 429 737 1133 933 1136 431 1606 697 1181 28 93 1989 1138 433 460 18 168 636 176 1607 5 1129 12 1140 352 399 672 871 1203 311 740 935 390 427 316 937 391 428 932 259 1527 202 1885 368 216 1049 1341 1370 76 111 1302 333 1095 1404 380 344 403 383 348 400 35 36 22 1656 1470 15 1212 1223 1887 1842 0\n1991 1034 434 85 577 -599 79 506 98 543 242 167 0 1 2 3 1406 1626 1627 1673 1683 1875 1903 1911 1977 1988 1913 346 699 398 721 921 1160 29 79 1193 242 365 97 271 561 1005 243 393 717 265 639 1136 431 1606 429 737 1181 93 121 18 1253 1238 432 168 618 636 5 170 578 200 224 12 171 626 672 1203 740 427 741 428 736 259 260 558 202 1074 1267 1171 368 244 590 1268 631 382 245 643 644 1967 1433 1706 0\n1992 434 599 -595 -401 0 1 1627 1875 216 1341 1911 398 97 76 431 380 1862 333 0\n1993 434 577 -288 0 1 2 3 1406 1587 1626 1627 1673 1683 1875 1903 98 99 346 699 902 1977 1988 117 1160 29 79 94 1193 242 365 91 425 271 1237 201 243 393 717 920 265 639 96 1004 32 429 737 933 1606 174 163 1181 121 258 281 282 1990 1989 18 166 1253 1238 168 618 30 57 132 525 176 5 167 170 261 578 200 224 300 12 171 626 1203 427 1572 1972 590 1268 1170 173 225 643 631 178 267 644 181 1922 268 31 179 263 37 81 317 593 259 1991 202 368 244 204 1992 245 1485 1699 1362 0\n1994 434 577 0 1 2 3 1387 1406 1626 1627 1646 1683 1875 1903 346 902 1993 1911 1977 398 833 921 305 1160 94 1193 242 409 425 779 97 271 494 1237 201 393 832 920 265 639 429 933 431 1606 824 1181 93 495 281 504 282 505 434 18 794 1253 636 426 5 837 261 338 12 915 871 935 938 1527 1540 932 804 1198 841 781 843 1877 839 947 826 621 209 1335 1365 623 41 159 106 509 286 510 514 498 96 289 949 263 941 260 647 0\n1995 434 0 1 2 3 1406 1626 1627 1672 1673 1683 1875 1903 1911 1977 1994 398 921 117 1160 79 309 1193 242 365 91 97 271 1005 1237 201 243 1136 431 1606 916 1372 1562 1339 1986 163 1181 28 50 93 121 258 281 282 18 443 944 327 886 451 1679 450 168 577 5 946 38 98 99 342 224 12 30 57 132 96 32 1203 300 427 860 1932 428 862 329 330 259 260 1952 333 891 1369 1287 202 647 1074 615 216 43 76 368 244 1943 892 380 379 246 868 382 1886 1883 623 1194 621 1514 1149 0\n1996 -22 -125 -1283 -401 0 1 2 3 1587 1626 1995 18 574 1253 1160 29 91 207 5 578 573 617 1181 602 621 12 576 635 577 1728 580 558 603 1267 1171 1402 590 1268 631 655 643 644 0\n1997 16 -397 -1283 -107 1877 597 -1653 -556 1239 1206 -401 -2134 1205 -1789 0 1 2 3 1627 1875 1995 314 352 871 891 1095 43 616 1049 870 907 921 1160 1193 1005 207 1136 892 697 1181 1203 602 621 1744 893 1038 1084 1149 339 1272 873 1514 974 35 967 976 1194 1099 22 1088 1102 1082 1470 1847 1098 30 1110 61 1109 1108 983 1107 1343 1092 1364 0\n1998 659 -125 -397 -16 -1283 85 1206 -1789 1967 1205 1278 0 1875 1903 1995 1362 1335 559 1060 207 1341 602 621 1803 1800 0\n1999 817 -1789 -397 1239 1877 -1283 -2134 1206 597 1205 -125 85 1967 659 0 1 2 3 1627 1875 1995 1267 1400 1335 1362 721 921 1160 309 1193 97 561 207 673 1282 1181 93 523 602 621 740 577 636 747 661 1998 692 871 691 935 329 947 1997 932 1518 930 0\n2000 659 -125 -397 85 1877 1205 1967 1206 -1789 -2134 597 -1283 0 1 2 1587 1626 1627 1995 707 1999 1362 721 1160 91 561 207 558 1996 621 1728 589 1255 1172 12 1998 642 630 5 747 644 1500 740 31 673 1516 0\n2001 -595 -125 -1279 85 -577 1967 659 -16 283 -783 0 1 2 3 1387 1626 1627 1875 1903 1995 12 659 334 689 916 1372 1339 398 25 1160 309 1193 425 479 494 1060 207 5 944 690 886 163 697 1181 50 480 495 602 621 1500 946 735 168 31 312 342 500 739 38 57 378 1570 216 1341 76 1800 380 382 0\n2002 -595 659 -125 1967 85 -577 283 1877 0 1 2 3 1387 1626 1627 1672 1683 1875 1903 1995 689 706 916 1372 1562 1339 398 870 921 25 305 1160 309 1193 479 97 494 1005 69 201 243 393 717 920 639 1060 206 207 443 944 375 690 886 163 697 1181 28 93 523 480 495 195 602 621 946 746 2000 577 636 520 175 700 1879 661 737 1133 490 2001 314 871 1728 1203 1136 935 558 860 1149 947 1267 1400 1171 862 1607 1514 932 590 1268 692 631 1129 967 1194 930 1527 643 691 644 1088 1082 1518 953 329 891 1287 1369 43 1507 616 1996 892 890 1653 873 1140 35 38 22 30 1470 1847 0\n2003 -595 -661 -577 0 1 2 3 1626 1672 1875 1903 1995 373 689 706 1372 1339 1986 450 833 117 305 1160 309 1193 425 992 393 832 265 1060 207 443 375 690 1679 98 99 617 1181 50 523 1053 602 621 746 96 1004 32 966 168 577 2002 342 661 42 107 330 691 376 692 378 1400 57 558 38 142 1728 12 659 1162 5 338 657 18 1500 426 136 589 1255 1172 31 312 435 642 1064 630 429 1065 644 347 1068 208 1061 619 1335 1365 1902 41 509 612 510 1348 1690 725 0\n2004 1201 -1207 125 -397 1031 -1163 0 1995 42 107 1718 207 1902 612 0\n2005 158 85 534 125 -570 0 1314 1796 0\n2006 549 -149 125 -2063 85 -570 534 82 1201 1031 -1163 1206 1205 0 1 2 1626 1875 1903 42 107 330 2005 117 1160 992 832 1060 691 72 617 1053 2004 619 1061 1068 142 1910 320 1298 1283 318 40 321 0\n2007 -661 -577 0 1 2 3 1406 1587 1626 1672 1673 1683 1875 1903 1995 689 706 916 1372 1562 1339 1986 2003 450 833 117 1160 29 309 1193 323 365 992 832 1060 206 207 443 944 375 690 886 1679 368 98 99 617 1181 28 50 93 121 523 1053 150 195 602 946 746 202 203 1004 32 966 577 49 120 259 1242 661 51 310 122 428 1470 427 23 306 1571 1502 1203 1185 322 12 659 657 5 660 18 1500 682 136 589 1255 1596 1172 31 312 642 1064 630 1065 644 2006 113 334 2000 1801 619 160 293 1061 298 1068 296 142 147 1329 1309 30 145 144 149 152 118 114 115 324 1276 155 325 336 335 43 40 1282 1303 320 318 321 0\n2008 -80 351 1704 -1778 82 -495 107 -125 0 1 2 3 1875 1903 1995 1341 1282 30 57 1160 1193 901 920 265 639 207 620 1181 50 1569 602 618 900 1786 861 1506 0\n2009 670 -125 577 1178 1175 -1778 504 82 -495 -80 506 0 1 2 3 1903 1995 525 666 902 113 1160 309 760 1193 639 207 298 1181 50 121 523 602 296 577 618 147 1329 797 661 811 2008 111 455 453 1370 585 620 1884 900 860 861 306 1506 660 813 669 812 668 807 664 0\n2010 -661 -125 -16 534 1967 85 0 1 2 3 1587 1626 1627 1875 1903 1995 12 304 340 659 854 1162 1206 2007 1160 1193 91 425 271 393 920 265 639 1060 206 207 5 338 657 896 926 346 902 1181 50 93 933 195 621 18 1500 426 928 429 618 636 589 1255 1606 1596 1172 31 435 1676 642 630 38 644 30 2009 934 430 293 932 1313 1929 1801 930 1260 1571 341 1518 881 427 860 307 428 900 259 260 1884 1074 620 616 1341 1370 43 453 891 1664 892 1560 894 21 1939 1470 1262 0\n2011 34 33 2024 1221 777 29 -1780 79 16 834 167 -1781 0 1 2 3 1626 1627 1683 1875 1903 1995 1194 934 871 833 921 1193 425 779 97 271 717 775 901 920 559 639 753 207 1082 1539 1540 935 737 1100 621 427 1084 804 1198 947 1573 1572 841 781 1524 1877 1526 0\n2012 16 29 79 -401 777 -107 2024 34 834 167 577 0 1 2 3 1626 1875 1903 1995 616 1370 314 871 43 967 1194 699 902 870 1160 1193 425 717 920 639 206 207 891 1088 1082 1181 93 1203 737 933 195 602 621 892 636 427 1572 1742 1523 2011 932 930 1518 1847 893 1470 873 22 35 0\n2013 -2127 99 534 -2126 1967 0 1 2 1140 1138 305 1160 1607 697 1129 0\n2014 -1251 598 401 85 1255 -1700 -1778 -1263 0 1875 620 1948 717 719 530 724 0\n2015 288 -661 0 1 2 3 1406 1626 1627 1683 1875 1903 1995 2007 833 921 305 1160 1193 242 425 97 271 1237 201 393 920 265 639 207 346 902 1181 93 281 282 621 429 933 636 434 426 338 1162 871 935 938 1527 1540 932 804 1198 947 841 781 1877 1606 290 1971 0\n2016 -586 543 -599 658 -661 0 2 3 1406 1673 1979 383 1193 365 368 93 202 428 259 0\n2017 794 783 158 290 0 174 501 1480 404 1297 502 39 0\n2018 801 290 435 -103 0 41 1284 510 509 0\n2019 794 801 290 783 0 501 2017 208 2018 39 1298 502 404 0\n2020 801 -290 -158 506 0 208 1594 297 41 510 509 112 1315 298 292 0\n2021 -777 79 506 0 1 2 1406 1626 1627 1683 1875 1903 1995 25 1160 409 479 1237 201 393 206 163 480 504 505 195 491 512 521 503 2019 2020 174 490 489 1879 1316 1365 0\n2022 1778 283 85 577 1967 0 1 2 3 1627 1875 1903 1995 1527 1539 1540 666 699 718 902 833 921 305 1160 1193 97 271 1005 717 864 920 639 1060 206 207 390 1084 804 872 1198 1133 933 697 1181 93 523 195 621 841 935 781 618 636 932 937 715 947 936 38 1877 874 30 57 525 1596 1610 311 397 2021 1129 1135 1575 314 1514 1136 1194 1154 1082 1648 1026 1041 1086 1888 2011 1574 620 1341 2012 0\n2023 -1691 16 -1653 79 2075 -556 -107 1880 0 1 1995 314 871 870 207 1088 602 1847 893 1470 873 22 35 0\n2024 -661 -401 79 158 -2108 34 0 1 2 3 1626 1875 1903 616 1341 2007 2015 967 1194 305 1160 1193 425 393 920 639 43 111 902 1370 98 99 1082 1181 28 93 964 933 891 96 1004 32 168 636 1038 892 2022 934 932 930 1518 2023 12 1162 1534 5 338 1118 1500 426 1116 312 1676 1115 2010 1404 1512 2005 396 1571 391 390 0\n2025 -661 158 517 0 2 3 1571 2015 1193 98 99 1203 1004 32 12 5 1500 312 2010 2005 0\n2026 -661 125 -16 158 0 1 2 3 1626 1627 1875 1903 1995 12 304 340 854 1162 1206 2007 2015 347 2025 921 1160 1193 425 1005 393 901 920 265 639 1060 207 5 338 896 926 1128 699 718 902 98 99 429 860 1084 697 1181 50 621 1500 426 928 1129 1133 1004 32 618 1038 312 900 435 1135 2005 38 1415 1904 30 57 1884 1098 315 620 1136 1154 1648 1041 1117 1100 2024 1101 975 1099 0\n2027 -2127 -2125 -1781 -2126 -1778 1967 0 1 2 3 1138 1597 305 1160 1193 38 697 1181 93 30 1129 636 934 1128 932 931 0\n2028 -661 -125 -16 0 12 2015 5 98 99 1500 1004 32 312 2010 0\n2029 -534 1914 -661 0 1 2 3 1627 1875 1903 1995 311 312 2007 2015 721 907 921 305 1160 309 1193 561 1005 717 901 920 639 1060 206 207 316 1500 699 718 902 98 99 697 1181 50 523 195 621 5 737 1133 933 96 1004 32 168 618 636 1038 12 2022 342 314 352 672 1203 1136 1102 740 390 427 860 1084 2027 741 715 900 1607 736 1129 558 1154 527 1270 1648 722 1041 723 1100 1103 1099 974 1414 2016 377 2014 216 1341 1370 76 333 380 0\n2030 16 -1778 577 1880 2075 534 1967 0 1 2 3 1627 1875 1903 314 699 902 921 1160 1193 1005 920 639 1060 1136 1133 933 1181 50 93 1203 2013 618 636 860 38 900 30 1884 934 620 932 616 1341 1370 930 43 891 1518 892 2023 0\n2031 -613 577 -401 79 670 167 0 1 2 3 1875 1341 1370 346 1160 309 1193 393 111 453 1181 28 50 1404 455 168 396 293 342 391 176 1302 390 344 1571 348 349 0\n2032 -80 401 -1163 296 555 124 1187 1704 1178 1175 -1778 1031 0 1 2 3 1995 585 620 640 525 1160 309 1193 207 1884 1181 50 523 602 577 618 661 900 860 306 660 682 669 668 662 663 664 676 1349 531 681 679 680 690 1322 612 1347 687 1902 691 0\n2033 34 -661 199 0 1 2 3 1406 1626 1627 1673 1875 1903 1995 967 976 1194 2007 2015 921 305 1160 29 1193 365 425 1005 393 920 265 206 207 2029 1082 346 666 718 902 98 99 697 1181 50 964 195 621 429 96 1004 32 1038 2022 2030 12 659 1162 1206 1534 2028 5 338 657 1128 42 107 330 18 426 1129 589 1255 1172 456 435 642 630 38 644 30 57 2032 216 1341 1370 2031 76 1283 333 1512 1910 380 1115 51 1116 49 1118 202 1117 368 1041 382 1648 1904 1154 315 1136 0\n2034 -1997 2050 -401 -16 -661 0 1 2 1626 1875 1903 1995 12 2028 1341 1363 833 1160 207 5 970 1283 609 1601 602 621 18 159 1031 136 1255 1172 1032 1064 803 1028 1065 1027 1078 1057 1254 1059 1000 0\n2035 16 -34 -1778 -1781 1967 -2126 0 1 1627 314 1514 921 1005 1136 2027 0\n2036 -661 -34 0 1 2 3 1626 1875 1903 1024 1166 2007 2015 305 1160 965 425 393 920 265 639 1060 1023 1056 346 666 699 902 98 99 933 1025 429 1133 96 1004 32 2022 2035 12 659 1162 2028 2034 5 338 657 42 107 330 18 1500 426 589 1255 1172 312 435 642 630 38 644 2032 0\n2037 -661 0 2 2007 2015 2036 98 99 967 976 1194 2033 96 1004 32 2029 1082 72 2022 2030 2028 2026 0\n2038 397 577 401 0 1 2 3 1387 1626 1627 1875 1995 2037 666 902 175 585 620 640 398 25 1160 309 1193 479 97 494 393 206 207 431 163 1181 50 523 480 495 195 602 314 577 618 520 12 659 854 1162 1206 661 1879 5 657 896 926 490 1500 928 31 500 38 525 1884 900 860 306 660 682 669 668 662 663 676 1349 1347 531 680 681 0\n2039 -1537 -1550 -125 1055 0 1 1627 1903 1995 2037 769 398 97 271 265 207 431 602 314 823 12 822 5 161 162 18 1500 1329 1282 1606 31 1786 0\n2040 -1187 -125 401 0 1 2 3 1387 1406 1587 1626 1627 1673 1683 1875 1903 1995 2037 665 666 667 585 640 1362 1369 1570 113 398 833 870 25 117 1160 29 94 309 1193 323 365 91 479 779 97 271 494 393 832 864 206 207 431 326 916 1372 1339 1326 175 826 329 163 824 1181 28 50 121 258 480 495 150 195 602 314 315 944 327 886 615 839 168 577 520 12 1904 946 331 342 1879 5 490 18 1500 499 805 1596 1172 31 312 498 841 803 500 96 38 1577 30 57 378 368 202 203 120 259 1242 310 122 263 1470 332 261 21 22 23 137 1224 35 806 1226 2039 648 1506 1943 861 862 868 867 865 884 1374 888 889 890 873 872 795 837 843 99 32 1801 293 298 296 147 1329 1309 145 144 149 151 118 114 115 324 1276 325 155 0\n2041 -125 401 0 1 2 3 1387 1626 1627 1875 1995 2037 585 640 2040 1362 398 25 1160 309 1193 425 479 97 494 393 717 206 207 431 175 700 2038 163 697 1181 523 480 495 195 602 314 737 689 1339 1369 577 636 520 12 659 1162 690 329 661 1879 5 735 657 691 692 490 1500 1400 499 31 312 558 498 500 96 38 739 525 736 427 306 660 682 669 668 662 663 676 1349 1347 531 680 681 0\n2042 -125 -401 0 1 2 3 1406 1587 1626 1627 1673 1683 1875 1903 1995 2037 216 652 1341 113 334 398 117 522 1160 29 309 1193 242 323 365 91 425 97 271 561 1237 201 559 206 207 431 43 76 534 697 1181 50 121 523 555 281 282 150 195 547 602 621 314 315 380 168 577 12 659 1162 1904 381 342 661 5 735 657 18 1500 589 1255 1606 1596 1172 31 312 642 1651 630 99 644 32 1548 1801 1516 160 293 1702 335 298 572 296 147 193 1329 1309 145 191 144 188 149 194 1631 1515 685 1260 353 1176 684 351 354 60 1271 1470 22 23 1251 306 660 682 1545 569 749 571 453 567 329 1370 1288 1547 1544 689 690 563 691 529 530 524 30 57 694 378 686 368 606 202 119 1502 122 336 151 118 114 115 324 1276 325 155 0\n2043 -125 0 2042 2041 0\n2044 397 973 -158 -598 0 1 2 3 1387 1406 1626 1627 1673 1875 1903 1995 2037 2043 175 700 72 398 25 1160 29 309 1193 365 425 479 97 494 393 717 639 206 431 42 107 737 163 697 1181 28 50 480 495 150 195 314 168 636 520 12 659 342 1879 5 735 490 1500 499 31 312 498 500 96 38 739 57 736 378 427 368 202 49 120 1502 51 310 322 1910 320 1298 1283 318 40 321 0\n2045 -577 401 -158 0 1 2 3 1626 1627 1875 1903 1995 2037 2043 373 689 1339 1986 1570 208 398 1160 29 309 1193 97 207 431 42 107 330 375 690 1181 523 602 621 314 691 577 12 661 5 692 18 1400 589 1255 1172 558 579 642 630 2044 580 644 1335 1365 1430 41 509 612 510 1348 1804 725 0\n2046 401 -158 0 1 2 3 1626 1627 1875 1903 1995 2037 2043 208 372 2045 398 833 1160 29 309 965 1193 97 206 207 431 42 330 970 2038 1181 50 195 621 314 315 624 1601 168 1038 12 1904 342 5 363 18 1822 136 183 1255 1172 210 374 1064 827 212 1047 376 1065 377 1078 1414 169 171 213 1413 1039 1040 1048 1044 1043 1057 1174 1254 1056 1000 1059 0\n2047 158 0 1 2 1626 1627 1903 2037 2043 174 1314 398 117 1160 91 97 271 265 431 768 163 258 314 315 12 1904 5 18 1500 1606 31 312 1639 2005 267 32 274 99 0\n2048 0 1 2 3 1626 1627 1875 1903 1995 2037 2043 2047 398 833 1160 29 309 965 1193 97 206 207 431 42 330 970 208 372 2046 1181 50 195 621 314 315 1363 168 1038 12 1904 624 1601 342 5 363 18 1822 136 183 1255 1172 210 374 1064 827 212 1047 376 1065 377 1078 1414 169 171 213 1413 1039 1040 1048 1044 1043 1057 1174 1254 1056 1000 1059 0\n" [
    sorted0 s,
    sorted1 s,
    sorted2 s,
    upperCases s,
    lowerCases s,
    up00 s,
    up01 s,
    up02 s,
    up10 s,
    down10 s,
    up11 s,
    down11 s,
    up12 s,
    down12 s,
    up20 s,
    down20 s,
    up21 s,
    down21 s,
    up22 s,
    down22 s,
    up30 s,
    up31 s,
    up32 s,
    Obstruction.complete s,
    cut1n s.v 136 72 136 rfl,
    cut1p s.v 136 208 128 rfl,
    cut2p s.v 136 208 192 rfl,
    cut1n s.v 208 72 208 rfl,
    cut1n s.v 208 136 208 rfl,
    greenClause s.h 72 72 rfl,
    redClause s.h 136 136 rfl,
    redClause s.h 208 208 rfl,
    cut1p s.v 72 136 64 rfl,
    cut2p s.v 72 136 128 rfl,
    cut1p s.v 72 208 64 rfl,
    cut2p s.v 72 208 192 rfl,
    greenClause s.h 136 136 rfl,
    redClause s.h 72 72 rfl,
    cut1p s.w 72 136 72 rfl,
    cut1p s.w 72 208 72 rfl,
    cut1n s.w 136 72 136 rfl,
    cut1p s.w 136 208 136 rfl,
    cut1n s.w 208 72 208 rfl,
    cut1n s.w 208 136 208 rfl,
    cut2n s.v 136 11 10 rfl,
    cut2n s.v 136 76 72 rfl,
    accept s.v 136 11 76 208,
    cut2n s.v 208 11 10 rfl,
    cut2n s.v 208 11 9 rfl,
    cut2n s.v 208 76 72 rfl,
    accept s.v 208 11 76 136,
    cut1p s.w 11 76 11 rfl,
    cut1p s.w 11 76 9 rfl,
    cut1p s.w 11 136 9 rfl,
    cut1p s.w 11 208 9 rfl,
    accept s.w 11 76 136 208,
    greenClause s.h 76 72 rfl,
    seen3 (match2301 s.v s.w s.h 11 76 136 208 (s.stay 3 4 0 0 rfl)),
    cut1p s.v 76 208 76 rfl,
    cut2p s.v 76 208 192 rfl,
    redClause s.h 76 72 rfl,
    cut1n s.w 76 11 76 rfl,
    cut1p s.w 76 136 76 rfl,
    cut1p s.w 76 208 76 rfl,
    cut1p s.w 76 208 72 rfl,
    accept s.w 76 11 136 208,
    seen01 (match2310 s.v s.w s.h 11 76 136 208 (s.stay 3 4 0 0 rfl)),
    cut2p s.v 11 76 72 rfl,
    cut1p s.v 11 136 9 rfl,
    cut1p s.v 11 208 11 rfl,
    accept s.v 11 76 136 208,
    cut2n s.w 136 11 9 rfl,
    cut2n s.w 136 76 72 rfl,
    accept s.w 136 11 76 208,
    seen3 (match0321 s.v s.w s.h 11 76 136 208 (s.stay 3 4 0 0 rfl)),
    cut2n s.w 208 76 72 rfl,
    cut1n s.v 140 72 136 rfl,
    cut2p s.v 140 208 192 rfl,
    cut2n s.v 208 140 136 rfl,
    accept s.v 208 11 72 140,
    greenClause s.h 140 136 rfl,
    cut2n s.w 72 11 9 rfl,
    cut2p s.w 72 140 136 rfl,
    accept s.w 72 11 140 208,
    cut1p s.v 11 72 9 rfl,
    cut2p s.v 11 140 136 rfl,
    accept s.v 11 72 140 208,
    seen3 (match0312 s.v s.w s.h 11 72 140 208 (s.stay 3 0 4 0 rfl)),
    cut1p s.w 140 208 136 rfl,
    cut2n s.w 208 140 136 rfl,
    cut1p s.v 136 212 136 rfl,
    cut1n s.v 212 11 208 rfl,
    cut1n s.v 212 72 208 rfl,
    cut1n s.v 212 136 208 rfl,
    accept s.v 212 11 72 136,
    redClause s.h 212 212 rfl,
    cut1p s.v 72 212 72 rfl,
    greenClause s.h 212 212 rfl,
    greenClause s.h 212 208 rfl,
    cut1p s.w 72 212 72 rfl,
    cut2p s.w 72 212 208 rfl,
    accept s.w 72 11 136 212,
    cut1p s.v 11 212 9 rfl,
    accept s.v 11 72 136 212,
    seen3 (match0312 s.v s.w s.h 11 72 136 212 (s.stay 3 0 0 4 rfl)),
    cut1p s.w 136 212 136 rfl,
    cut2p s.w 136 212 208 rfl,
    accept s.w 136 11 72 212,
    seen3 (match0321 s.v s.w s.h 11 72 136 212 (s.stay 3 0 0 4 rfl)),
    cut1n s.w 212 72 212 rfl,
    cut1n s.w 212 72 208 rfl,
    cut1n s.w 212 136 212 rfl,
    cut1n s.w 212 136 208 rfl,
    cut1n s.v 136 13 136 rfl,
    cut1n s.v 136 13 128 rfl,
    cut2n s.v 136 13 12 rfl,
    cut2n s.v 136 74 72 rfl,
    accept s.v 136 13 74 208,
    cut2n s.v 208 13 12 rfl,
    cut2n s.v 208 13 9 rfl,
    cut2n s.v 208 74 72 rfl,
    accept s.v 208 13 74 136,
    cut1p s.w 13 74 13 rfl,
    cut1p s.w 13 74 9 rfl,
    cut2p s.w 13 74 72 rfl,
    cut1p s.w 13 136 13 rfl,
    cut1p s.w 13 136 9 rfl,
    cut1p s.w 13 208 13 rfl,
    cut1p s.w 13 208 9 rfl,
    accept s.w 13 74 136 208,
    greenClause s.h 74 74 rfl,
    greenClause s.h 74 72 rfl,
    seen3 (match2301 s.v s.w s.h 13 74 136 208 (s.stay 5 2 0 0 rfl)),
    seen01 (match2301 s.v s.w s.h 13 74 136 208 (s.stay 5 2 0 0 rfl)),
    cut2n s.v 74 13 9 rfl,
    cut1p s.v 74 136 74 rfl,
    cut1p s.v 74 208 74 rfl,
    cut2p s.v 74 208 192 rfl,
    accept s.v 74 13 136 208,
    seen3 (match1302 s.v s.w s.h 13 74 136 208 (s.stay 5 2 0 0 rfl)),
    redClause s.h 74 74 rfl,
    redClause s.h 74 72 rfl,
    cut1n s.w 74 13 74 rfl,
    cut2n s.w 74 13 9 rfl,
    cut1p s.w 74 136 74 rfl,
    cut1p s.w 74 136 72 rfl,
    cut1p s.w 74 208 74 rfl,
    cut1p s.w 74 208 72 rfl,
    accept s.w 74 13 136 208,
    greenClause s.h 13 9 rfl,
    seen3 (match2310 s.v s.w s.h 13 74 136 208 (s.stay 5 2 0 0 rfl)),
    seen01 (match2310 s.v s.w s.h 13 74 136 208 (s.stay 5 2 0 0 rfl)),
    cut2p s.v 13 74 72 rfl,
    cut1p s.v 13 136 9 rfl,
    cut1p s.v 13 208 13 rfl,
    accept s.v 13 74 136 208,
    seen3 (match0312 s.v s.w s.h 13 74 136 208 (s.stay 5 2 0 0 rfl)),
    cut1n s.w 136 74 136 rfl,
    cut2n s.w 136 74 72 rfl,
    cut2n s.w 208 13 9 rfl,
    cut1n s.w 208 74 208 rfl,
    cut2n s.w 208 74 72 rfl,
    cut2n s.v 136 9 8 rfl,
    cut1n s.v 136 78 128 rfl,
    cut2n s.v 136 78 76 rfl,
    cut2n s.v 136 78 74 rfl,
    accept s.v 136 9 78 208,
    cut2n s.v 208 9 8 rfl,
    cut2n s.v 208 78 76 rfl,
    cut2n s.v 208 78 74 rfl,
    accept s.v 208 9 78 136,
    cut1p s.w 9 78 9 rfl,
    cut2p s.w 9 78 74 rfl,
    cut1p s.w 9 136 9 rfl,
    cut1p s.w 9 136 8 rfl,
    cut1p s.w 9 208 9 rfl,
    cut1p s.w 9 208 8 rfl,
    accept s.w 9 78 136 208,
    greenClause s.h 78 74 rfl,
    seen3 (match2301 s.v s.w s.h 9 78 136 208 (s.stay 1 6 0 0 rfl)),
    seen01 (match2301 s.v s.w s.h 9 78 136 208 (s.stay 1 6 0 0 rfl)),
    cut2n s.v 78 9 8 rfl,
    cut1p s.v 78 136 74 rfl,
    cut1p s.v 78 208 78 rfl,
    accept s.v 78 9 136 208,
    seen3 (match1302 s.v s.w s.h 9 78 136 208 (s.stay 1 6 0 0 rfl)),
    cut1n s.w 78 9 78 rfl,
    cut1n s.w 78 9 74 rfl,
    cut2n s.w 78 9 8 rfl,
    cut1p s.w 78 136 78 rfl,
    cut1p s.w 78 136 74 rfl,
    cut1p s.w 78 208 78 rfl,
    cut1p s.w 78 208 74 rfl,
    accept s.w 78 9 136 208,
    greenClause s.h 9 9 rfl,
    greenClause s.h 9 8 rfl,
    seen3 (match2310 s.v s.w s.h 9 78 136 208 (s.stay 1 6 0 0 rfl)),
    seen01 (match2310 s.v s.w s.h 9 78 136 208 (s.stay 1 6 0 0 rfl)),
    cut2p s.v 9 78 76 rfl,
    cut2p s.v 9 78 74 rfl,
    cut1p s.v 9 136 9 rfl,
    cut1p s.v 9 208 9 rfl,
    cut2p s.v 9 208 192 rfl,
    accept s.v 9 78 136 208,
    seen3 (match0312 s.v s.w s.h 9 78 136 208 (s.stay 1 6 0 0 rfl)),
    redClause s.h 9 9 rfl,
    redClause s.h 9 8 rfl,
    cut1n s.w 136 9 136 rfl,
    cut2n s.w 136 9 8 rfl,
    cut2n s.w 136 78 76 rfl,
    cut2n s.w 136 78 74 rfl,
    accept s.w 136 9 78 208,
    seen3 (match1320 s.v s.w s.h 9 78 136 208 (s.stay 1 6 0 0 rfl)),
    seen01 (match0321 s.v s.w s.h 9 78 136 208 (s.stay 1 6 0 0 rfl)),
    cut1n s.w 208 9 208 rfl,
    cut2n s.w 208 9 8 rfl,
    cut1n s.w 208 78 208 rfl,
    accept s.w 208 9 78 136,
    seen3 (match0231 s.v s.w s.h 9 78 136 208 (s.stay 1 6 0 0 rfl)),
    seen3 (match0132 s.v s.w s.h 9 78 136 208 (s.stay 1 6 0 0 rfl)),
    cut2n s.v 140 9 8 rfl,
    cut2n s.v 140 74 72 rfl,
    accept s.v 140 9 74 208,
    accept s.v 208 9 74 140,
    cut1p s.w 9 74 9 rfl,
    cut1p s.w 9 74 8 rfl,
    cut2p s.w 9 74 72 rfl,
    cut1p s.w 9 140 9 rfl,
    cut2p s.w 9 140 136 rfl,
    accept s.w 9 74 140 208,
    seen3 (match2301 s.v s.w s.h 9 74 140 208 (s.stay 1 2 4 0 rfl)),
    cut2n s.v 74 9 8 rfl,
    cut2p s.v 74 140 136 rfl,
    accept s.v 74 9 140 208,
    seen3 (match1302 s.v s.w s.h 9 74 140 208 (s.stay 1 2 4 0 rfl)),
    cut1n s.w 74 9 74 rfl,
    cut1n s.w 74 9 72 rfl,
    cut2n s.w 74 9 8 rfl,
    cut1p s.w 74 140 74 rfl,
    cut2p s.w 74 140 136 rfl,
    accept s.w 74 9 140 208,
    cut2p s.v 9 74 72 rfl,
    cut2p s.v 9 140 136 rfl,
    accept s.v 9 74 140 208,
    seen3 (match0312 s.v s.w s.h 9 74 140 208 (s.stay 1 2 4 0 rfl)),
    seen01 (match0312 s.v s.w s.h 9 74 140 208 (s.stay 1 2 4 0 rfl)),
    cut1n s.w 140 9 136 rfl,
    cut2n s.w 140 9 8 rfl,
    cut1n s.w 140 74 140 rfl,
    cut1n s.w 140 74 136 rfl,
    cut2n s.w 140 74 72 rfl,
    accept s.w 140 9 74 208,
    seen3 (match1320 s.v s.w s.h 9 74 140 208 (s.stay 1 2 4 0 rfl)),
    seen3 (match0321 s.v s.w s.h 9 74 140 208 (s.stay 1 2 4 0 rfl)),
    seen01 (match0321 s.v s.w s.h 9 74 140 208 (s.stay 1 2 4 0 rfl)),
    accept s.w 208 9 74 140,
    seen3 (match0132 s.v s.w s.h 9 74 140 208 (s.stay 1 2 4 0 rfl)),
    accept s.v 136 9 74 212,
    cut1n s.v 212 9 208 rfl,
    cut2n s.v 212 9 8 rfl,
    cut1n s.v 212 74 208 rfl,
    cut2n s.v 212 74 72 rfl,
    accept s.v 212 9 74 136,
    cut1p s.w 9 212 9 rfl,
    cut1p s.w 9 212 8 rfl,
    cut2p s.w 9 212 208 rfl,
    accept s.w 9 74 136 212,
    seen3 (match2301 s.v s.w s.h 9 74 136 212 (s.stay 1 2 0 4 rfl)),
    seen01 (match2301 s.v s.w s.h 9 74 136 212 (s.stay 1 2 0 4 rfl)),
    cut1p s.v 74 212 74 rfl,
    cut1p s.v 74 212 72 rfl,
    accept s.v 74 9 136 212,
    seen01 (match1302 s.v s.w s.h 9 74 136 212 (s.stay 1 2 0 4 rfl)),
    seen3 (match1203 s.v s.w s.h 9 74 136 212 (s.stay 1 2 0 4 rfl)),
    seen01 (match1203 s.v s.w s.h 9 74 136 212 (s.stay 1 2 0 4 rfl)),
    cut1p s.w 74 212 74 rfl,
    cut1p s.w 74 212 72 rfl,
    cut2p s.w 74 212 208 rfl,
    accept s.w 74 9 136 212,
    seen01 (match2310 s.v s.w s.h 9 74 136 212 (s.stay 1 2 0 4 rfl)),
    cut1p s.v 9 212 9 rfl,
    accept s.v 9 74 136 212,
    seen3 (match0312 s.v s.w s.h 9 74 136 212 (s.stay 1 2 0 4 rfl)),
    seen3 (match0213 s.v s.w s.h 9 74 136 212 (s.stay 1 2 0 4 rfl)),
    seen01 (match0213 s.v s.w s.h 9 74 136 212 (s.stay 1 2 0 4 rfl)),
    accept s.w 136 9 74 212,
    seen3 (match1320 s.v s.w s.h 9 74 136 212 (s.stay 1 2 0 4 rfl)),
    seen3 (match0321 s.v s.w s.h 9 74 136 212 (s.stay 1 2 0 4 rfl)),
    seen01 (match0321 s.v s.w s.h 9 74 136 212 (s.stay 1 2 0 4 rfl)),
    seen3 (match0123 s.v s.w s.h 9 74 136 212 (s.stay 1 2 0 4 rfl)),
    seen01 (match0123 s.v s.w s.h 9 74 136 212 (s.stay 1 2 0 4 rfl)),
    cut1n s.w 212 9 212 rfl,
    cut1n s.w 212 9 208 rfl,
    cut2n s.w 212 9 8 rfl,
    cut1n s.w 212 74 212 rfl,
    cut1n s.w 212 74 208 rfl,
    cut2n s.w 212 74 72 rfl,
    accept s.w 212 9 74 136,
    seen3 (match1230 s.v s.w s.h 9 74 136 212 (s.stay 1 2 0 4 rfl)),
    seen3 (match0231 s.v s.w s.h 9 74 136 212 (s.stay 1 2 0 4 rfl)),
    seen01 (match0231 s.v s.w s.h 9 74 136 212 (s.stay 1 2 0 4 rfl)),
    seen3 (match0132 s.v s.w s.h 9 74 136 212 (s.stay 1 2 0 4 rfl)),
    cut2n s.v 138 13 9 rfl,
    cut1n s.v 138 72 138 rfl,
    cut1n s.v 138 72 136 rfl,
    cut1p s.v 138 208 138 rfl,
    cut2p s.v 138 208 192 rfl,
    accept s.v 138 13 72 208,
    cut2n s.v 208 138 136 rfl,
    accept s.v 208 13 72 138,
    redClause s.h 138 138 rfl,
    redClause s.h 138 136 rfl,
    cut1n s.v 72 13 64 rfl,
    cut1p s.v 72 138 72 rfl,
    cut1p s.v 72 138 64 rfl,
    greenClause s.h 138 138 rfl,
    greenClause s.h 138 136 rfl,
    cut2n s.w 72 13 9 rfl,
    cut1p s.w 72 138 72 rfl,
    cut2p s.w 72 138 136 rfl,
    accept s.w 72 13 138 208,
    seen3 (match2310 s.v s.w s.h 13 72 138 208 (s.stay 5 0 2 0 rfl)),
    cut1p s.v 13 72 9 rfl,
    cut2p s.v 13 138 136 rfl,
    accept s.v 13 72 138 208,
    cut2n s.w 138 13 12 rfl,
    cut1n s.w 138 72 138 rfl,
    cut1n s.w 138 72 136 rfl,
    cut1p s.w 138 208 138 rfl,
    cut1p s.w 138 208 136 rfl,
    accept s.w 138 13 72 208,
    seen3 (match0321 s.v s.w s.h 13 72 138 208 (s.stay 5 0 2 0 rfl)),
    cut1n s.w 208 138 208 rfl,
    cut2n s.w 208 138 136 rfl,
    accept s.w 208 13 72 138,
    seen3 (match0231 s.v s.w s.h 13 72 138 208 (s.stay 5 0 2 0 rfl)),
    cut1n s.v 138 9 136 rfl,
    cut2n s.v 138 9 8 rfl,
    cut1n s.v 138 76 136 rfl,
    cut2n s.v 138 76 72 rfl,
    accept s.v 138 9 76 208,
    accept s.v 208 9 76 138,
    cut1p s.w 9 76 9 rfl,
    cut2p s.w 9 76 72 rfl,
    cut1p s.w 9 138 9 rfl,
    cut1p s.w 9 138 8 rfl,
    cut2p s.w 9 138 136 rfl,
    accept s.w 9 76 138 208,
    seen3 (match2301 s.v s.w s.h 9 76 138 208 (s.stay 1 4 2 0 rfl)),
    seen01 (match2301 s.v s.w s.h 9 76 138 208 (s.stay 1 4 2 0 rfl)),
    cut2n s.v 76 9 8 rfl,
    cut1p s.v 76 138 72 rfl,
    cut2p s.v 76 138 136 rfl,
    accept s.v 76 9 138 208,
    seen01 (match1302 s.v s.w s.h 9 76 138 208 (s.stay 1 4 2 0 rfl)),
    cut1n s.w 76 9 76 rfl,
    cut1n s.w 76 9 72 rfl,
    cut2n s.w 76 9 8 rfl,
    cut1p s.w 76 138 76 rfl,
    cut1p s.w 76 138 72 rfl,
    cut2p s.w 76 138 136 rfl,
    accept s.w 76 9 138 208,
    seen3 (match2310 s.v s.w s.h 9 76 138 208 (s.stay 1 4 2 0 rfl)),
    seen01 (match2310 s.v s.w s.h 9 76 138 208 (s.stay 1 4 2 0 rfl)),
    cut2p s.v 9 76 72 rfl,
    cut1p s.v 9 138 9 rfl,
    cut2p s.v 9 138 136 rfl,
    accept s.v 9 76 138 208,
    seen3 (match0312 s.v s.w s.h 9 76 138 208 (s.stay 1 4 2 0 rfl)),
    seen01 (match0312 s.v s.w s.h 9 76 138 208 (s.stay 1 4 2 0 rfl)),
    cut1n s.w 138 9 138 rfl,
    cut1n s.w 138 9 136 rfl,
    cut2n s.w 138 9 8 rfl,
    cut1n s.w 138 76 136 rfl,
    cut2n s.w 138 76 72 rfl,
    accept s.w 138 9 76 208,
    seen3 (match1320 s.v s.w s.h 9 76 138 208 (s.stay 1 4 2 0 rfl)),
    seen3 (match0321 s.v s.w s.h 9 76 138 208 (s.stay 1 4 2 0 rfl)),
    seen01 (match0321 s.v s.w s.h 9 76 138 208 (s.stay 1 4 2 0 rfl)),
    accept s.w 208 9 76 138,
    seen3 (match1230 s.v s.w s.h 9 76 138 208 (s.stay 1 4 2 0 rfl)),
    seen3 (match0231 s.v s.w s.h 9 76 138 208 (s.stay 1 4 2 0 rfl)),
    seen3 (match0132 s.v s.w s.h 9 76 138 208 (s.stay 1 4 2 0 rfl)),
    cut2n s.v 142 9 8 rfl,
    cut1n s.v 142 72 142 rfl,
    cut1n s.v 142 72 140 rfl,
    cut1n s.v 142 72 138 rfl,
    cut1p s.v 142 208 142 rfl,
    accept s.v 142 9 72 208,
    cut2n s.v 208 142 138 rfl,
    accept s.v 208 9 72 142,
    cut1p s.w 9 72 9 rfl,
    cut1p s.w 9 72 8 rfl,
    cut2p s.w 9 142 138 rfl,
    accept s.w 9 72 142 208,
    seen3 (match2301 s.v s.w s.h 9 72 142 208 (s.stay 1 0 6 0 rfl)),
    redClause s.h 142 138 rfl,
    cut2n s.v 72 9 8 rfl,
    cut2p s.v 72 142 138 rfl,
    accept s.v 72 9 142 208,
    greenClause s.h 142 138 rfl,
    seen3 (match1302 s.v s.w s.h 9 72 142 208 (s.stay 1 0 6 0 rfl)),
    seen01 (match1302 s.v s.w s.h 9 72 142 208 (s.stay 1 0 6 0 rfl)),
    cut1n s.w 72 9 72 rfl,
    cut2n s.w 72 9 8 rfl,
    cut2p s.w 72 142 138 rfl,
    accept s.w 72 9 142 208,
    seen3 (match2310 s.v s.w s.h 9 72 142 208 (s.stay 1 0 6 0 rfl)),
    cut1p s.v 9 72 9 rfl,
    cut2p s.v 9 142 138 rfl,
    accept s.v 9 72 142 208,
    seen3 (match0312 s.v s.w s.h 9 72 142 208 (s.stay 1 0 6 0 rfl)),
    seen01 (match0312 s.v s.w s.h 9 72 142 208 (s.stay 1 0 6 0 rfl)),
    cut2n s.w 142 9 8 rfl,
    cut1n s.w 142 72 142 rfl,
    cut1p s.w 142 208 142 rfl,
    accept s.w 142 9 72 208,
    seen3 (match1320 s.v s.w s.h 9 72 142 208 (s.stay 1 0 6 0 rfl)),
    seen3 (match0321 s.v s.w s.h 9 72 142 208 (s.stay 1 0 6 0 rfl)),
    cut2n s.w 208 142 138 rfl,
    accept s.w 208 9 72 142,
    seen3 (match0231 s.v s.w s.h 9 72 142 208 (s.stay 1 0 6 0 rfl)),
    seen3 (match0132 s.v s.w s.h 9 72 142 208 (s.stay 1 0 6 0 rfl)),
    seen01 (match0132 s.v s.w s.h 9 72 142 208 (s.stay 1 0 6 0 rfl)),
    cut1p s.v 138 212 136 rfl,
    accept s.v 138 9 72 212,
    cut1n s.v 212 138 208 rfl,
    accept s.v 212 9 72 138,
    accept s.w 9 72 138 212,
    seen3 (match2301 s.v s.w s.h 9 72 138 212 (s.stay 1 0 2 4 rfl)),
    accept s.v 72 9 138 212,
    seen3 (match1302 s.v s.w s.h 9 72 138 212 (s.stay 1 0 2 4 rfl)),
    seen01 (match1302 s.v s.w s.h 9 72 138 212 (s.stay 1 0 2 4 rfl)),
    seen3 (match1203 s.v s.w s.h 9 72 138 212 (s.stay 1 0 2 4 rfl)),
    seen01 (match1203 s.v s.w s.h 9 72 138 212 (s.stay 1 0 2 4 rfl)),
    accept s.w 72 9 138 212,
    seen3 (match2310 s.v s.w s.h 9 72 138 212 (s.stay 1 0 2 4 rfl)),
    accept s.v 9 72 138 212,
    seen3 (match0312 s.v s.w s.h 9 72 138 212 (s.stay 1 0 2 4 rfl)),
    seen01 (match0312 s.v s.w s.h 9 72 138 212 (s.stay 1 0 2 4 rfl)),
    seen3 (match0213 s.v s.w s.h 9 72 138 212 (s.stay 1 0 2 4 rfl)),
    seen01 (match0213 s.v s.w s.h 9 72 138 212 (s.stay 1 0 2 4 rfl)),
    cut1p s.w 138 212 138 rfl,
    cut1p s.w 138 212 136 rfl,
    cut2p s.w 138 212 208 rfl,
    accept s.w 138 9 72 212,
    seen3 (match1320 s.v s.w s.h 9 72 138 212 (s.stay 1 0 2 4 rfl)),
    seen3 (match0321 s.v s.w s.h 9 72 138 212 (s.stay 1 0 2 4 rfl)),
    seen01 (match0321 s.v s.w s.h 9 72 138 212 (s.stay 1 0 2 4 rfl)),
    seen3 (match0123 s.v s.w s.h 9 72 138 212 (s.stay 1 0 2 4 rfl)),
    seen01 (match0123 s.v s.w s.h 9 72 138 212 (s.stay 1 0 2 4 rfl)),
    cut1n s.w 212 138 212 rfl,
    cut1n s.w 212 138 208 rfl,
    cut2n s.w 212 138 136 rfl,
    accept s.w 212 9 72 138,
    seen3 (match1230 s.v s.w s.h 9 72 138 212 (s.stay 1 0 2 4 rfl)),
    seen3 (match0231 s.v s.w s.h 9 72 138 212 (s.stay 1 0 2 4 rfl)),
    seen01 (match0231 s.v s.w s.h 9 72 138 212 (s.stay 1 0 2 4 rfl)),
    seen3 (match0132 s.v s.w s.h 9 72 138 212 (s.stay 1 0 2 4 rfl)),
    seen01 (match0132 s.v s.w s.h 9 72 138 212 (s.stay 1 0 2 4 rfl)),
    cut1n s.v 210 136 208 rfl,
    cut1p s.v 72 210 64 rfl,
    accept s.v 72 13 136 210,
    cut1p s.v 13 210 9 rfl,
    accept s.v 13 72 136 210,
    cut2p s.w 136 210 208 rfl,
    cut1n s.w 210 13 208 rfl,
    cut1n s.w 210 72 208 rfl,
    cut1n s.w 210 136 208 rfl,
    accept s.w 210 13 72 136,
    seen3 (match0132 s.v s.w s.h 13 72 136 210 (s.stay 5 0 0 2 rfl)),
    cut2n s.v 210 9 8 rfl,
    cut2n s.v 210 76 72 rfl,
    accept s.v 210 9 76 136,
    cut1p s.v 9 210 9 rfl,
    accept s.v 9 76 136 210,
    accept s.w 136 9 76 210,
    seen3 (match0321 s.v s.w s.h 9 76 136 210 (s.stay 1 4 0 2 rfl)),
    cut2p s.v 136 214 212 rfl,
    accept s.v 136 9 72 214,
    cut1n s.v 214 9 210 rfl,
    cut2n s.v 214 9 8 rfl,
    cut1n s.v 214 72 210 rfl,
    cut1n s.v 214 136 214 rfl,
    cut1n s.v 214 136 210 rfl,
    accept s.v 214 9 72 136,
    cut1p s.w 9 214 9 rfl,
    cut1p s.w 9 214 8 rfl,
    cut2p s.w 9 214 212 rfl,
    accept s.w 9 72 136 214,
    seen3 (match2301 s.v s.w s.h 9 72 136 214 (s.stay 1 0 0 6 rfl)),
    redClause s.h 214 214 rfl,
    redClause s.h 214 212 rfl,
    cut2p s.v 72 214 212 rfl,
    accept s.v 72 9 136 214,
    seen3 (match1302 s.v s.w s.h 9 72 136 214 (s.stay 1 0 0 6 rfl)),
    greenClause s.h 214 214 rfl,
    greenClause s.h 214 212 rfl,
    seen3 (match1203 s.v s.w s.h 9 72 136 214 (s.stay 1 0 0 6 rfl)),
    seen01 (match1203 s.v s.w s.h 9 72 136 214 (s.stay 1 0 0 6 rfl)),
    cut2p s.w 72 214 212 rfl,
    accept s.w 72 9 136 214,
    seen3 (match2310 s.v s.w s.h 9 72 136 214 (s.stay 1 0 0 6 rfl)),
    cut2p s.v 9 214 212 rfl,
    accept s.v 9 72 136 214,
    seen3 (match0312 s.v s.w s.h 9 72 136 214 (s.stay 1 0 0 6 rfl)),
    seen3 (match0213 s.v s.w s.h 9 72 136 214 (s.stay 1 0 0 6 rfl)),
    seen01 (match0213 s.v s.w s.h 9 72 136 214 (s.stay 1 0 0 6 rfl)),
    cut2p s.w 136 214 212 rfl,
    accept s.w 136 9 72 214,
    seen3 (match1320 s.v s.w s.h 9 72 136 214 (s.stay 1 0 0 6 rfl)),
    seen3 (match0321 s.v s.w s.h 9 72 136 214 (s.stay 1 0 0 6 rfl)),
    seen01 (match0321 s.v s.w s.h 9 72 136 214 (s.stay 1 0 0 6 rfl)),
    seen3 (match0123 s.v s.w s.h 9 72 136 214 (s.stay 1 0 0 6 rfl)),
    seen01 (match0123 s.v s.w s.h 9 72 136 214 (s.stay 1 0 0 6 rfl)),
    cut1n s.w 214 9 214 rfl,
    cut1n s.w 214 72 214 rfl,
    cut1n s.w 214 136 214 rfl,
    accept s.w 214 9 72 136,
    seen3 (match1230 s.v s.w s.h 9 72 136 214 (s.stay 1 0 0 6 rfl)),
    seen3 (match0231 s.v s.w s.h 9 72 136 214 (s.stay 1 0 0 6 rfl)),
    cut2n s.v 136 73 72 rfl,
    cut2n s.v 208 73 72 rfl,
    greenClause s.h 73 73 rfl,
    greenClause s.h 73 72 rfl,
    cut1p s.v 73 136 73 rfl,
    cut1p s.v 73 208 73 rfl,
    cut2p s.v 73 208 192 rfl,
    redClause s.h 73 73 rfl,
    redClause s.h 73 72 rfl,
    cut1p s.w 73 208 73 rfl,
    cut1p s.w 73 208 72 rfl,
    cut2n s.w 208 73 72 rfl,
    cut2n s.v 136 10 8 rfl,
    cut1n s.v 136 77 136 rfl,
    cut1n s.v 136 77 128 rfl,
    accept s.v 136 10 77 208,
    cut2n s.v 208 10 8 rfl,
    cut2n s.v 208 77 73 rfl,
    accept s.v 208 10 77 136,
    cut2p s.w 10 77 73 rfl,
    cut1p s.w 10 136 10 rfl,
    cut1p s.w 10 208 10 rfl,
    accept s.w 10 77 136 208,
    seen01 (match2301 s.v s.w s.h 10 77 136 208 (s.stay 2 5 0 0 rfl)),
    cut1p s.v 77 208 77 rfl,
    greenClause s.h 10 8 rfl,
    cut1p s.v 10 136 10 rfl,
    redClause s.h 10 8 rfl,
    cut2n s.w 136 10 8 rfl,
    cut2n s.v 140 10 8 rfl,
    cut2p s.w 10 73 72 rfl,
    cut2n s.v 73 10 8 rfl,
    cut2p s.v 10 140 136 rfl,
    accept s.v 136 10 73 212,
    cut1n s.v 212 10 208 rfl,
    cut2n s.v 212 10 8 rfl,
    cut1n s.v 212 73 208 rfl,
    cut1p s.w 10 212 8 rfl,
    accept s.w 10 73 136 212,
    cut1p s.v 73 212 72 rfl,
    accept s.v 73 10 136 212,
    seen01 (match1203 s.v s.w s.h 10 73 136 212 (s.stay 2 1 0 4 rfl)),
    cut1p s.w 73 212 72 rfl,
    cut2p s.w 73 212 208 rfl,
    cut1p s.v 10 212 10 rfl,
    cut1n s.w 212 10 208 rfl,
    cut2n s.w 212 10 8 rfl,
    cut1n s.w 212 73 208 rfl,
    cut2n s.w 212 73 72 rfl,
    accept s.w 212 10 73 136,
    seen3 (match1230 s.v s.w s.h 10 73 136 212 (s.stay 2 1 0 4 rfl)),
    cut2n s.v 136 12 8 rfl,
    cut2n s.v 136 75 74 rfl,
    cut2n s.v 136 75 73 rfl,
    accept s.v 136 12 75 208,
    cut2n s.v 208 12 8 rfl,
    cut2n s.v 208 75 74 rfl,
    cut2n s.v 208 75 73 rfl,
    accept s.v 208 12 75 136,
    cut1p s.w 12 75 12 rfl,
    cut1p s.w 12 136 12 rfl,
    cut1p s.w 12 136 8 rfl,
    cut1p s.w 12 208 12 rfl,
    cut1p s.w 12 208 8 rfl,
    accept s.w 12 75 136 208,
    seen01 (match2301 s.v s.w s.h 12 75 136 208 (s.stay 4 3 0 0 rfl)),
    cut2n s.v 75 12 8 rfl,
    cut1p s.v 75 136 74 rfl,
    cut1p s.v 75 136 73 rfl,
    cut1p s.v 75 208 75 rfl,
    accept s.v 75 12 136 208,
    redClause s.h 75 74 rfl,
    cut1n s.w 75 12 75 rfl,
    cut2n s.w 75 12 8 rfl,
    cut1p s.w 75 136 75 rfl,
    cut1p s.w 75 136 74 rfl,
    cut1p s.w 75 208 75 rfl,
    cut1p s.w 75 208 74 rfl,
    accept s.w 75 12 136 208,
    greenClause s.h 12 12 rfl,
    greenClause s.h 12 8 rfl,
    seen3 (match2310 s.v s.w s.h 12 75 136 208 (s.stay 4 3 0 0 rfl)),
    seen01 (match2310 s.v s.w s.h 12 75 136 208 (s.stay 4 3 0 0 rfl)),
    cut1p s.v 12 136 12 rfl,
    cut1p s.v 12 208 12 rfl,
    cut2p s.v 12 208 192 rfl,
    redClause s.h 12 12 rfl,
    cut2n s.w 136 12 8 rfl,
    cut1n s.w 136 75 136 rfl,
    cut2n s.w 136 75 74 rfl,
    cut2n s.w 136 75 73 rfl,
    accept s.w 136 12 75 208,
    seen3 (match1320 s.v s.w s.h 12 75 136 208 (s.stay 4 3 0 0 rfl)),
    cut1n s.w 208 12 208 rfl,
    cut2n s.w 208 12 8 rfl,
    cut1n s.v 136 8 136 rfl,
    cut1n s.v 208 8 208 rfl,
    cut1p s.w 8 136 8 rfl,
    cut1p s.w 8 208 8 rfl,
    greenClause s.h 8 8 rfl,
    cut1p s.v 8 136 0 rfl,
    redClause s.h 8 8 rfl,
    cut1n s.w 136 8 136 rfl,
    cut1n s.w 208 8 208 rfl,
    accept s.v 208 8 75 140,
    cut2p s.w 8 75 74 rfl,
    cut2p s.w 8 140 136 rfl,
    accept s.w 8 75 140 208,
    cut1n s.v 75 8 74 rfl,
    cut1n s.v 75 8 73 rfl,
    cut2p s.v 75 140 136 rfl,
    accept s.v 75 8 140 208,
    seen01 (match1302 s.v s.w s.h 8 75 140 208 (s.stay 0 3 4 0 rfl)),
    accept s.v 136 8 75 212,
    cut1n s.v 212 8 208 rfl,
    cut1n s.v 212 75 208 rfl,
    accept s.v 212 8 75 136,
    cut1p s.w 8 212 8 rfl,
    cut2p s.w 8 212 208 rfl,
    accept s.w 8 75 136 212,
    cut1p s.v 75 212 74 rfl,
    cut1p s.v 75 212 73 rfl,
    accept s.v 75 8 136 212,
    seen3 (match1302 s.v s.w s.h 8 75 136 212 (s.stay 0 3 0 4 rfl)),
    seen3 (match1203 s.v s.w s.h 8 75 136 212 (s.stay 0 3 0 4 rfl)),
    cut1p s.v 8 212 8 rfl,
    cut1p s.v 8 212 0 rfl,
    accept s.w 136 8 75 212,
    seen3 (match1320 s.v s.w s.h 8 75 136 212 (s.stay 0 3 0 4 rfl)),
    cut1n s.w 212 8 212 rfl,
    cut1n s.w 212 8 208 rfl,
    cut1n s.w 212 75 208 rfl,
    accept s.w 212 8 75 136,
    seen3 (match1230 s.v s.w s.h 8 75 136 212 (s.stay 0 3 0 4 rfl)),
    cut1n s.v 138 12 136 rfl,
    cut2n s.v 138 12 8 rfl,
    cut1n s.v 138 73 136 rfl,
    cut2n s.v 138 73 72 rfl,
    accept s.v 138 12 73 208,
    accept s.v 208 12 73 138,
    cut1p s.w 12 73 12 rfl,
    cut1p s.w 12 73 8 rfl,
    cut2p s.w 12 73 72 rfl,
    cut1p s.w 12 138 12 rfl,
    cut1p s.w 12 138 8 rfl,
    cut2p s.w 12 138 136 rfl,
    accept s.w 12 73 138 208,
    seen3 (match2301 s.v s.w s.h 12 73 138 208 (s.stay 4 1 2 0 rfl)),
    seen01 (match2301 s.v s.w s.h 12 73 138 208 (s.stay 4 1 2 0 rfl)),
    cut2n s.v 73 12 8 rfl,
    cut1p s.v 73 138 72 rfl,
    cut2p s.v 73 138 136 rfl,
    accept s.v 73 12 138 208,
    seen3 (match1302 s.v s.w s.h 12 73 138 208 (s.stay 4 1 2 0 rfl)),
    cut1n s.w 73 12 73 rfl,
    cut1n s.w 73 12 72 rfl,
    cut2n s.w 73 12 8 rfl,
    cut1p s.w 73 138 72 rfl,
    cut2p s.w 73 138 136 rfl,
    accept s.w 73 12 138 208,
    seen3 (match2310 s.v s.w s.h 12 73 138 208 (s.stay 4 1 2 0 rfl)),
    seen01 (match2310 s.v s.w s.h 12 73 138 208 (s.stay 4 1 2 0 rfl)),
    cut2p s.v 12 73 72 rfl,
    cut2p s.v 12 138 136 rfl,
    accept s.v 12 73 138 208,
    cut1n s.w 138 12 138 rfl,
    cut1n s.w 138 12 136 rfl,
    cut2n s.w 138 12 8 rfl,
    cut2n s.w 138 73 72 rfl,
    accept s.w 138 12 73 208,
    seen3 (match1320 s.v s.w s.h 12 73 138 208 (s.stay 4 1 2 0 rfl)),
    seen01 (match1320 s.v s.w s.h 12 73 138 208 (s.stay 4 1 2 0 rfl)),
    seen3 (match0321 s.v s.w s.h 12 73 138 208 (s.stay 4 1 2 0 rfl)),
    accept s.w 208 12 73 138,
    seen3 (match1230 s.v s.w s.h 12 73 138 208 (s.stay 4 1 2 0 rfl)),
    cut1n s.v 138 8 136 rfl,
    accept s.v 208 8 77 138,
    cut1p s.w 8 138 8 rfl,
    cut2p s.w 8 138 136 rfl,
    cut1n s.v 77 8 73 rfl,
    cut2p s.v 77 138 136 rfl,
    accept s.v 77 8 138 208,
    cut1p s.v 8 138 8 rfl,
    cut1p s.v 8 138 0 rfl,
    cut1n s.w 138 8 138 rfl,
    cut1n s.w 138 8 136 rfl,
    cut2n s.w 138 77 76 rfl,
    accept s.w 138 8 77 208,
    seen3 (match1320 s.v s.w s.h 8 77 138 208 (s.stay 0 5 2 0 rfl)),
    cut1n s.v 142 8 140 rfl,
    cut1n s.v 142 8 138 rfl,
    cut2n s.v 142 73 72 rfl,
    accept s.v 142 8 73 208,
    accept s.v 208 8 73 142,
    cut1p s.w 8 73 8 rfl,
    cut2p s.w 8 73 72 rfl,
    cut2p s.w 8 142 138 rfl,
    accept s.w 8 73 142 208,
    seen01 (match2301 s.v s.w s.h 8 73 142 208 (s.stay 0 1 6 0 rfl)),
    cut1n s.v 73 8 72 rfl,
    cut2p s.v 73 142 138 rfl,
    accept s.v 73 8 142 208,
    seen01 (match1302 s.v s.w s.h 8 73 142 208 (s.stay 0 1 6 0 rfl)),
    cut1n s.w 73 8 73 rfl,
    cut1n s.w 73 8 72 rfl,
    cut2p s.w 73 142 138 rfl,
    accept s.w 73 8 142 208,
    seen3 (match2310 s.v s.w s.h 8 73 142 208 (s.stay 0 1 6 0 rfl)),
    cut1p s.v 8 142 0 rfl,
    cut1n s.w 142 8 142 rfl,
    cut2n s.w 142 73 72 rfl,
    accept s.w 142 8 73 208,
    seen3 (match1320 s.v s.w s.h 8 73 142 208 (s.stay 0 1 6 0 rfl)),
    accept s.v 138 8 73 212,
    accept s.v 212 8 73 138,
    accept s.w 8 73 138 212,
    seen3 (match2301 s.v s.w s.h 8 73 138 212 (s.stay 0 1 2 4 rfl)),
    seen01 (match2301 s.v s.w s.h 8 73 138 212 (s.stay 0 1 2 4 rfl)),
    accept s.v 73 8 138 212,
    seen3 (match1302 s.v s.w s.h 8 73 138 212 (s.stay 0 1 2 4 rfl)),
    seen01 (match1302 s.v s.w s.h 8 73 138 212 (s.stay 0 1 2 4 rfl)),
    accept s.w 73 8 138 212,
    seen3 (match2310 s.v s.w s.h 8 73 138 212 (s.stay 0 1 2 4 rfl)),
    seen01 (match2310 s.v s.w s.h 8 73 138 212 (s.stay 0 1 2 4 rfl)),
    accept s.w 138 8 73 212,
    seen3 (match1320 s.v s.w s.h 8 73 138 212 (s.stay 0 1 2 4 rfl)),
    seen01 (match1320 s.v s.w s.h 8 73 138 212 (s.stay 0 1 2 4 rfl)),
    accept s.w 212 8 73 138,
    seen3 (match1230 s.v s.w s.h 8 73 138 212 (s.stay 0 1 2 4 rfl)),
    accept s.v 136 8 73 214,
    cut1n s.v 214 8 210 rfl,
    cut2p s.w 8 214 212 rfl,
    accept s.w 8 73 136 214,
    cut2p s.v 73 214 212 rfl,
    accept s.v 73 8 136 214,
    seen01 (match1203 s.v s.w s.h 8 73 136 214 (s.stay 0 1 0 6 rfl)),
    cut1n s.v 137 72 136 rfl,
    cut1p s.v 137 208 137 rfl,
    cut2n s.v 208 137 136 rfl,
    redClause s.h 137 137 rfl,
    redClause s.h 137 136 rfl,
    greenClause s.h 137 137 rfl,
    greenClause s.h 137 136 rfl,
    cut1p s.w 72 137 72 rfl,
    cut2p s.w 72 137 136 rfl,
    cut1n s.w 137 72 137 rfl,
    cut1p s.w 137 208 136 rfl,
    cut2n s.w 208 137 136 rfl,
    cut1n s.v 137 10 136 rfl,
    cut1p s.w 10 137 8 rfl,
    cut2p s.v 10 76 72 rfl,
    cut2p s.v 10 137 136 rfl,
    cut2n s.w 137 10 8 rfl,
    cut1p s.w 10 72 8 rfl,
    cut2n s.v 72 10 8 rfl,
    cut2n s.w 72 10 8 rfl,
    cut1p s.v 10 72 10 rfl,
    cut1p s.v 137 212 136 rfl,
    accept s.v 137 10 72 212,
    cut1n s.v 212 137 208 rfl,
    accept s.v 212 10 72 137,
    accept s.w 10 72 137 212,
    seen3 (match2301 s.v s.w s.h 10 72 137 212 (s.stay 2 0 1 4 rfl)),
    accept s.w 72 10 137 212,
    seen3 (match2310 s.v s.w s.h 10 72 137 212 (s.stay 2 0 1 4 rfl)),
    accept s.v 10 72 137 212,
    cut1p s.w 137 212 137 rfl,
    cut1p s.w 137 212 136 rfl,
    accept s.w 137 10 72 212,
    seen3 (match0321 s.v s.w s.h 10 72 137 212 (s.stay 2 0 1 4 rfl)),
    cut2n s.w 212 137 136 rfl,
    cut2n s.v 137 12 8 rfl,
    cut1n s.v 137 74 136 rfl,
    cut2n s.v 137 74 72 rfl,
    accept s.v 137 12 74 208,
    accept s.v 208 12 74 137,
    cut1p s.w 12 74 12 rfl,
    cut2p s.w 12 74 72 rfl,
    cut2p s.w 12 137 136 rfl,
    accept s.w 12 74 137 208,
    seen3 (match2301 s.v s.w s.h 12 74 137 208 (s.stay 4 2 1 0 rfl)),
    cut2n s.v 74 12 8 rfl,
    cut1p s.v 74 137 72 rfl,
    cut2p s.v 74 137 136 rfl,
    accept s.v 74 12 137 208,
    cut1n s.w 74 12 72 rfl,
    cut2n s.w 74 12 8 rfl,
    cut1p s.w 74 137 74 rfl,
    cut1p s.w 74 137 72 rfl,
    cut2p s.w 74 137 136 rfl,
    accept s.w 74 12 137 208,
    seen3 (match2310 s.v s.w s.h 12 74 137 208 (s.stay 4 2 1 0 rfl)),
    cut2p s.v 12 74 72 rfl,
    cut1n s.w 137 12 136 rfl,
    cut2n s.w 137 12 8 rfl,
    cut1n s.w 137 74 137 rfl,
    cut1n s.w 137 74 136 rfl,
    cut2n s.w 137 74 72 rfl,
    accept s.w 137 12 74 208,
    seen3 (match1320 s.v s.w s.h 12 74 137 208 (s.stay 4 2 1 0 rfl)),
    accept s.w 208 12 74 137,
    seen3 (match1230 s.v s.w s.h 12 74 137 208 (s.stay 4 2 1 0 rfl)),
    cut1n s.v 137 8 136 rfl,
    cut1p s.w 8 137 8 rfl,
    cut2p s.w 8 137 136 rfl,
    cut1n s.v 78 8 74 rfl,
    cut1p s.v 8 78 0 rfl,
    cut1n s.w 137 8 137 rfl,
    cut1n s.w 137 8 136 rfl,
    cut1p s.w 8 74 8 rfl,
    cut2p s.w 8 74 72 rfl,
    cut1n s.v 74 8 72 rfl,
    cut1n s.w 74 8 74 rfl,
    cut1n s.w 74 8 72 rfl,
    cut1p s.v 8 74 0 rfl,
    accept s.v 137 8 74 212,
    accept s.v 212 8 74 137,
    accept s.w 8 74 137 212,
    seen01 (match2301 s.v s.w s.h 8 74 137 212 (s.stay 0 2 1 4 rfl)),
    accept s.v 74 8 137 212,
    seen3 (match1302 s.v s.w s.h 8 74 137 212 (s.stay 0 2 1 4 rfl)),
    seen3 (match1203 s.v s.w s.h 8 74 137 212 (s.stay 0 2 1 4 rfl)),
    accept s.w 74 8 137 212,
    seen3 (match2310 s.v s.w s.h 8 74 137 212 (s.stay 0 2 1 4 rfl)),
    seen01 (match2310 s.v s.w s.h 8 74 137 212 (s.stay 0 2 1 4 rfl)),
    accept s.w 137 8 74 212,
    seen3 (match1320 s.v s.w s.h 8 74 137 212 (s.stay 0 2 1 4 rfl)),
    seen01 (match1320 s.v s.w s.h 8 74 137 212 (s.stay 0 2 1 4 rfl)),
    accept s.w 212 8 74 137,
    seen3 (match1230 s.v s.w s.h 8 74 137 212 (s.stay 0 2 1 4 rfl)),
    cut2n s.v 139 12 8 rfl,
    cut1n s.v 139 72 139 rfl,
    cut1n s.v 139 72 138 rfl,
    cut1n s.v 139 72 137 rfl,
    cut2n s.v 139 72 64 rfl,
    cut1p s.v 139 208 139 rfl,
    cut2p s.v 139 208 192 rfl,
    accept s.v 139 12 72 208,
    cut2n s.v 208 139 138 rfl,
    cut2n s.v 208 139 137 rfl,
    accept s.v 208 12 72 139,
    cut1p s.w 12 72 12 rfl,
    cut1p s.w 12 72 8 rfl,
    cut1p s.w 12 139 8 rfl,
    cut2p s.w 12 139 138 rfl,
    accept s.w 12 72 139 208,
    seen3 (match2301 s.v s.w s.h 12 72 139 208 (s.stay 4 0 3 0 rfl)),
    redClause s.h 139 138 rfl,
    cut2n s.v 72 12 8 rfl,
    cut2p s.v 72 139 138 rfl,
    cut2p s.v 72 139 137 rfl,
    accept s.v 72 12 139 208,
    greenClause s.h 139 138 rfl,
    greenClause s.h 139 137 rfl,
    cut2n s.w 72 12 8 rfl,
    cut2p s.w 72 139 138 rfl,
    cut2p s.w 72 139 137 rfl,
    accept s.w 72 12 139 208,
    seen3 (match2310 s.v s.w s.h 12 72 139 208 (s.stay 4 0 3 0 rfl)),
    cut1p s.v 12 72 12 rfl,
    cut2p s.v 12 139 138 rfl,
    accept s.v 12 72 139 208,
    cut2n s.w 139 12 8 rfl,
    cut1n s.w 139 72 139 rfl,
    cut1n s.w 139 72 138 rfl,
    cut1n s.w 139 72 137 rfl,
    cut1p s.w 139 208 139 rfl,
    accept s.w 139 12 72 208,
    seen3 (match1320 s.v s.w s.h 12 72 139 208 (s.stay 4 0 3 0 rfl)),
    cut2n s.w 208 139 138 rfl,
    accept s.w 208 12 72 139,
    seen3 (match1230 s.v s.w s.h 12 72 139 208 (s.stay 4 0 3 0 rfl)),
    seen3 (match0231 s.v s.w s.h 12 72 139 208 (s.stay 4 0 3 0 rfl)),
    cut1n s.v 139 8 139 rfl,
    cut1n s.v 139 8 138 rfl,
    cut1n s.v 139 8 137 rfl,
    cut2n s.v 139 76 72 rfl,
    accept s.v 139 8 76 208,
    accept s.v 208 8 76 139,
    cut2p s.w 8 76 72 rfl,
    cut2p s.w 8 139 138 rfl,
    cut2p s.w 8 139 137 rfl,
    accept s.w 8 76 139 208,
    seen3 (match2301 s.v s.w s.h 8 76 139 208 (s.stay 0 4 3 0 rfl)),
    seen01 (match2301 s.v s.w s.h 8 76 139 208 (s.stay 0 4 3 0 rfl)),
    cut1n s.v 76 8 72 rfl,
    cut2p s.v 76 139 138 rfl,
    accept s.v 76 8 139 208,
    cut1n s.w 76 8 72 rfl,
    cut1p s.v 8 76 8 rfl,
    cut1p s.v 8 76 0 rfl,
    cut1p s.v 8 139 8 rfl,
    cut1p s.v 8 139 0 rfl,
    cut2p s.v 8 139 138 rfl,
    cut1n s.w 139 8 138 rfl,
    cut1n s.w 139 8 137 rfl,
    accept s.w 208 8 76 139,
    seen3 (match1230 s.v s.w s.h 8 76 139 208 (s.stay 0 4 3 0 rfl)),
    cut1p s.w 8 72 8 rfl,
    cut1n s.v 72 8 72 rfl,
    cut1n s.w 72 8 72 rfl,
    cut1p s.v 8 72 0 rfl,
    cut2p s.v 8 72 64 rfl,
    cut1p s.v 139 212 139 rfl,
    cut1p s.v 139 212 138 rfl,
    cut1p s.v 139 212 137 rfl,
    accept s.v 139 8 72 212,
    cut1n s.v 212 139 212 rfl,
    cut1n s.v 212 139 208 rfl,
    cut2n s.v 212 139 138 rfl,
    accept s.v 212 8 72 139,
    accept s.w 8 72 139 212,
    seen3 (match2301 s.v s.w s.h 8 72 139 212 (s.stay 0 0 3 4 rfl)),
    accept s.v 72 8 139 212,
    seen3 (match1302 s.v s.w s.h 8 72 139 212 (s.stay 0 0 3 4 rfl)),
    seen01 (match1302 s.v s.w s.h 8 72 139 212 (s.stay 0 0 3 4 rfl)),
    seen3 (match1203 s.v s.w s.h 8 72 139 212 (s.stay 0 0 3 4 rfl)),
    accept s.w 72 8 139 212,
    seen3 (match2310 s.v s.w s.h 8 72 139 212 (s.stay 0 0 3 4 rfl)),
    accept s.v 8 72 139 212,
    seen01 (match0312 s.v s.w s.h 8 72 139 212 (s.stay 0 0 3 4 rfl)),
    seen3 (match0213 s.v s.w s.h 8 72 139 212 (s.stay 0 0 3 4 rfl)),
    cut1p s.w 139 212 138 rfl,
    cut1p s.w 139 212 137 rfl,
    accept s.w 139 8 72 212,
    seen3 (match1320 s.v s.w s.h 8 72 139 212 (s.stay 0 0 3 4 rfl)),
    seen3 (match0321 s.v s.w s.h 8 72 139 212 (s.stay 0 0 3 4 rfl)),
    seen01 (match0321 s.v s.w s.h 8 72 139 212 (s.stay 0 0 3 4 rfl)),
    cut1n s.w 212 139 208 rfl,
    cut2n s.w 212 139 138 rfl,
    accept s.w 212 8 72 139,
    seen3 (match1230 s.v s.w s.h 8 72 139 212 (s.stay 0 0 3 4 rfl)),
    seen3 (match0231 s.v s.w s.h 8 72 139 212 (s.stay 0 0 3 4 rfl)),
    cut1p s.v 137 214 136 rfl,
    accept s.v 137 8 72 214,
    cut1n s.v 214 137 210 rfl,
    accept s.v 214 8 72 137,
    accept s.w 8 72 137 214,
    seen3 (match2301 s.v s.w s.h 8 72 137 214 (s.stay 0 0 1 6 rfl)),
    accept s.w 72 8 137 214,
    seen3 (match2310 s.v s.w s.h 8 72 137 214 (s.stay 0 0 1 6 rfl)),
    cut1p s.v 136 209 136 rfl,
    cut1n s.v 209 72 208 rfl,
    cut1n s.v 209 136 208 rfl,
    redClause s.h 209 208 rfl,
    cut1p s.v 72 209 72 rfl,
    cut1p s.w 72 209 72 rfl,
    cut2p s.w 72 209 208 rfl,
    cut2p s.w 136 209 208 rfl,
    cut1n s.w 209 72 208 rfl,
    cut1n s.w 209 136 208 rfl,
    accept s.v 136 10 76 209,
    cut1n s.v 209 76 208 rfl,
    cut2n s.v 209 76 72 rfl,
    cut1p s.v 76 209 72 rfl,
    cut1p s.w 76 209 72 rfl,
    cut2p s.w 76 209 208 rfl,
    cut1p s.v 10 209 10 rfl,
    accept s.v 10 76 136 209,
    cut2n s.w 209 10 8 rfl,
    cut1n s.w 209 76 208 rfl,
    cut2n s.w 209 76 72 rfl,
    accept s.w 209 10 76 136,
    seen3 (match0231 s.v s.w s.h 10 76 136 209 (s.stay 2 4 0 1 rfl)),
    cut1p s.v 140 209 136 rfl,
    accept s.v 140 10 72 209,
    accept s.v 10 72 140 209,
    cut1n s.w 209 140 208 rfl,
    accept s.w 209 10 72 140,
    seen3 (match0231 s.v s.w s.h 10 72 140 209 (s.stay 2 0 4 1 rfl)),
    cut2p s.v 136 213 212 rfl,
    accept s.v 136 10 72 213,
    cut2n s.v 213 10 8 rfl,
    cut1n s.v 213 72 213 rfl,
    cut1n s.v 213 72 212 rfl,
    cut1n s.v 213 72 209 rfl,
    cut2n s.v 213 72 64 rfl,
    cut1n s.v 213 136 213 rfl,
    cut1n s.v 213 136 209 rfl,
    cut2n s.v 213 136 128 rfl,
    accept s.v 213 10 72 136,
    redClause s.h 213 213 rfl,
    redClause s.h 213 212 rfl,
    cut2p s.v 72 213 212 rfl,
    accept s.v 72 10 136 213,
    greenClause s.h 213 213 rfl,
    greenClause s.h 213 212 rfl,
    cut2p s.w 72 213 212 rfl,
    accept s.w 72 10 136 213,
    seen3 (match2310 s.v s.w s.h 10 72 136 213 (s.stay 2 0 0 5 rfl)),
    cut2p s.v 10 213 212 rfl,
    accept s.v 10 72 136 213,
    cut2p s.w 136 213 212 rfl,
    accept s.w 136 10 72 213,
    seen3 (match1320 s.v s.w s.h 10 72 136 213 (s.stay 2 0 0 5 rfl)),
    seen3 (match0321 s.v s.w s.h 10 72 136 213 (s.stay 2 0 0 5 rfl)),
    seen01 (match0321 s.v s.w s.h 10 72 136 213 (s.stay 2 0 0 5 rfl)),
    cut1n s.w 213 72 212 rfl,
    cut1n s.w 213 72 209 rfl,
    accept s.v 136 12 74 209,
    cut1n s.v 209 12 208 rfl,
    cut2n s.v 209 12 8 rfl,
    cut2n s.v 209 74 72 rfl,
    accept s.v 209 12 74 136,
    cut1p s.w 12 209 8 rfl,
    cut1p s.v 74 209 74 rfl,
    accept s.v 74 12 136 209,
    cut1p s.v 12 209 12 rfl,
    accept s.v 12 74 136 209,
    accept s.w 136 12 74 209,
    seen3 (match1320 s.v s.w s.h 12 74 136 209 (s.stay 4 2 0 1 rfl)),
    cut1n s.w 209 12 208 rfl,
    cut2n s.w 209 12 8 rfl,
    cut1n s.w 209 74 208 rfl,
    accept s.w 209 12 74 136,
    seen3 (match0231 s.v s.w s.h 12 74 136 209 (s.stay 4 2 0 1 rfl)),
    cut1n s.v 209 8 208 rfl,
    cut1n s.v 209 78 208 rfl,
    accept s.v 209 8 78 136,
    cut1p s.w 8 209 8 rfl,
    cut2p s.w 8 209 208 rfl,
    cut1p s.v 78 209 74 rfl,
    accept s.v 78 8 136 209,
    cut1p s.v 8 209 0 rfl,
    accept s.v 8 78 136 209,
    accept s.w 136 8 78 209,
    seen3 (match1320 s.v s.w s.h 8 78 136 209 (s.stay 0 6 0 1 rfl)),
    cut1n s.w 209 8 208 rfl,
    cut1n s.w 209 78 208 rfl,
    accept s.w 209 8 78 136,
    seen3 (match0132 s.v s.w s.h 8 78 136 209 (s.stay 0 6 0 1 rfl)),
    accept s.v 136 8 74 213,
    cut1n s.v 213 8 213 rfl,
    cut1n s.v 213 8 212 rfl,
    cut1n s.v 213 8 209 rfl,
    cut1n s.v 213 74 209 rfl,
    cut2n s.v 213 74 72 rfl,
    accept s.v 213 8 74 136,
    cut2p s.w 8 213 212 rfl,
    accept s.w 8 74 136 213,
    seen3 (match2301 s.v s.w s.h 8 74 136 213 (s.stay 0 2 0 5 rfl)),
    seen01 (match2301 s.v s.w s.h 8 74 136 213 (s.stay 0 2 0 5 rfl)),
    cut2p s.v 74 213 212 rfl,
    accept s.v 74 8 136 213,
    seen3 (match1302 s.v s.w s.h 8 74 136 213 (s.stay 0 2 0 5 rfl)),
    seen3 (match1203 s.v s.w s.h 8 74 136 213 (s.stay 0 2 0 5 rfl)),
    seen01 (match1203 s.v s.w s.h 8 74 136 213 (s.stay 0 2 0 5 rfl)),
    cut2p s.w 74 213 212 rfl,
    accept s.w 74 8 136 213,
    seen3 (match2310 s.v s.w s.h 8 74 136 213 (s.stay 0 2 0 5 rfl)),
    cut1p s.v 8 213 8 rfl,
    cut1p s.v 8 213 0 rfl,
    cut2p s.v 8 213 212 rfl,
    accept s.v 8 74 136 213,
    seen01 (match0312 s.v s.w s.h 8 74 136 213 (s.stay 0 2 0 5 rfl)),
    accept s.w 136 8 74 213,
    seen3 (match1320 s.v s.w s.h 8 74 136 213 (s.stay 0 2 0 5 rfl)),
    cut1n s.w 213 8 212 rfl,
    cut1n s.w 213 8 209 rfl,
    cut1p s.v 138 209 138 rfl,
    cut1p s.v 138 209 136 rfl,
    accept s.v 138 12 72 209,
    cut1n s.v 209 138 208 rfl,
    accept s.v 209 12 72 138,
    accept s.w 12 72 138 209,
    seen3 (match2301 s.v s.w s.h 12 72 138 209 (s.stay 4 0 2 1 rfl)),
    accept s.v 72 12 138 209,
    accept s.w 72 12 138 209,
    seen3 (match2310 s.v s.w s.h 12 72 138 209 (s.stay 4 0 2 1 rfl)),
    accept s.v 12 72 138 209,
    cut1p s.w 138 209 136 rfl,
    accept s.w 138 12 72 209,
    seen01 (match0321 s.v s.w s.h 12 72 138 209 (s.stay 4 0 2 1 rfl)),
    cut1n s.w 209 138 208 rfl,
    accept s.w 209 12 72 138,
    seen3 (match1230 s.v s.w s.h 12 72 138 209 (s.stay 4 0 2 1 rfl)),
    accept s.v 138 8 76 209,
    accept s.v 209 8 76 138,
    accept s.w 8 76 138 209,
    seen3 (match2301 s.v s.w s.h 8 76 138 209 (s.stay 0 4 2 1 rfl)),
    accept s.v 76 8 138 209,
    seen3 (match1302 s.v s.w s.h 8 76 138 209 (s.stay 0 4 2 1 rfl)),
    accept s.w 76 8 138 209,
    seen3 (match2310 s.v s.w s.h 8 76 138 209 (s.stay 0 4 2 1 rfl)),
    accept s.v 8 76 138 209,
    accept s.w 138 8 76 209,
    seen01 (match1320 s.v s.w s.h 8 76 138 209 (s.stay 0 4 2 1 rfl)),
    accept s.w 209 8 76 138,
    seen3 (match1230 s.v s.w s.h 8 76 138 209 (s.stay 0 4 2 1 rfl)),
    seen3 (match0132 s.v s.w s.h 8 76 138 209 (s.stay 0 4 2 1 rfl)),
    cut1p s.v 142 209 140 rfl,
    cut1p s.v 142 209 138 rfl,
    accept s.v 142 8 72 209,
    cut1n s.v 209 142 208 rfl,
    accept s.v 209 8 72 142,
    accept s.w 8 72 142 209,
    seen3 (match2301 s.v s.w s.h 8 72 142 209 (s.stay 0 0 6 1 rfl)),
    accept s.v 72 8 142 209,
    accept s.w 72 8 142 209,
    seen3 (match2310 s.v s.w s.h 8 72 142 209 (s.stay 0 0 6 1 rfl)),
    accept s.v 8 72 142 209,
    cut1n s.w 209 142 208 rfl,
    accept s.w 209 8 72 142,
    seen3 (match1230 s.v s.w s.h 8 72 142 209 (s.stay 0 0 6 1 rfl)),
    seen3 (match0231 s.v s.w s.h 8 72 142 209 (s.stay 0 0 6 1 rfl)),
    cut1p s.v 138 213 136 rfl,
    cut2p s.v 138 213 212 rfl,
    accept s.v 138 8 72 213,
    cut1n s.v 213 138 212 rfl,
    cut1n s.v 213 138 209 rfl,
    accept s.v 213 8 72 138,
    accept s.w 8 72 138 213,
    seen3 (match2301 s.v s.w s.h 8 72 138 213 (s.stay 0 0 2 5 rfl)),
    seen01 (match2301 s.v s.w s.h 8 72 138 213 (s.stay 0 0 2 5 rfl)),
    accept s.v 72 8 138 213,
    seen3 (match1302 s.v s.w s.h 8 72 138 213 (s.stay 0 0 2 5 rfl)),
    seen01 (match1302 s.v s.w s.h 8 72 138 213 (s.stay 0 0 2 5 rfl)),
    seen3 (match1203 s.v s.w s.h 8 72 138 213 (s.stay 0 0 2 5 rfl)),
    seen01 (match1203 s.v s.w s.h 8 72 138 213 (s.stay 0 0 2 5 rfl)),
    accept s.w 72 8 138 213,
    seen3 (match2310 s.v s.w s.h 8 72 138 213 (s.stay 0 0 2 5 rfl)),
    seen01 (match2310 s.v s.w s.h 8 72 138 213 (s.stay 0 0 2 5 rfl)),
    accept s.v 8 72 138 213,
    seen3 (match0312 s.v s.w s.h 8 72 138 213 (s.stay 0 0 2 5 rfl)),
    seen01 (match0213 s.v s.w s.h 8 72 138 213 (s.stay 0 0 2 5 rfl)),
    cut2p s.w 138 213 212 rfl,
    accept s.w 138 8 72 213,
    seen3 (match1320 s.v s.w s.h 8 72 138 213 (s.stay 0 0 2 5 rfl)),
    seen3 (match0321 s.v s.w s.h 8 72 138 213 (s.stay 0 0 2 5 rfl)),
    cut1n s.w 213 138 212 rfl,
    cut1n s.w 213 138 209 rfl,
    accept s.w 213 8 72 138,
    seen3 (match1230 s.v s.w s.h 8 72 138 213 (s.stay 0 0 2 5 rfl)),
    seen3 (match0231 s.v s.w s.h 8 72 138 213 (s.stay 0 0 2 5 rfl)),
    seen01 (match0231 s.v s.w s.h 8 72 138 213 (s.stay 0 0 2 5 rfl)),
    tNeg s.v 8 64 139,
    tNeg s.v 8 64 213,
    tPos s.v 8 72 128,
    tPos s.v 8 72 136,
    tPos s.v 8 72 137,
    tPos s.v 8 72 138,
    tPos s.v 8 72 139,
    tPos s.v 8 72 140,
    tPos s.v 8 72 192,
    tPos s.v 8 72 209,
    tPos s.v 8 72 210,
    tPos s.v 8 72 212,
    tPos s.v 8 72 213,
    tNeg s.v 8 73 136,
    tNeg s.v 8 73 208,
    tNeg s.v 8 74 136,
    tNeg s.v 8 74 208,
    tPos s.v 8 74 209,
    tNeg s.v 8 75 208,
    tNeg s.v 8 76 136,
    tPos s.v 8 76 138,
    tNeg s.v 8 78 136,
    tNeg s.v 8 128 213,
    tPos s.v 8 136 192,
    tPos s.v 8 136 208,
    tPos s.v 8 136 209,
    tPos s.v 8 136 213,
    tPos s.v 8 136 214,
    tNeg s.v 8 138 208,
    tNeg s.v 8 138 212,
    tPos s.v 8 139 192,
    tNeg s.v 8 139 208,
    tPos s.v 8 139 212,
    tNeg s.v 8 142 208,
    tNeg s.v 72 128 213,
    tPos s.v 72 136 192,
    tPos s.v 72 136 208,
    tPos s.v 72 136 209,
    tPos s.v 72 136 210,
    tPos s.v 72 136 212,
    tPos s.v 72 136 213,
    tNeg s.v 72 137 208,
    tNeg s.v 72 137 210,
    tPos s.v 72 137 212,
    tPos s.v 72 138 192,
    tNeg s.v 72 138 192,
    tNeg s.v 72 138 208,
    tPos s.v 72 138 209,
    tNeg s.v 72 138 209,
    tPos s.v 72 138 212,
    tNeg s.v 72 138 212,
    tNeg s.v 72 139 208,
    tPos s.v 72 140 192,
    tPos s.v 72 140 209,
    tNeg s.v 72 142 208,
    tPos s.v 0 72 136,
    tNeg s.v 0 72 138,
    tNeg s.v 0 72 139,
    tNeg s.v 0 72 192,
    tPos s.v 0 72 208,
    tNeg s.v 0 72 209,
    tNeg s.v 0 72 213,
    tPos s.v 0 74 208,
    tNeg s.v 0 74 209,
    tPos s.v 0 76 192,
    tPos s.v 0 78 208,
    tNeg s.v 0 136 192,
    tPos s.v 0 136 208,
    tNeg s.v 0 136 209,
    tNeg s.v 0 136 212,
    tNeg s.v 0 136 213,
    tPos s.v 0 138 208,
    tNeg s.v 0 138 209,
    tPos s.v 0 139 192,
    tPos s.v 0 139 208,
    tPos s.v 0 142 208,
    tNeg s.v 9 64 208,
    tPos s.v 9 64 210,
    tPos s.v 9 72 136,
    tNeg s.v 9 72 138,
    tNeg s.v 9 72 212,
    tPos s.v 9 74 136,
    tPos s.v 9 74 208,
    tNeg s.v 9 74 208,
    tPos s.v 9 76 208,
    tNeg s.v 9 136 192,
    tPos s.v 9 136 208,
    tNeg s.v 9 136 210,
    tNeg s.v 9 136 212,
    tPos s.v 9 138 208,
    tNeg s.v 9 138 208,
    tNeg s.v 64 136 192,
    tPos s.v 64 136 208,
    tPos s.v 64 138 192,
    tPos s.v 64 138 208,
    tNeg s.v 74 136 192,
    tPos s.v 74 136 208,
    tNeg s.v 74 136 209,
    tNeg s.v 74 136 212,
    tPos s.v 10 72 136,
    tNeg s.v 10 72 209,
    tPos s.v 10 136 208,
    tNeg s.v 10 136 212,
    tPos s.v 12 72 136,
    tNeg s.v 12 72 138,
    tNeg s.v 12 136 192,
    tPos s.v 12 136 208,
    tNeg s.v 12 136 209,
    tPos s.v 12 138 192,
    tNeg s.v 73 136 192,
    tPos s.v 73 136 208,
    tNeg s.v 73 136 212,
    tPos s.v 73 138 192,
    tPos s.v 73 138 208,
    tNeg s.v 76 136 192,
    tPos s.v 76 136 208,
    tPos s.v 76 138 192,
    tNeg s.v 13 64 208,
    tPos s.v 13 72 136,
    tNeg s.v 13 128 208,
    tPos s.v 13 136 208,
    tPos s.v 11 72 208,
    tPos s.v 11 136 208,
    tPos s.w 13 72 208,
    tPos s.w 13 136 208,
    tPos s.w 72 136 208,
    tNeg s.w 72 136 208,
    tPos s.w 72 136 212,
    tNeg s.w 72 136 212,
    tPos s.w 72 137 212,
    tPos s.w 72 138 208,
    tNeg s.w 72 138 208,
    tNeg s.w 72 138 209,
    tPos s.w 72 138 212,
    tNeg s.w 72 138 212,
    tNeg s.w 72 139 208,
    tNeg s.w 72 142 208,
    tPos s.w 10 72 208,
    tPos s.w 10 73 208,
    tPos s.w 10 136 208,
    tPos s.w 9 72 136,
    tNeg s.w 9 72 136,
    tPos s.w 9 72 138,
    tNeg s.w 9 72 138,
    tNeg s.w 9 72 140,
    tPos s.w 9 72 208,
    tNeg s.w 9 72 208,
    tPos s.w 9 72 212,
    tNeg s.w 9 72 212,
    tPos s.w 9 74 136,
    tNeg s.w 9 74 136,
    tPos s.w 9 74 208,
    tNeg s.w 9 74 208,
    tPos s.w 9 76 136,
    tPos s.w 9 76 208,
    tPos s.w 9 78 208,
    tPos s.w 9 136 208,
    tNeg s.w 9 136 208,
    tPos s.w 9 136 212,
    tNeg s.w 9 136 212,
    tPos s.w 9 138 208,
    tPos s.w 76 136 208,
    tNeg s.w 76 136 208,
    tNeg s.w 76 138 208,
    tNeg s.w 12 72 136,
    tPos s.w 12 72 138,
    tPos s.w 12 72 208,
    tNeg s.w 12 72 208,
    tPos s.w 12 74 208,
    tPos s.w 12 136 208,
    tNeg s.w 12 136 208,
    tPos s.w 12 138 208,
    tPos s.w 74 136 208,
    tNeg s.w 74 136 208,
    tPos s.w 74 136 212,
    tNeg s.v 78 128 208,
    tPos s.v 78 136 208,
    tPos s.w 8 72 136,
    tNeg s.w 8 72 136,
    tPos s.w 8 72 137,
    tNeg s.w 8 72 137,
    tPos s.w 8 72 138,
    tNeg s.w 8 72 138,
    tPos s.w 8 72 208,
    tNeg s.w 8 72 208,
    tPos s.w 8 72 209,
    tNeg s.w 8 72 209,
    tPos s.w 8 72 212,
    tNeg s.w 8 72 212,
    tNeg s.w 8 72 214,
    tPos s.w 8 73 136,
    tNeg s.w 8 73 136,
    tPos s.w 8 73 208,
    tNeg s.w 8 73 208,
    tPos s.w 8 74 136,
    tNeg s.w 8 74 136,
    tPos s.w 8 74 208,
    tNeg s.w 8 74 208,
    tPos s.w 8 74 212,
    tNeg s.w 8 74 212,
    tNeg s.w 8 75 136,
    tNeg s.w 8 75 208,
    tNeg s.w 8 76 136,
    tNeg s.w 8 76 208,
    tNeg s.w 8 78 208,
    tPos s.w 8 136 208,
    tNeg s.w 8 136 208,
    tPos s.w 8 136 209,
    tPos s.w 8 136 212,
    tNeg s.w 8 136 212,
    tNeg s.w 8 136 214,
    tPos s.w 8 137 212,
    tPos s.w 8 138 208,
    tNeg s.w 8 138 208,
    tNeg s.w 8 138 209,
    tPos s.w 8 138 212,
    tNeg s.w 8 138 212,
    tPos s.w 8 139 208,
    tNeg s.w 8 139 208,
    tNeg s.w 8 140 208,
    tNeg s.w 8 142 208,
    tPos s.w 78 136 208,
    tPos s.w 73 136 208,
    tNeg s.w 73 136 208,
    tPos s.w 73 138 208,
    tNeg s.v 77 128 208,
    tPos s.v 75 136 208,
    tPos s.w 75 136 208]

end EfTwin

theorem ef1_four_pair_propagation (v w : ℕ → ℝ) (h : ℕ → Prop) (q p : ℕ)
    (sepV : ∀ i j : ℕ, i / 64 ≠ j / 64 → v i ≠ v j)
    (sepW : ∀ i j : ℕ, i / 64 ≠ j / 64 → w i ≠ w j)
    (base : EfTwin.plane v) (up : EfTwin.upper v q) (down : EfTwin.lower v p)
    (stay : EfTwin.closed v w h 136 208) (move : EfTwin.closed v w h 152 192) :
    EfTwin.spread v := by
  by_contra non
  exact EfTwin.impossible ⟨v,w,h,q,p,sepV,sepW,base,up,down,stay,move,non⟩


namespace EfTwinBridge
open Finset
open EfBridge (Slot Bag Frame New active slot low short failed bit_cut partitioned mask_split
  singleton_mask empty_mask up down all_moves)
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

variable {m : ℕ}

def profile (v w : Bag m → ℝ) : EfVacant.TripleProfile m :=
  fun i => if i = 2 then w else v

/-- The two specified observers with the common ranking each share a shortening
with a possible spare, possibly on different witness boards. -/
def two (v w : Bag m → ℝ) :=
  ∃ X R, EfVacant.Available (profile v w) X R ∧
    (∃ y, EfVacant.Short y (R 0) ∧ EfVacant.possible (profile v w) y) ∧
    (∃ z, EfVacant.Short z (R 1) ∧ EfVacant.possible (profile v w) z)

/-- Bits 0, 1 and 2 place the lower movers. Bit 3 retains the local marker.
Bit 4 places the marker originally in slot 3. -/
def extra (F : Frame m) (s : Slot) (i : Fin 5) : Bag m :=
  ![{F.L 0},{F.L 1},{F.L 2},F.U s,F.U 3] i

def decode (F : Frame m) (n : ℕ) : Bag m :=
  (F.S (slot n) \ F.U (slot n)) ∪
    (univ.filter (fun i => active n i)).biUnion (extra F (slot n))

lemma mem_decode (F : Frame m) (n : ℕ) (x : Fin m) :
    x ∈ decode F n ↔ (x ∈ F.S (slot n) ∧ x ∉ F.U (slot n)) ∨
      ∃ i, active n i = true ∧ x ∈ extra F (slot n) i := by
  simp [decode]

lemma mem_forms (F : Frame m) (n : ℕ) (x : Fin m) :
    x ∈ decode F n ↔ (x ∈ F.S (slot n) ∧ x ∉ F.U (slot n)) ∨
      (active n 3 = true ∧ x ∈ F.U (slot n)) ∨
      (active n 4 = true ∧ x ∈ F.U 3) ∨
      ∃ i : New, active n (low i) = true ∧ x = F.L i := by
  rw [mem_decode]
  have lo (i : New) : extra F (slot n) (low i) = {F.L i} := by fin_cases i <;> rfl
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨i,hi,hx⟩
    by_cases e : i.val < 3
    · let k : New := ⟨i.val,e⟩
      have eq : i = low k := rfl
      rw [eq,lo,mem_singleton] at hx
      exact Or.inr (.inr ⟨k,hi,hx⟩)
    rcases (show i = 3 ∨ i = 4 by omega) with rfl|rfl
    · exact .inl ⟨hi,hx⟩
    exact .inr (.inl ⟨hi,hx⟩)
  rintro (⟨ht,hx⟩|⟨ht,hx⟩|⟨i,hi,hx⟩)
  · exact ⟨3,ht,hx⟩
  · exact ⟨4,ht,hx⟩
  exact ⟨low i,hi,by rwa [lo,mem_singleton]⟩

lemma one_extra (F : Frame m) (s : Slot) (i : Fin 5) :
    ∀ x ∈ extra F s i, ∀ y ∈ extra F s i, x = y := by
  fin_cases i
  · simp [extra]
  · simp [extra]
  · simp [extra]
  · exact F.one s
  exact F.one 3

lemma cut_short (F : Frame m) (n z : ℕ) (hn : n < 256) (hc : EfPivot.cut n z) :
    short (decode F n) (decode F z) := by
  unfold EfPivot.cut at hc
  rw [Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at hc
  rcases hc with rfl|⟨k,hk,h⟩
  · exact .inl rfl
  obtain ⟨i,hi⟩ : ∃ i : Fin 5, k = EfBridge.bit i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    exact ⟨4,rfl⟩
  subst k
  rw [Bool.and_eq_true] at h
  obtain ⟨act,hz⟩ := h
  rw [beq_iff_eq] at hz
  subst z
  obtain ⟨same,del⟩ := bit_cut ⟨n,hn⟩ i act
  have sub : decode F (n - EfBridge.bit i) ⊆ decode F n := by
    intro x hx
    rw [mem_decode,same] at hx
    rw [mem_decode]
    rcases hx with a|⟨j,hj,hx⟩
    · exact .inl a
    exact .inr ⟨j,((del j).mp hj).1,hx⟩
  have diff (x) (hx : x ∈ decode F n) (hz : x ∉ decode F (n - EfBridge.bit i)) :
      x ∈ extra F (slot n) i := by
    rw [mem_decode] at hx
    rw [mem_decode,same] at hz
    rcases hx with a|⟨j,hj,hx⟩
    · exact (hz (.inl a)).elim
    by_cases e : j = i
    · exact e ▸ hx
    exact (hz (.inr ⟨j,(del j).mpr ⟨hj,e⟩,hx⟩)).elim
  by_cases eq : decode F (n - EfBridge.bit i) = decode F n
  · exact .inl eq
  have ex : ∃ x ∈ decode F n, x ∉ decode F (n - EfBridge.bit i) := by
    by_contra! h
    exact eq (Subset.antisymm sub (fun _ => h _))
  obtain ⟨x,hx,hz⟩ := ex
  refine .inr ⟨x,hx,?_⟩
  ext y
  rw [mem_erase]
  refine ⟨fun hy => ⟨fun e => hz (e ▸ hy),sub hy⟩,?_⟩
  rintro ⟨ne,hy⟩
  by_contra ny
  exact ne (one_extra F _ _ _ (diff y hy ny) _ (diff x hx hz))

lemma private_mem (F : Frame m) {s : Slot} {x : Fin m} (hx : x ∈ F.S s)
    (hu : x ∉ F.U s) (n : ℕ) : x ∈ decode F n ↔ slot n = s := by
  have none (j) : x ∉ F.U j := by
    intro h
    have e := F.apart (F.inside j h) hx
    subst j
    exact hu h
  rw [mem_forms]
  constructor
  · rintro (⟨h,_⟩|⟨_,h⟩|⟨_,h⟩|⟨i,_,e⟩)
    · exact F.apart h hx
    · exact (none _ h).elim
    · exact (none _ h).elim
    exact (F.fresh i s (e ▸ hx)).elim
  intro he
  exact Or.inl ⟨he.symm ▸ hx,none _⟩

noncomputable def rank (F : Frame m) (v : Bag m → ℝ) (n : ℕ) :=
  if n < 256 then v (decode F n) else EfBridge.top v + (n : ℝ)

lemma rank_code (F : Frame m) (v : Bag m → ℝ) (n : ℕ) (hn : n < 256) :
    rank F v n = v (decode F n) := if_pos hn

lemma rank_sep (F : Frame m) (v : Bag m → ℝ) (hv : Function.Injective v)
    (i j : ℕ) (hne : i / 64 ≠ j / 64) : rank F v i ≠ rank F v j := by
  have ub (X : Bag m) : v X ≤ EfBridge.top v := le_sup' v (mem_univ X)
  unfold rank
  split_ifs with hi hj
  · have ne : slot i ≠ slot j := by
      unfold slot
      intro e
      have eq := congrArg Fin.val e
      dsimp only at eq
      omega
    obtain ⟨x,hx,hu⟩ := F.keep (slot i)
    intro e
    apply ne
    have hi' := (private_mem F hx hu i).mpr rfl
    rw [hv e] at hi'
    exact ((private_mem F hx hu j).mp hi').symm
  · have p : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    exact ne_of_lt ((ub _).trans_lt (lt_add_of_pos_right _ p))
  · have p : 0 < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
    exact ne_of_gt ((ub _).trans_lt (lt_add_of_pos_right _ p))
  intro e
  apply hne
  have eq : i = j := by exact_mod_cast (add_left_cancel e : (i : ℝ) = (j : ℝ))
  rw [eq]

/-- A marker code is high when the corresponding real bundle is absent from
the shortenings of all available spares. -/
def high (F : Frame m) (v w : Bag m → ℝ) (n : ℕ) :=
  ¬ EfVacant.possible (profile v w) (decode F n)

lemma cut_lt {n z : ℕ} (hn : n < 256) (h : EfPivot.cut n z) : z < 256 := by
  unfold EfPivot.cut at h
  rw [Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at h
  rcases h with rfl|⟨t,_,ht⟩
  · exact hn
  rw [Bool.and_eq_true] at ht
  have eq := beq_iff_eq.mp ht.2
  omega

lemma passes (F : Frame m) (u : Bag m → ℝ) {a b : ℕ} (ha : a < 256) (hb : b < 256)
    (disj : ∀ x ∈ decode F a, x ∉ decode F b)
    (ok : ¬ EfPivot.bad (rank F u) a b) :
    EfVacant.Test u (decode F a) (decode F b) := by
  by_contra nope
  obtain ⟨l,r⟩ := failed u _ _ disj nope
  apply ok
  constructor
  · intro z hz
    rw [rank_code F u _ (cut_lt ha hz),rank_code F u _ hb]
    exact l _ (cut_short F _ _ ha hz)
  intro z hz
  rw [rank_code F u _ ha,rank_code F u _ (cut_lt hb hz)]
  exact r _ (cut_short F _ _ hb hz)

/-- A comparison that passes the marker test passes in the actual allocation.
The spare and the two witnesses may all come from different allocations. -/
lemma blocked (F : Frame m) (v w : Bag m → ℝ) (no : ¬ two v w)
    (a b c d : ℕ) (bound : ∀ s : Slot, ![a,b,c,d] s < 256)
    (full : partitioned (fun s => decode F (![a,b,c,d] s))) :
    EfTwin.blocked (rank F v) (rank F w) (high F v w) a b c d := by
  classical
  let B : Slot → ℕ := ![a,b,c,d]
  let A := fun s : Slot => decode F (B s)
  change ∀ (f : Fin 3 → Slot) (t : Slot), Function.Injective f → (∀ i, f i ≠ t) →
    (∀ i j, f i ≠ j → ¬ EfPivot.bad (if i = 2 then rank F w else rank F v)
      (B (f i)) (B j)) →
    (∀ z, EfPivot.cut (B t) z → ¬ high F v w z) ∧
    ((∀ z, EfPivot.cut (B (f 0)) z → high F v w z) ∨
     (∀ z, EfPivot.cut (B (f 1)) z → high F v w z))
  intro f t inj free test
  have win (i : Fin 3) (j : Slot) : EfVacant.Test (profile v w i) (A (f i)) (A j) := by
    by_cases e : f i = j
    · subst j
      exact .inl le_rfl
    have disj (x : Fin m) (hx : x ∈ A (f i)) (hy : x ∈ A j) : False := by
      obtain ⟨s,hs⟩ := full x
      exact e (((hs (f i)).mp hx).trans ((hs j).mp hy).symm)
    apply passes F (profile v w i) (bound (f i)) (bound j) disj
    by_cases last : i = 2
    · simpa only [profile,if_pos last] using test i j e
    simpa only [profile,if_neg last] using test i j e
  have av : EfVacant.Available (profile v w) (A t) (fun i => A (f i)) := by
    refine ⟨⟨A,?_,f,inj,t,free,rfl,fun i => rfl⟩,fun i => win i t,fun i j => win i (f j)⟩
    intro x
    obtain ⟨s,hs⟩ := full x
    exact ⟨s,(hs s).mpr rfl,fun j hj => (hs j).mp hj⟩
  constructor
  · intro z hz absent
    exact absent ⟨_,_,av,cut_short F _ _ (bound t) hz⟩
  by_cases hit : ∃ z, EfPivot.cut (B (f 0)) z ∧ EfVacant.possible (profile v w) (decode F z)
  · obtain ⟨z,hz,pz⟩ := hit
    right
    intro y hy py
    exact no ⟨_,_,av,⟨_,cut_short F _ _ (bound (f 0)) hz,pz⟩,
      ⟨_,cut_short F _ _ (bound (f 1)) hy,py⟩⟩
  left
  intro z hz pz
  exact hit ⟨z,hz,pz⟩

/-- In the transferred placement the erasable marker of slot 3 goes to slot 2. -/
def offset (moved : Bool) : Slot → ℕ :=
  ![8,72,if moved then 152 else 136,if moved then 192 else 208]

def entry (moved : Bool) (K : Slot → Fin 8) (s : Slot) := offset moved s + (K s).val

lemma read_entry : ∀ moved : Bool, ∀ s : Slot, ∀ n : Fin 8,
    offset moved s + n.val < 256 ∧ slot (offset moved s + n.val) = s ∧
    (active (offset moved s + n.val) 3 = true ↔ s ≠ 3) ∧
    (active (offset moved s + n.val) 4 = true ↔
      (moved = false ∧ s = 3) ∨ (moved = true ∧ s = 2)) ∧
    ∀ i : New, active (offset moved s + n.val) (low i) = active n.val (low i) := by
  decide +kernel

lemma entry_mem (F : Frame m) (t : Bool) (K : Slot → Fin 8) (s : Slot) (x : Fin m) :
    x ∈ decode F (entry t K s) ↔
      (x ∈ F.S s ∧ (s ≠ 3 ∨ x ∉ F.U 3)) ∨
      (((t = false ∧ s = 3) ∨ (t = true ∧ s = 2)) ∧ x ∈ F.U 3) ∨
      ∃ i : New, active (K s).val (low i) = true ∧ x = F.L i := by
  obtain ⟨_,hs,hr,hb,hl⟩ := read_entry t s (K s)
  rw [mem_forms]
  unfold entry
  simp only [hs,hr,hb,hl]
  by_cases e : s = 3
  · subst s
    simp
  have h : x ∈ F.U s → x ∈ F.S s := fun a => F.inside s a
  simp only [e]
  tauto

lemma partition (F : Frame m) (t : Bool) (K : Slot → Fin 8)
    (hk : ∀ i : New, ∃ j : Slot, ∀ s : Slot, active (K s).val (low i) = true ↔ s = j) :
    partitioned (fun s => decode F (entry t K s)) := by
  intro x
  rcases F.cover x with ⟨r,hx⟩ | ⟨i,rfl⟩
  · have he (s) : x ∈ F.S s ↔ s = r :=
      ⟨fun h => F.apart h hx,fun e => e.symm ▸ hx⟩
    have hn (i) : x ≠ F.L i := fun h => F.fresh i r (h ▸ hx)
    by_cases hu : x ∈ F.U 3
    · have hr : r = 3 := F.apart hx (F.inside _ hu)
      subst r
      refine ⟨if t then 2 else 3,?_⟩
      intro s
      rw [entry_mem]
      cases t <;> simp [he,hu,hn]
    refine ⟨r,?_⟩
    intro s
    rw [entry_mem]
    simp [he,hu,hn]
  obtain ⟨j,hj⟩ := hk i
  refine ⟨j,?_⟩
  intro s
  have hu : F.L i ∉ F.U 3 := fun h => F.fresh i 3 (F.inside _ h)
  rw [entry_mem]
  simp [F.fresh,hu,F.inj.eq_iff,hj]

lemma closed (F : Frame m) (v w : Bag m → ℝ) (no : ¬ two v w) (t : Bool) :
    EfTwin.closed (rank F v) (rank F w) (high F v w) (offset t 2) (offset t 3) := by
  intro a b c d hm
  have sum : a+b+c+d = 7 := by
    unfold EfPivot.masks at hm
    rw [Bool.and_eq_true] at hm
    exact beq_iff_eq.mp hm.2
  let K : Slot → Fin 8 := ![⟨a,by omega⟩,⟨b,by omega⟩,⟨c,by omega⟩,⟨d,by omega⟩]
  have hk := mask_split (K 0) (K 1) (K 2) (K 3) hm
  have full := partition F t K hk
  have eq : ![8+a,72+b,offset t 2+c,offset t 3+d] = entry t K := by
    funext s
    fin_cases s <;> rfl
  apply blocked F v w no
  · rw [eq]
    exact fun s => (read_entry t s (K s)).1
  rw [eq]
  exact full

lemma original (F : Frame m) (s : Slot) : decode F (offset false s) = F.S s := by
  have e : offset false s = entry false (fun _ => 0) s := rfl
  ext x
  rw [e,entry_mem]
  have h : x ∈ F.U 3 → x ∈ F.S 3 := fun a => F.inside 3 a
  change (_ ∨ _ ∨ ∃ i : New, active 0 (low i) = true ∧ _) ↔ _
  simp only [empty_mask,Bool.false_eq_true,false_and,exists_false,or_false]
  by_cases eq : s = 3
  · subst s
    simp
    tauto
  simp [eq]

lemma added (F : Frame m) (s : Slot) (i : New) :
    decode F (offset false s + EfBridge.bit (low i)) = insert (F.L i) (F.S s) := by
  let k : Fin 8 := ⟨EfBridge.bit (low i),by fin_cases i <;> decide⟩
  ext x
  change x ∈ decode F (entry false (fun _ => k) s) ↔ _
  rw [entry_mem,mem_insert]
  have h : x ∈ F.U 3 → x ∈ F.S 3 := fun a => F.inside 3 a
  change (_ ∨ _ ∨ ∃ j : New, active (EfBridge.bit (low i)) (low j) = true ∧ _) ↔ _
  simp only [singleton_mask]
  by_cases eq : s = 3
  · subst s
    simp
    tauto
  simp [eq,or_comm]

lemma removed (F : Frame m) (s : Slot) :
    decode F (64 * s.val) = F.S s \ F.U s := by
  have e : slot (64 * s.val) = s := by fin_cases s <;> rfl
  have f (i) : active (64 * s.val) i = false := by fin_cases s <;> fin_cases i <;> rfl
  ext x
  rw [mem_decode,e,mem_sdiff]
  simp [f]

lemma rank_original (F : Frame m) (v : Bag m → ℝ) (s : Slot) :
    rank F v (offset false s) = v (F.S s) := by
  rw [rank_code,original]
  fin_cases s <;> decide

lemma rank_removed (F : Frame m) (v : Bag m → ℝ) (s : Slot) :
    rank F v (64 * s.val) = v (F.S s \ F.U s) := by
  rw [rank_code,removed]
  omega

lemma rank_added (F : Frame m) (v : Bag m → ℝ) (s : Slot) (i : New) :
    rank F v (offset false s + EfBridge.bit (low i)) = v (insert (F.L i) (F.S s)) := by
  rw [rank_code,added]
  fin_cases s <;> fin_cases i <;> decide

lemma upper (F : Frame m) (v : Bag m → ℝ) (q : Slot) (u : up F v q) :
    EfTwin.upper (rank F v) q.val := by
  have lo (s : Slot) (hs : s < q) : rank F v (offset false q) < rank F v (64 * s.val) := by
    rw [rank_original,rank_removed]
    exact (u s).1 hs
  have hi (s : Slot) (hs : q < s) : rank F v (64 * s.val) < rank F v (offset false q) := by
    rw [rank_original,rank_removed]
    exact (u s).2 hs
  refine ⟨by omega,?_,?_,?_,?_⟩
  · intro eq
    have eq' : q = 0 := Fin.ext eq
    subst q
    exact ⟨hi 1 (by decide),hi 2 (by decide),hi 3 (by decide)⟩
  · intro eq
    have eq' : q = 1 := Fin.ext eq
    subst q
    exact ⟨lo 0 (by decide),hi 2 (by decide),hi 3 (by decide)⟩
  · intro eq
    have eq' : q = 2 := Fin.ext eq
    subst q
    exact ⟨lo 0 (by decide),lo 1 (by decide),hi 3 (by decide)⟩
  intro eq
  have eq' : q = 3 := Fin.ext eq
  subst q
  exact ⟨lo 0 (by decide),lo 1 (by decide),lo 2 (by decide)⟩

lemma lower (F : Frame m) (v : Bag m → ℝ) (p : Slot) (d : down F v p) :
    EfTwin.lower (rank F v) p.val := by
  obtain ⟨hp,hx,hy,hz,hw⟩ := d
  have ax : rank F v (offset false p) < rank F v (offset false 0 + EfBridge.bit (low 0)) := by
    rw [rank_original,rank_added]
    exact hx
  have dz : rank F v (offset false 3 + EfBridge.bit (low 2)) < rank F v (offset false p) := by
    rw [rank_original,rank_added]
    exact hw
  refine ⟨by rcases hp with rfl|rfl <;> decide,?_,?_⟩
  · intro e
    have eq : p = 1 := Fin.ext e
    have cy : rank F v (offset false 2 + EfBridge.bit (low 1)) < rank F v (offset false p) := by
      rw [rank_original,rank_added]
      exact hy eq
    subst p
    exact ⟨ax,cy,dz⟩
  intro e
  have eq : p = 2 := Fin.ext e
  have by' : rank F v (offset false p) < rank F v (offset false 1 + EfBridge.bit (low 1)) := by
    rw [rank_original,rank_added]
    exact hz eq
  subst p
  exact ⟨ax,by',dz⟩

end EfTwinBridge

open EfBridge (Slot Bag Frame up down all_moves low) in
theorem ef1_four_pair_actual (m : ℕ) (F : Frame m) (v w : Bag m → ℝ)
    (q p : Slot) (hv : Function.Injective v) (hw : Function.Injective w)
    (sorted : StrictMono (fun s => v (F.S s)))
    (u : up F v q) (d : down F v p) (no : ¬ EfTwinBridge.two v w) :
    all_moves F v := by
  have base : EfTwin.plane (EfTwinBridge.rank F v) := by
    have r0 : EfTwinBridge.rank F v 8 = v (F.S 0) := EfTwinBridge.rank_original F v 0
    have r1 : EfTwinBridge.rank F v 72 = v (F.S 1) := EfTwinBridge.rank_original F v 1
    have r2 : EfTwinBridge.rank F v 136 = v (F.S 2) := EfTwinBridge.rank_original F v 2
    have r3 : EfTwinBridge.rank F v 208 = v (F.S 3) := EfTwinBridge.rank_original F v 3
    rw [EfTwin.plane, r0, r1, r2, r3]
    exact ⟨sorted (by decide), sorted (by decide), sorted (by decide)⟩
  have sp : EfTwin.spread (EfTwinBridge.rank F v) :=
    ef1_four_pair_propagation (EfTwinBridge.rank F v) (EfTwinBridge.rank F w) (EfTwinBridge.high F v w) q.val p.val
      (EfTwinBridge.rank_sep F v hv) (EfTwinBridge.rank_sep F w hw) base (EfTwinBridge.upper F v q u) (EfTwinBridge.lower F v p d)
      (EfTwinBridge.closed F v w no false) (EfTwinBridge.closed F v w no true)
  intro i
  have mem_list : EfBridge.bit (low i) ∈ [1, 2, 4] := by
    fin_cases i <;> decide
  have hsp := sp (EfBridge.bit (low i)) mem_list
  have r8 : EfTwinBridge.rank F v (8 + EfBridge.bit (low i)) = v (insert (F.L i) (F.S 0)) :=
    EfTwinBridge.rank_added F v 0 i
  have r72 : EfTwinBridge.rank F v (72 + EfBridge.bit (low i)) = v (insert (F.L i) (F.S 1)) :=
    EfTwinBridge.rank_added F v 1 i
  have r136 : EfTwinBridge.rank F v (136 + EfBridge.bit (low i)) = v (insert (F.L i) (F.S 2)) :=
    EfTwinBridge.rank_added F v 2 i
  have r208 : EfTwinBridge.rank F v (208 + EfBridge.bit (low i)) = v (insert (F.L i) (F.S 3)) :=
    EfTwinBridge.rank_added F v 3 i
  have r2 : EfTwinBridge.rank F v 136 = v (F.S 2) := EfTwinBridge.rank_original F v 2
  have r1 : EfTwinBridge.rank F v 72 = v (F.S 1) := EfTwinBridge.rank_original F v 1
  rw [r2,r8,r72,r136,r208,r1] at hsp
  exact hsp

/- Uses Ef1FourStrictCommon, Ef1FourUnpad, Ef1FourVacancyLayers, and the
actual-frame propagation lemma for the profile with two equal rows. -/

namespace EfTwinAssembly
open EfBox EfBridge EfLower EfLocal Finset
open EfTwinBridge (profile)
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {m : ℕ}

/-- Fix the last observer at a favorite slot. Each other observer can
exchange with the spare while the last observer stays put. -/
lemma all_flex (v w : EfVacant.Bag m → ℝ) (A : Slot → EfVacant.Bag m) (part : partitioned A)
    (win : ∀ i j, i ≠ j → winner v (A i) (A j)) : EfTwinBridge.two v w := by
  obtain ⟨t,_,best⟩ := exists_max_image univ (fun s => w (A s)) univ_nonempty
  have hp : ∀ g, ∃! s, g ∈ A s := by
    intro g
    obtain ⟨s,hs⟩ := part g
    exact ⟨s,(hs s).mpr rfl,fun j hj => (hs j).mp hj⟩
  let σ := Equiv.swap t (2 : Slot)
  have fixed : σ 2 = t := Equiv.swap_apply_right _ _
  have seat (a : New → Slot) (d : Slot) (last : a 2 = 2)
      (inj : ∀ i j, a i = a j → i = j) (avoid : ∀ i, a i ≠ d) :
      EfVacant.Available (profile v w) (A (σ d)) (fun i => A (σ (a i))) := by
    have ok (i : New) (s : Slot) : winner (profile v w i) (A (σ (a i))) (A s) := by
      by_cases e : i = 2
      · subst i
        change winner w (A (σ (a 2))) (A s)
        rw [last,fixed]
        exact .inl (best s (mem_univ s))
      rw [profile,if_neg e]
      by_cases ne : σ (a i) = s
      · rw [ne]
        exact .inl le_rfl
      exact win _ _ ne
    exact ⟨⟨A,hp,(fun i => σ (a i)),fun i j e => inj i j (σ.injective e),
      σ d,fun i e => avoid i (σ.injective e),rfl,fun _ => rfl⟩,
      fun i => ok i (σ d),fun i j => ok i (σ (a j))⟩
  have start := seat ![0,1,2] 3 rfl (by decide) (by decide)
  have left := seat ![3,1,2] 0 rfl (by decide) (by decide)
  have right := seat ![0,3,2] 1 rfl (by decide) (by decide)
  exact ⟨_,_,start,
    ⟨A (σ 0),.inl rfl,_,_,left,.inl rfl⟩,A (σ 1),.inl rfl,_,_,right,.inl rfl⟩

/-- At the least pivot all final bundles are below its score, so a source
can erase its mover. At the greatest pivot erase the rival's mover. -/
lemma pair_middle (F : Frame m) (v w : EfVacant.Bag m → ℝ)
    (sorted : StrictMono (fun s => v (F.S s))) (no : ¬ EfTwinBridge.two v w)
    (x y z p : Slot)
    (t : crossing (fun s => v (F.S s)) (fun i s => v (insert (F.L i) (F.S s))) x y z p) :
    p = 1 ∨ p = 2 := by
  by_contra bad
  have ex : p = 0 ∨ p = 3 :=
    (by decide +kernel : ∀ z : Slot, ¬ (z = 1 ∨ z = 2) → z = 0 ∨ z = 3) p bad
  obtain ⟨d,inj,avoid,hits,turn⟩ := encoding F v x y z p t
  have part := parts F d
  have cmp (s : Slot) : short (filled F d s) (F.S s) ∧
      (s ≤ p → v (F.S p) ≤ v (filled F d s)) ∧
      (p ≤ s → v (filled F d s) ≤ v (F.S p)) := by
    by_cases e : s = p
    · subst s
      rw [untouched F d p avoid]
      exact ⟨Or.inl rfl,fun _ => le_rfl,fun _ => le_rfl⟩
    obtain ⟨i,hi⟩ := hits s e
    subst s
    rw [EfLocal.single F d inj i]
    refine ⟨.inr ⟨F.L i,mem_insert_self _ _,(erase_insert (F.fresh i (d i))).symm⟩,?_,?_⟩
    · intro a
      rcases turn i with l|r
      · exact l.2.le
      exact (r.2.not_ge (sorted.monotone a)).elim
    intro a
    rcases turn i with l|r
    · exact (l.1.not_ge (sorted.monotone a)).elim
    exact r.1.le
  apply no
  apply all_flex v w _ part
  intro i j ij
  have disj : ∀ a ∈ filled F d i, a ∉ filled F d j := by
    intro a ai aj
    obtain ⟨s,hs⟩ := part a
    exact ij (((hs i).mp ai).trans ((hs j).mp aj).symm)
  by_contra deny
  obtain ⟨l,k⟩ := failed _ _ _ disj deny
  rcases ex with e|e
  · have pi : p ≤ i := e.symm ▸ (show (0 : Slot) ≤ i from Fin.zero_le _)
    have pj : p ≤ j := e.symm ▸ (show (0 : Slot) ≤ j from Fin.zero_le _)
    exact (l _ (cmp i).1).not_ge (((cmp j).2.2 pj).trans (sorted.monotone pi))
  have ip : i ≤ p := by rw [e]; exact (by decide +kernel : ∀ z : Slot, z ≤ 3) i
  have jp : j ≤ p := by rw [e]; exact (by decide +kernel : ∀ z : Slot, z ≤ 3) j
  exact (k _ (cmp j).1).not_ge ((sorted.monotone jp).trans ((cmp i).2.1 ip))

lemma pair_propagate (F : Frame m) (v w : EfVacant.Bag m → ℝ)
    (q : Slot) (hv : Function.Injective v) (hw : Function.Injective w)
    (sorted : StrictMono (fun s => v (F.S s)))
    (u : up F v q) (no : ¬ EfTwinBridge.two v w) (x y z p : Slot)
    (t : crossing (fun s => v (F.S s)) (fun i s => v (insert (F.L i) (F.S s))) x y z p)
    (hp : p = 1 ∨ p = 2) :
    spread (fun s => v (F.S s)) (fun i s => v (insert (F.L i) (F.S s))) := by
  obtain ⟨d,_,_,hits,turn⟩ := encoding F v x y z p t
  obtain ⟨f,inj,e0,e1,e2,e3⟩ := reindex p hp d hits
  have lo (i : New) (s : Slot) (e : d i = s) (lt : s < p) :
      v (F.S p) < v (insert (F.L i) (F.S s)) := by
    subst s
    rcases turn i with l|r
    · exact l.2
    exact (r.2.not_ge (sorted lt).le).elim
  have hi (i : New) (s : Slot) (e : d i = s) (lt : p < s) :
      v (insert (F.L i) (F.S s)) < v (F.S p) := by
    subst s
    rcases turn i with l|r
    · exact (l.1.not_ge (sorted lt).le).elim
    exact r.1
  have desc : down (reorder F f inj) v p :=
    ⟨hp,lo _ _ e0 (by rcases hp with rfl|rfl <;> decide),fun e => hi _ _ (e1 e) (by rw [e]; decide),
      fun e => lo _ _ (e2 e) (by rw [e]; decide),hi _ _ e3 (by rcases hp with rfl|rfl <;> decide)⟩
  have all := ef1_four_pair_actual m (reorder F f inj) v w q p hv hw sorted u desc no
  intro i
  obtain ⟨j,rfl⟩ := Finite.surjective_of_injective inj i
  exact all j

lemma local_zero (m : ℕ) (F : Frame m) (v w : EfVacant.Bag m → ℝ)
    (q : Slot) (hv : Function.Injective v) (hw : Function.Injective w)
    (sorted : StrictMono (fun s => v (F.S s)))
    (u : up F v q) (no : ¬ EfTwinBridge.two v w) (C : Col → Col → Col → Bit)
    (hx : ∀ y z, ∑ x, C x y z = 0) (hy : ∀ x z, ∑ y, C x y z = 0)
    (hz : ∀ x y, ∑ z, C x y z = 0) :
    ∑ x, ∑ y, ∑ z, C x y z *
      EfLower.indicator (fun s => v (F.S s)) (fun i s => v (insert (F.L i) (F.S s))) x y z = 0 := by
  exact ef1_four_lower_crossing_parity _ _ sorted (pair_middle F v w sorted no)
    (pair_propagate F v w q hv hw sorted u no) C hx hy hz

end EfTwinAssembly

namespace EfTwinAssembly
open EfBox EfCycle EfTests EfPaint Finset
variable {n : ℕ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

lemma pair_lower_zero (F : Pos n) (a b c d e f : Item n)
    (card : ({f,e,d,c,b,a} : Finset (Item n)).card = 6)
    (v w : EfBridge.Bag (n+7) → ℝ)
    (hv : Function.Injective v) (hw : Function.Injective w) (no : ¬ EfTwinBridge.two v w)
    (σ : Equiv.Perm Col) (G : EfBridge.Frame (n+7))
    (hs : ∀ s, G.S s = part (mark F {c,b,a}) (σ s)) (hl : G.L = ![a,b,c])
    (sorted : StrictMono (fun s => v (G.S s))) (q : Col) (hu : EfBridge.up G v q) :
    oddLower (paint v) F a b c d e f = 0 := by
  let A := orient σ a
  let B' := orient σ b
  let D := orient σ c
  let K : Triple Col := fun x y z => C F a b c d e f (A x) (B' y) (D z)
  obtain ⟨l1,l2,l3⟩ := lines F a b c d e f card
  have lx (y z : Col) : ∑ x, K x y z = 0 :=
    (Equiv.sum_comp A (fun t => C F a b c d e f t (B' y) (D z))).trans (l1 _ _)
  have ly (x z : Col) : ∑ y, K x y z = 0 :=
    (Equiv.sum_comp B' (fun t => C F a b c d e f (A x) t (D z))).trans (l2 _ _)
  have lz (x y : Col) : ∑ z, K x y z = 0 :=
    (Equiv.sum_comp D (fun t => C F a b c d e f (A x) (B' y) t)).trans (l3 _ _)
  calc
    _ = ∑ x, ∑ y, ∑ z, K x y z * lower (paint v) (fill F a b c (A x) (B' y) (D z)) a b c :=
      (triplePerm (fun x y z => C F a b c d e f x y z *
          lower (paint v) (fill F a b c x y z) a b c) A B' D).symm
    _ = ∑ x, ∑ y, ∑ z, K x y z * EfLower.indicator
        (fun s => v (G.S s)) (fun i s => v (insert (G.L i) (G.S s))) x y z := by
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro z _
      let P := fill F a b c (A x) (B' y) (D z)
      have hs0 (s : Col) : part (mark P (pending G.L ∅)) (σ s) = G.S s := by
        rw [pend0,hl,hs]
        exact congrArg (fun p => part p (σ s))
          (mark_fill F a b c {c,b,a} (by simp) (by simp) (by simp) (A x) (B' y) (D z))
      obtain ⟨cb,ca,ba⟩ := lowerDistinct card
      have hd : ∀ i, physical P (G.L i) = σ (![x,y,z] i) := by
        rw [hl]
        intro i
        fin_cases i
        · apply phys_at P a σ x
          simp [P,fill,ca.symm,ba.symm,A]
        · apply phys_at P b σ y
          simp [P,fill,cb.symm,B']
        apply phys_at P c σ z
        simp [P,fill,D]
      have hval := value_lower P G σ v hv sorted hs0 ![x,y,z] hd
      rw [congrFun hl 0,congrFun hl 1,congrFun hl 2] at hval
      exact congrArg (fun t => K x y z * t) hval
    _ = 0 := local_zero (n+7) G v w q hv hw sorted hu no K lx ly lz

lemma strict_pair (n : ℕ) (hm : 28 ≤ n+7) (v w : EfBridge.Bag (n+7) → ℝ)
    (hv : Function.Injective v) (hw : Function.Injective w) : EfTwinBridge.two v w := by
  by_contra no
  obtain ⟨a,b,c,d,e,f,F,card,nz,good,odd⟩ := ef1_four_two_erasure_flags n _ _ (paints v) (paints v)
  obtain ⟨σ,G,q,hs,hl,sorted,hu⟩ := upper_frame hm F a b c d e f card nz v hv good
  exact odd (pair_lower_zero F a b c d e f card v w hv hw no σ G hs hl sorted q hu)

end EfTwinAssembly

namespace EfTwinAssembly
open EfVacant (TripleProfile Short Available)
open EfTwinBridge (profile)
open EfUnpad (realPart real_mem real_erase dummy_erase project refine_values)
variable {m : ℕ}

private lemma proj_short {X Y : EfVacant.Bag (m+28)} (h : Short X Y) :
    Short (realPart X) (realPart Y) := by
  rcases h with rfl|⟨g,hg,rfl⟩
  · exact Or.inl rfl
  by_cases eg : ∃ x : Fin m, Fin.castAdd 28 x = g
  · obtain ⟨x,rfl⟩ := eg
    exact Or.inr ⟨x,(real_mem _ _).mpr hg,real_erase Y x⟩
  exact Or.inl (dummy_erase Y g eg)

private lemma proj_available {v : TripleProfile m} {w : TripleProfile (m+28)}
    (weak : ∀ i X Y, w i X ≤ w i Y → v i (realPart X) ≤ v i (realPart Y))
    {X : EfVacant.Bag (m+28)} {R : Fin 3 → EfVacant.Bag (m+28)} (h : Available w X R) :
    Available v (realPart X) (realPart ∘ R) := by
  obtain ⟨⟨A,part,r,inj,t,ne,hx,hr⟩,one,two⟩ := h
  refine ⟨⟨realPart ∘ A,?_,r,inj,t,ne,congrArg realPart hx,
    fun i => congrArg realPart (hr i)⟩,
    fun i => project _ _ (weak i) _ _ (one i),
    fun i j => project _ _ (weak i) _ _ (two i j)⟩
  intro g
  simpa only [Function.comp_apply,real_mem] using part (Fin.castAdd 28 g)

/-- Both copies of the common ranking use the same refinement. Project
the two witness assignments together with the original assignment. -/
lemma unpad (v w : EfVacant.Bag m → ℝ) : EfTwinBridge.two v w := by
  obtain ⟨v',hv,weakv⟩ := refine_values (fun X : EfVacant.Bag (m+28) => v (realPart X))
  obtain ⟨w',hw,weakw⟩ := refine_values (fun X : EfVacant.Bag (m+28) => w (realPart X))
  have weak : ∀ i X Y, profile v' w' i X ≤ profile v' w' i Y →
      profile v w i (realPart X) ≤ profile v w i (realPart Y) := by
    intro i X Y h
    by_cases e : i = 2
    · simp only [profile,if_pos e] at h ⊢
      exact weakw _ _ h
    simp only [profile,if_neg e] at h ⊢
    exact weakv _ _ h
  obtain ⟨X,R,h,⟨y,hy,Y,Q,hQ,sy⟩,z,hz,Z,P,hP,sz⟩ :=
    strict_pair (m+21) (by omega) v' w' hv hw
  exact ⟨_,_,proj_available weak h,
    ⟨realPart y,proj_short hy,_,_,proj_available weak hQ,proj_short sy⟩,
    realPart z,proj_short hz,_,_,proj_available weak hP,proj_short sz⟩

end EfTwinAssembly

open EfVacant in
theorem ef1_four_two_covered_pair {m : ℕ} (v w : EfVacant.Bag m → ℝ) :
    ∃ X R, Available (EfTwinBridge.profile v w) X R ∧
      (∃ y, Short y (R 0) ∧ possible (EfTwinBridge.profile v w) y) ∧
      (∃ z, Short z (R 1) ∧ possible (EfTwinBridge.profile v w) z) := by
  exact EfTwinAssembly.unpad v w
