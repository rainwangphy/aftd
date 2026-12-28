import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op_3013_decreasing_spacing_obstruction

Topic: automata   Node: 779462cd6028

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. See backward.md and experiments 86408 and 86409.

Delete the radius L intervals around any separated set of nominal centers c in a signed stream ending at time 0, with L>10(K+h). No three hit scans taking any of their first K matches can release at t if the jump δ is within h of −t and the earlier nominal target v satisfies c−h≤v and 4(v−c)≤t+e+h. In particular at e=20000L this defeats all 17 prescribed spacings H−floor(3y/4) at reverse distance y=−t in experiment 86408. The hit at −1 and miss at 0 are retained.
-/

namespace GateWidth.Holes
set_option maxHeartbeats 1600000

/-- All positions before the end except a closed interval around each center. -/
def hit (C : Set ℤ) (L t : ℤ) := t < 0 ∧ ∀ c ∈ C, t < c-L ∨ c+L < t

/-- A lookup cannot pass over K consecutive hits. -/
def pick (C : Set ℤ) (L K w t : ℤ) :=
  w ≤ t ∧ hit C L t ∧ ∀ l, w ≤ l → (∀ j : ℤ, l ≤ j → j < l+K → hit C L j) → t < l+K

structure Apart (C : Set ℤ) (L e : ℤ) : Prop where
  early : ∀ c ∈ C, c+20*L ≤ -e
  distinct : ∀ c ∈ C, ∀ u ∈ C, u ≠ c → u+20*L ≤ c ∨ c+20*L ≤ u
  past : ∀ c ∈ C, ∀ u ∈ C, c-e+20*L ≤ u ∨ u+20*L ≤ c-e

variable {C : Set ℤ} {L e K h t p r w v c δ : ℤ}

lemma fast (se : Apart C L e) (kp : 1 ≤ K) (big : 10*K < L)
    (q : pick C L K w t) : t ≤ w+2*L+2*K := by
  have endT := q.2.1.1
  by_contra! late
  by_cases occ : ∃ c ∈ C, w ≤ c+L ∧ c-L < w+K
  · obtain ⟨c,hc,lo,hi⟩ := occ
    have no := q.2.2 (c+L+1) (by omega) (by
      intro j jl jh
      refine ⟨by omega,?_⟩
      intro u hu
      by_cases same : u=c
      · omega
      have := se.distinct c hc u hu same
      omega)
    omega
  have no := q.2.2 w le_rfl (by
    intro j jl jh
    refine ⟨by omega,?_⟩
    intro u hu
    by_contra! miss
    exact occ ⟨u,hu,by omega,by omega⟩)
  omega

lemma avoid (se : Apart C L e) (kp : 1 ≤ K) (hp : 0 ≤ h) (big : 10*(K+h) < L)
    (hc : c ∈ C) (start : c-h ≤ v) (slope : 4*(v-c) ≤ t+e+h)
    (err : |δ+t| ≤ h) (fst : pick C L K (v-e) p)
    (snd : pick C L K (p+δ) r) (last : pick C L K (r+(t-v)) t) : False := by
  have thick : 10*K < L := by omega
  have pu := fast se kp thick fst
  have ru := fast se kp thick snd
  have tu := fast se kp thick last
  have pl := fst.1
  have rl := snd.1
  have tl := last.1
  rw [abs_le] at err
  have close : -h ≤ t+e ∧ t+e ≤ 8*L := by omega
  have loc : v ≤ c+3*L := by omega
  have pp : p < v-e+K := by
    by_contra! far
    apply far.not_gt
    apply fst.2.2 _ le_rfl
    intro j jl jh
    have := fst.2.1.1
    refine ⟨by omega,?_⟩
    intro u hu
    have := se.past c hc u hu
    omega
  have endR : v-K < r := by
    by_contra! far
    have bad := last.2.2 (t-K) (by omega) (by
      intro j jl jh
      have := last.2.1.1
      refine ⟨by omega,?_⟩
      intro u hu
      have := se.early u hu
      omega)
    omega
  have outside := snd.2.1.2 c hc
  have right : c+L < r := by omega
  have land : c-10*L ≤ p+δ ∧ p+δ+K ≤ c-L := by omega
  have bad := snd.2.2 (p+δ) le_rfl (by
    intro j jl jh
    have := snd.2.1.1
    refine ⟨by omega,?_⟩
    intro u hu
    by_cases same : u=c
    · omega
    have := se.distinct c hc u hu same
    omega)
  omega

def sites (L : ℤ) : Set ℤ := {c | ∃ i : ℤ, 0 ≤ i ∧ i ≤ 16 ∧ c = -(29000+1000*i)*L}

lemma separated (pos : 0 < L) : Apart (sites L) L (20000*L) := by
  constructor
  · rintro c ⟨i,ip,_,rfl⟩
    have := mul_nonneg ip pos.le
    linarith
  · rintro c ⟨i,_,_,rfl⟩ u ⟨j,_,_,rfl⟩ ne
    have diff : i ≠ j := by rintro rfl; exact ne rfl
    rcases lt_or_gt_of_ne diff with lt|gt
    · have := mul_le_mul_of_nonneg_right (show i+1 ≤ j by omega) pos.le
      left; linarith
    · have := mul_le_mul_of_nonneg_right (show j+1 ≤ i by omega) pos.le
      right; linarith
  · rintro c ⟨i,ip,_,rfl⟩ u ⟨j,_,j16,rfl⟩
    have m := mul_nonneg ip pos.le
    have n := mul_le_mul_of_nonneg_right j16 pos.le
    left; linarith

end GateWidth.Holes

open GateWidth.Holes in
theorem op_3013_decreasing_spacing_obstruction (L K h : ℤ) (kp : 1 ≤ K) (hp : 3 ≤ h)
    (big : 10*(K+h) < L) :
    (∀ (C : Set ℤ) (e : ℤ), Apart C L e → ∀ c ∈ C, ∀ t v p r δ,
        c-h ≤ v → 4*(v-c) ≤ t+e+h → |δ+t| ≤ h →
        pick C L K (v-e) p → pick C L K (p+δ) r → ¬pick C L K (r+(t-v)) t) ∧
    (hit (sites L) L (-1) ∧ ¬ hit (sites L) L 0 ∧
      ∀ i : ℤ, 0 ≤ i → i ≤ 16 → ∀ t p r δ : ℤ, |δ+t| ≤ h →
        let H := (24+i)*1000*L
        let v := t-(H-((-3*t)/4))
        pick (sites L) L K (v-20000*L) p → pick (sites L) L K (p+δ) r →
          ¬pick (sites L) L K (r+(t-v)) t) := by
  have se := separated (by omega : 0 < L)
  refine ⟨fun _ _ hs _ hc _ _ _ _ _ start slope err a b =>
    avoid hs kp (by omega) big hc start slope err a b,⟨by decide,?_⟩,fun h0 => lt_irrefl _ h0.1,?_⟩
  · intro c hc
    have := se.early c hc
    omega
  intro i ip hi t p r δ err H v a b last
  have lo := a.1
  have mid := b.1
  have endT := last.1
  have bound := abs_le.mp err
  have eq : -(29000+1000*i)*L = -H-5000*L := by unfold H; ring
  have hc : -(29000+1000*i)*L ∈ sites L := ⟨i,ip,hi,rfl⟩
  apply avoid se kp (by omega) big hc _ _ err a b last
  · unfold v at *
    omega
  · unfold v at *
    omega
