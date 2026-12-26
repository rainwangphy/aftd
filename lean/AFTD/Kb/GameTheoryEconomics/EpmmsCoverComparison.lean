import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsCommonThresholdTrace
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsSortPair
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare

/-!
# epmms_cover_comparison

Topic: fair_division   Node: a1617a65e2d9

Provenance: helper lemma. OP-3130, IN-2742. Structural step in the two-voter obstruction, state/campaigns/exact_epmms_all_additive_goods.md. Original helper for arXiv:2612.06515 Section 6.

Suppose the complement of Y admits no partition into three bundles each of which can be left free while serving the same two voters. Sort a pair g,h of goods by putting the cheaper price at g for each voter independently. If g lies outside Y, the same prohibition holds after sorting. In the sorted profile, if the second voter also rejects Y, the first voter taking two parts and the second voter taking the third forces a hard partition for the second voter.
-/

set_option maxHeartbeats 2200000
open E3130 Finset E3130.Obstacle E3130.Spare E3130.Ordering E3130.Sieve
namespace E3130.Joint
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b : Fin 4}
  {P Q R D E F Y : Goods m} {g h : Fin m}

lemma fourSwap (s : g ∈ Y ↔ h ∈ Y) (p : four P Q R Y) :
    four (Relabel (Equiv.swap g h) P) (Relabel (Equiv.swap g h) Q)
      (Relabel (Equiv.swap g h) R) Y := by
  have mem (z : Fin m) (D : Goods m) :
      z ∈ Relabel (Equiv.swap g h) D ↔ Equiv.swap g h z ∈ D := by
    simp only [Relabel,mem_map,Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨k,w,rfl⟩
      simpa using w
    intro w
    exact ⟨_,w,Equiv.swap_apply_self _ _ _⟩
  intro z
  have w := mem z Y
  rw [sameSet s] at w
  simp only [mem,w]
  exact p _

lemma pullEither (hu : ∀ k j, 0 ≤ u k j) (s : g ∈ Y ↔ h ∈ Y)
    (l : leavePair (comparePair u g h) a b Y D) :
    leavePair u a b Y D ∨ leavePair u a b Y (Relabel (Equiv.swap g h) D) := by
  obtain ⟨P,Q,p,ap,bq⟩ := l
  by_cases aok : h ∈ P → u a g ≤ u a h
  · by_cases bok : h ∈ Q → u b g ≤ u b h
    · exact .inl ⟨P,Q,p,restore hu ap (fun t => .inr (aok t)),
        restore hu bq (fun t => .inr (bok t))⟩
    push Not at bok
    exact .inr ⟨_,_,fourSwap s p,
      restoreSwap hu ap (fun t => (disjoint_left.mp p.dj t bok.1).elim),
      restoreSwap hu bq (fun _ => .inr bok.2.le)⟩
  push Not at aok
  exact .inr ⟨_,_,fourSwap s p,restoreSwap hu ap (fun _ => .inr aok.2.le),
    restoreSwap hu bq (fun t => (disjoint_left.mp p.dj aok.1 t).elim)⟩

lemma pullBoth (hu : ∀ k j, 0 ≤ u k j) (s : g ∈ Y ↔ h ∈ Y)
    (l : leavePair (comparePair u g h) a b Y D) (out : g ∉ D) :
    leavePair u a b Y D ∧ leavePair u a b Y (Relabel (Equiv.swap g h) D) := by
  by_cases hd : h ∈ D
  · obtain ⟨P,Q,p,ap,bq⟩ := l
    have hp := disjoint_right.mp p.bc.dj hd
    have hq := disjoint_right.mp p.ab.bc.dj hd
    exact ⟨⟨_,_,p,restore hu ap (fun t => (hp t).elim),restore hu bq (fun t => (hq t).elim)⟩,
      ⟨_,_,fourSwap s p,restoreSwap hu ap (fun t => (hp t).elim),
        restoreSwap hu bq (fun t => (hq t).elim)⟩⟩
  have e := sameSet (g:=g) (h:=h) (A:=D) (by simp [out,hd])
  have t := pullEither hu s l
  rw [e] at t ⊢
  exact ⟨t.elim id id,t.elim id id⟩

lemma coverAt (hu : ∀ k j, 0 ≤ u k j) (no : noCover u a b Y)
    (s : g ∈ Y ↔ h ∈ Y) (p : four P Q R Y)
    (lp : leavePair (comparePair u g h) a b Y P)
    (lq : leavePair (comparePair u g h) a b Y Q)
    (lr : leavePair (comparePair u g h) a b Y R) (gp : g ∈ P) : False := by
  have q := pullBoth hu s lq (disjoint_left.mp p.dj gp)
  have r := pullBoth hu s lr (disjoint_left.mp p.bc.dj gp)
  rcases pullEither hu s lp with t|t
  · exact no _ _ _ p t q.1 r.1
  exact no _ _ _ (fourSwap s p) t q.2 r.2

lemma coverStep (hu : ∀ k j, 0 ≤ u k j) (no : noCover u a b Y) (gh : g ∉ Y) :
    noCover (comparePair u g h) a b Y := by
  intro P Q R p lp lq lr
  by_cases hy : h ∈ Y
  · have pull {D} (l : leavePair (comparePair u g h) a b Y D) : leavePair u a b Y D := by
      obtain ⟨L,M,t,al,bm⟩ := l
      exact ⟨_,_,t,restore hu al (fun z => (disjoint_left.mp t.cd.bc.dj z hy).elim),
        restore hu bm (fun z => (disjoint_left.mp t.ab.cd.bc.dj z hy).elim)⟩
    exact no _ _ _ p (pull lp) (pull lq) (pull lr)
  have s : g ∈ Y ↔ h ∈ Y := by simp [gh,hy]
  have gmem : g ∈ P ∨ g ∈ Q ∨ g ∈ R := by
    have z := p g
    grind
  rcases gmem with d|d|d
  · exact coverAt hu no s p lp lq lr d
  · exact coverAt hu no s p.ab lq lp lr d
  exact coverAt hu no s p.bc.ab lr lp lq d

lemma demand (no : noCover u a b Y) (byy : ¬takes u b Y) : insists u a b Y := by
  intro P Q R p ap aq br
  have lp : leavePair u a b Y P := ⟨_,_,p.ab.bc,aq,br⟩
  have lq : leavePair u a b Y Q := ⟨_,_,p.bc,ap,br⟩
  have forbid {D E F} (t : four D E F Y) (af : takes u a F) (lf : leavePair u a b Y F) :
      ¬ double u b (D ∪ E) := by
    rintro ⟨L,M,d,e,bl,bm⟩
    have k := t.replace d e
    exact no _ _ _ k ⟨_,_,k.ab.bc.ab,af,bm⟩ ⟨_,_,k.bc.ab,af,bl⟩ lf
  exact ⟨p,fun bp => no _ _ _ p lp lq ⟨_,_,p.ab,aq,bp⟩,
    fun bq => no _ _ _ p lp lq ⟨_,_,p,ap,bq⟩,byy,
    forbid p.bc.ab aq lq,forbid p.ab.bc.ab ap lp⟩
end E3130.Joint

open E3130.Joint

theorem epmms_cover_comparison {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k j, 0 ≤ u k j) (a b : Fin 4) (Y : Goods m) (g h : Fin m)
    (no : noCover u a b Y) (out : g ∉ Y) :
    noCover (comparePair u g h) a b Y ∧
      (¬takes (comparePair u g h) b Y → insists (comparePair u g h) a b Y) := by
  exact ⟨coverStep hu no out,demand (coverStep hu no out)⟩
