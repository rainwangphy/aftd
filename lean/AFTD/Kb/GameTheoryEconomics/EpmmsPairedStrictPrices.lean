import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.G

/-!
# epmms_paired_strict_prices

Topic: fair_division   Node: ff3428614dbf

Provenance: helper lemma. Helper for OP-3130. Compare arXiv:2612.06515 Section 6 and arXiv:2612.28336 Section 3. Insertion by two alternative deletions.

In the two-voter obstruction fixing Y, suppose the divider ranks both originals strictly above the rejected X and ranks X at least at Y. The chooser rejects Y. If the paired demand condition holds, some hard partition for the chooser is fully approved by the divider and each part is strictly above X but no higher than the higher original for the divider. It minimizes the sum of squared prices subject to that interval.
-/

set_option maxHeartbeats 2500000
open E3130 E3130.Obstacle E3130.Ordering E3130.Spare Finset
namespace E3130.Sieve
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4} {v : Fin m → ℝ}
    {A B D E F P Q R X Y W U V : Goods m} {l h δ : ℝ}
def band (v : Fin m → ℝ) (l h : ℝ) (D : Goods m) :=
  l < worth v D ∧ worth v D ≤ h
def interval (v : Fin m → ℝ) (l h : ℝ) (P Q R : Goods m) :=
  band v l h P ∧ band v l h Q ∧ band v l h R

lemma bid (hv : ∀ j, 0 ≤ v j) (d : four A B X Y)
    (xy : worth v Y ≤ worth v X)
    (oa : ok v X A) (ob : ok v X B) :
    ∃ z : Fin 4 → Goods m, part z ∧ ∃ k, z k = X ∧ ∀ j, ok v X (z j) := by
  have e : indexed (0 : Fin 4) 1 2 3 := by unfold indexed; decide
  refine ⟨_,e.tabPart d.bc.ab,0,by simp [tab],?_⟩
  intro j
  fin_cases j
  · simpa [tab] using own _ hv X
  · simpa [tab] using oa
  · simpa [tab] using ob
  simpa [tab] using epmms_ok_of_value _ _ _ xy d.bc.ab.cd.bc.dj

lemma improve (d : Disjoint P Q) (bad : ¬ok v P Q)
    (lp : l ≤ worth v P) (hq : worth v Q ≤ h) :
    ∃ L M, Disjoint L M ∧ L ∪ M = P ∪ Q ∧ band v l h L ∧ band v l h M ∧
      (worth v L)^2 + (worth v M)^2 < (worth v P)^2 + (worth v Q)^2 := by
  obtain ⟨L,s,u1,u2⟩ := break_ok bad
  have z := worth_diff v s
  rw [worth_add v d] at z
  refine ⟨_,_,disjoint_sdiff,union_sdiff_of_subset s,⟨lp.trans_lt u1,by linarith⟩,
    ⟨lp.trans_lt u2,by linarith⟩,decrease _ _ _ _ (by linarith) u1 u2⟩

lemma rise (hu : ∀ k j, 0 ≤ u k j) (d : four A B X Y)
    (xy : worth (u a) Y ≤ worth (u a) X) (nx : ¬takes u a X)
    (xa : band (u a) (worth (u a) X) h A) (xb : band (u a) (worth (u a) X) h B) :
    ∃ P Q R, four P Q R Y ∧ interval (u a) (worth (u a) X) h P Q R := by
  by_cases za : ok (u a) X A
  · have no : ¬ok (u a) X B := fun t => nx (bid (hu a) d xy za t)
    obtain ⟨L,M,dj,e,l,r,_⟩ := improve d.ab.bc.ab.dj no le_rfl xb.2
    exact ⟨_,_,_,d.ab.bc.ab.replace dj e,l,r,xa⟩
  obtain ⟨L,M,dj,e,l,r,_⟩ := improve d.bc.ab.dj za le_rfl xa.2
  exact ⟨_,_,_,d.bc.ab.replace dj e,l,r,xb⟩

def cheapest (v : Fin m → ℝ) (l h : ℝ) (P Q R Y : Goods m) :=
  ∀ A B C, four A B C Y → interval v l h A B C →
    (worth v P)^2 + (worth v Q)^2 + (worth v R)^2 ≤
      (worth v A)^2 + (worth v B)^2 + (worth v C)^2

lemma minimize (d : four A B X Y) (e : interval v l h A B X) :
    ∃ P Q R, four P Q R Y ∧ interval v l h P Q R ∧ cheapest v l h P Q R Y := by
  classical
  let S := univ.filter fun z : Goods m × Goods m × Goods m =>
    four z.1 z.2.1 z.2.2 Y ∧ interval v l h z.1 z.2.1 z.2.2
  let score := fun z : Goods m × Goods m × Goods m =>
    (worth v z.1)^2 + (worth v z.2.1)^2 + (worth v z.2.2)^2
  have n : (A,B,X) ∈ S := mem_filter.mpr ⟨mem_univ _,d,e⟩
  obtain ⟨⟨P,Q,R⟩,t,best⟩ := exists_min_image S score ⟨_,n⟩
  obtain ⟨p,k⟩ := (mem_filter.mp t).2
  exact ⟨P,Q,R,p,k,fun L M N f r => best (L,M,N) (mem_filter.mpr ⟨mem_univ _,f,r⟩)⟩

lemma cheapest.ab (d : cheapest v l h P Q R Y) : cheapest v l h Q P R Y := by
  intro A B C f t
  rw [add_comm ((worth v Q)^2)]
  exact d A B C f t

lemma cheapest.bc (d : cheapest v l h P Q R Y) : cheapest v l h P R Q Y := by
  intro A B C f t
  rw [add_right_comm ((worth v P)^2)]
  exact d A B C f t

lemma cheapest.good (d : cheapest v l h P Q R Y)
    (p : four P Q R Y) (t : interval v l h P Q R) : ok v P Q := by
  by_contra bad
  obtain ⟨L,M,dj,e,b,c,s⟩ := improve p.dj bad t.1.1.le t.2.1.2
  exact s.not_ge (le_of_add_le_add_right (d L M R (p.replace dj e) ⟨b,c,t.2.2⟩))

lemma cheapest.accept (d : cheapest (u a) l h P Q R Y)
    (hu : ∀ k g, 0 ≤ u k g) (p : four P Q R Y) (t : interval (u a) l h P Q R)
    (yl : worth (u a) Y ≤ l) : takes u a P :=
  bid (hu a) p.ab.bc (yl.trans t.1.1.le) (d.good p t)
    (d.bc.good p.bc ⟨t.1,t.2.2,t.2.1⟩)

lemma commonForce (hu : ∀ k j, 0 ≤ u k j) (e : indexed a b c i)
    (ins : insists u a b Y) (byy : ¬ takes u b Y)
    (p : four P Q R Y) (ap : takes u a P) (aq : takes u a Q) (ar : takes u a R) :
    hardAt u b P Q R Y ∨ hardAt u b R Q P Y ∨ hardAt u b P R Q Y := by
  by_cases br : takes u b R
  · exact .inl (ins P Q R p ap aq br)
  rcases choose4 hu e b p br byy with bp|bq
  · exact .inr (.inl (ins R Q P p.ab.bc.ab ar aq bp))
  exact .inr (.inr (ins P R Q p.bc ap ar bq))
end E3130.Sieve
open E3130.Sieve

theorem epmms_paired_strict_prices {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k g, 0 ≤ u k g) (a b c i : Fin 4) (e : indexed a b c i)
    (A B X Y : Goods m) (h : four A B X Y)
    (xy : worth (u a) Y ≤ worth (u a) X)
    (xa : worth (u a) X < worth (u a) A) (xb : worth (u a) X < worth (u a) B)
    (nx : ¬takes u a X) (byy : ¬takes u b Y) (ins : insists u a b Y) :
    ∃ P Q R, hardAt u b P Q R Y ∧
      E3130.Sieve.interval (u a) (worth (u a) X)
        (max (worth (u a) A) (worth (u a) B)) P Q R ∧
      cheapest (u a) (worth (u a) X) (max (worth (u a) A) (worth (u a) B)) P Q R Y ∧
      takes u a P ∧ takes u a Q ∧ takes u a R := by
  obtain ⟨L,M,N,d,k⟩ := rise hu h xy nx ⟨xa,le_max_left _ _⟩ ⟨xb,le_max_right _ _⟩
  obtain ⟨P,Q,R,p,t,z⟩ := minimize d k
  have ap := z.accept hu p t xy
  have aq := z.ab.accept hu p.ab ⟨t.2.1,t.1,t.2.2⟩ xy
  have ar := z.bc.ab.accept hu p.bc.ab ⟨t.2.2,t.1,t.2.1⟩ xy
  rcases commonForce hu e ins byy p ap aq ar with f|f|f
  · exact ⟨P,Q,R,f,t,z,ap,aq,ar⟩
  · exact ⟨R,Q,P,f,⟨t.2.2,t.2.1,t.1⟩,z.ab.bc.ab,ar,aq,ap⟩
  exact ⟨P,R,Q,f,⟨t.1,t.2.2,t.2.1⟩,z.bc,ap,ar,aq⟩
