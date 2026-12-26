import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue

/-!
# epmms_mixed_turn_forces_hard

Topic: fair_division   Node: ae47d8e6879a

Provenance: helper lemma. OP-3130, IN-2742. Structural step in the two-voter obstruction, state/campaigns/exact_epmms_all_additive_goods.md. Original helper for arXiv:2612.06515 Section 6.

Consider four distinct indices and nonnegative prices. Two voters reject X and satisfy the two mutual demands and no-cover condition outside it. Suppose the rest can be split into three parts each of which either voter accepts or either voter values at least at X. The voter can vary from part to part. Then a partition outside X is hard for one voter, with the other accepting its two lows and the first accepting its favorite.
-/

set_option maxHeartbeats 2500000
open E3130 E3130.Spare E3130.Ordering E3130.Obstacle
namespace E3130.Joint
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i k : Fin 4}
    {P Q R X : Goods m}

def voted (u : Fin 4 → Fin m → ℝ) (a b : Fin 4) (P : Goods m) :=
  takes u a P ∨ takes u b P

def eligible (u : Fin 4 → Fin m → ℝ) (a b : Fin 4) (X P : Goods m) :=
  voted u a b P ∨ worth (u a) X ≤ worth (u a) P ∨ worth (u b) X ≤ worth (u b) P

def mixedTurn (u : Fin 4 → Fin m → ℝ) (a b : Fin 4) (X : Goods m) :=
  ∃ P Q R, four P Q R X ∧ eligible u a b X P ∧ eligible u a b X Q ∧ eligible u a b X R

def forcesHard (u : Fin 4 → Fin m → ℝ) (a b : Fin 4) (X : Goods m) :=
  ∃ P Q R, hardAt u b P Q R X ∧ takes u a P ∧ takes u a Q ∧ takes u b R

lemma promote (hu : ∀ j g, 0 ≤ u j g) (e : indexed a b c i)
    {F G : Goods m → Prop} (f : ∀ D, voted u a b D → F D) (g : ∀ D, voted u a b D → G D)
    (p : four P Q R X) (hp : eligible u a b X P) (hq : F Q) (hr : G R) :
    ∃ U V W, four U V W X ∧ voted u a b U ∧ F V ∧ G W := by
  have lift (k : Fin 4) (yes : ∀ D, takes u k D → voted u a b D)
      (x : worth (u k) X ≤ worth (u k) P) :
      ∃ U V W, four U V W X ∧ voted u a b U ∧ F V ∧ G W := by
    rcases le_total (worth (u k) Q) (worth (u k) P) with qp|pq <;>
      rcases le_total (worth (u k) R) (worth (u k) P) with rp|pr
    · exact ⟨P,Q,R,p,yes _ (fourTop hu e k p qp rp x),hq,hr⟩
    · obtain ⟨U,V,d,z,l,r⟩ :=
        upperPair hu e k p.bc qp (qp.trans pr) x (x.trans pr)
      exact ⟨U,Q,V,(p.bc.replace d z).bc,yes _ l,hq,g _ (yes _ r)⟩
    · obtain ⟨U,V,d,z,l,r⟩ :=
        upperPair hu e k p rp (rp.trans pq) x (x.trans pq)
      exact ⟨U,V,R,p.replace d z,yes _ l,f _ (yes _ r),hr⟩
    obtain ⟨U,V,W,t,l,r,s⟩ := upperThree hu e k p x (x.trans pq) (x.trans pr)
    exact ⟨U,V,W,t,yes _ l,f _ (yes _ r),g _ (yes _ s)⟩
  rcases hp with t|t|t
  · exact ⟨P,Q,R,p,t,hq,hr⟩
  · exact lift a (fun _ ha => .inl ha) t
  exact lift b (fun _ hb => .inr hb) t

lemma mixedTurn.approved (z : mixedTurn u a b X) (hu : ∀ j g, 0 ≤ u j g)
    (e : indexed a b c i) :
    ∃ P Q R, four P Q R X ∧ voted u a b P ∧ voted u a b Q ∧ voted u a b R := by
  have keep : ∀ D, voted u a b D → voted u a b D := fun _ v => v
  have raise : ∀ D, voted u a b D → eligible u a b X D := fun _ v => .inl v
  obtain ⟨P,Q,R,p,l,r,s⟩ := z
  obtain ⟨A,B,C,q,t,v,w⟩ := promote hu e raise raise p l r s
  obtain ⟨L,M,N,j,hl,hm,hn⟩ := promote hu e keep raise q.ab v t w
  exact promote hu e keep keep j.bc.ab hn hl hm

lemma votedTriple (hu : ∀ j g, 0 ≤ u j g) (e : indexed a b c i)
    (ins : insists u a b X) (bx : ¬takes u b X)
    (p : four P Q R X) (ap : takes u a P) (aq : takes u a Q) (vr : voted u a b R) :
    forcesHard u a b X := by
  by_cases br : takes u b R
  · exact ⟨P,Q,R,ins P Q R p ap aq br,ap,aq,br⟩
  have ar := vr.resolve_right br
  rcases choose4 hu e b p br bx with bp|bq
  · exact ⟨Q,R,P,ins Q R P p.ab.bc aq ar bp,aq,ar,bp⟩
  exact ⟨P,R,Q,ins P R Q p.bc ap ar bq,ap,ar,bq⟩

end E3130.Joint
open E3130.Joint

theorem epmms_mixed_turn_forces_hard {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k g, 0 ≤ u k g) (a b c i : Fin 4) (e : indexed a b c i)
    (X : Goods m) (ax : ¬ takes u a X) (bx : ¬ takes u b X) (h : mutualAt u a b X)
    (z : mixedTurn u a b X) : forcesHard u a b X ∨ forcesHard u b a X := by
  obtain ⟨P,Q,R,p,v,w,y⟩ := z.approved hu e
  rcases v with ap|bp <;> rcases w with aq|bq
  · exact .inl (votedTriple hu e h.1 bx p ap aq y)
  · rcases y with ar|br
    · exact .inl (votedTriple hu e h.1 bx p.bc ap ar (.inr bq))
    exact .inr (votedTriple hu (swapIndex e) h.2.1 ax p.ab.bc bq br (.inr ap))
  · rcases y with ar|br
    · exact .inl (votedTriple hu e h.1 bx p.ab.bc aq ar (.inr bp))
    exact .inr (votedTriple hu (swapIndex e) h.2.1 ax p.bc bp br (.inr aq))
  exact .inr (votedTriple hu (swapIndex e) h.2.1 ax p bp bq (Or.symm y))
