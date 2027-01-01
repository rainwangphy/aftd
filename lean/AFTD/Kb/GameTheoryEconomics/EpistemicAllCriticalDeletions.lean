import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicEssentialPivot
import AFTD.Kb.GameTheoryEconomics.ReefxWithOnePossibleEnvy
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# epistemic_all_critical_deletions

Topic: fair_division   Node: 5c154ce8dad3

Provenance: original. Related work: OP-4721, IN-3774. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Strengthen the critical conflict of arXiv:2604.18216 Section 5 using epistemic_essential_pivot. Obtain simultaneous restrictions on all unsupported proper subsets at a chosen maximal exterior in the directed approach to OP-4721. Experiments 100069, 100149, 100166.

Suppose a,b,c are real functions on bundles of finitely many goods. Assume each is monotone under inclusion with nonnegative empty-set value. Assume that there is no partition of all goods assigning a,b,c an accepted bundle each (the hypothesis ¬ Exact a b c). Call X an exterior if some partition X,B,C of all goods has b accepting B and c accepting C. Assume X is an exterior with no strict superset an exterior. Then there exists a partition X,B,C with b accepting B and c accepting C such that the following holds simultaneously for every proper subset T of B or C contained in no exterior. For each choice of divider among b,c there exists a partition H,K,T of all goods with the divider accepting both H and K. For every such partition, a values some single deletion of T strictly above both H and K. The other agent among b,c also values some single deletion of T strictly above both H and K. The two deletions may differ. Covering another bundle means weakly preferring the held bundle to every one-good deletion of that bundle. Accepting means covering both other bundles in the partition.
-/

namespace PivotChoice
open EpistemicTriple EpistemicSupport Finset
open scoped Classical
variable {m : ℕ} {a b c : Row m} {X : Bag m}

def Raw (b c : Row m) (X B C : Bag m) : Prop :=
  Split X B C ∧ Seat b B X C ∧ Seat c C X B

def Fits (b c : Row m) (T : Bag m) : Prop :=
  ∃ X B C, Raw b c X B C ∧ T ⊆ X

def Opposed (a b c : Row m) (Q : Bag m) : Prop :=
  (∃ H K, Split H K Q ∧ Seat b H K Q ∧ Seat b K H Q) ∧
    ∀ H K, Split H K Q → Seat b H K Q → Seat b K H Q →
      Dominates a Q H K ∧ Dominates c Q H K

def Both (a b c : Row m) (T : Bag m) : Prop := Opposed a b c T ∧ Opposed a c b T

def Top (a b : Row m) (P : Bag m) : Prop :=
  ∀ U V W, Split U V W → Seat b W U V →
    min (score (rank a) U) (score (rank a) V) ≤ score (rank a) P

lemma edge (ha : is_monotone_valuation a) (hb : is_monotone_valuation b)
    (hc : is_monotone_valuation c) (no : ¬ Exact a b c) :
    ∃ P Q C, Split P Q C ∧ Seat b C P Q ∧ Seat c C P Q ∧
      a ∅ < a P ∧ Core a Q ∧ score (rank a) P < score (rank a) Q ∧
      Dominates b C P Q ∧ Dominates c C P Q ∧ Top a b P := by
  obtain ⟨P,Q,C,s,w,le,hi,small⟩ := optimum (rank a) b hb
  have plus : a ∅ < a P := by
    obtain ⟨I,J,L,d,t,i,j⟩ := active ha hb hc no
    rcases min_le_iff.mp (hi _ _ _ d t) with h|h
    · exact i.trans_le (respect ha (value h))
    · exact j.trans_le (respect ha (value h))
  have pq : a P ≤ a Q := respect ha (value le)
  have ne : score (rank a) P < score (rank a) Q := by
    apply lt_of_le_of_ne le
    intro eq
    have e := same eq
    have em : P = ∅ := eq_empty_of_forall_notMem fun x hx => (s x).2.1 hx (e ▸ hx)
    exact plus.ne (by rw [em])
  have lo (g) (hg : g ∈ Q) : score (rank a) (Q.erase g) < score (rank a) P := by
    by_contra! bad
    have d := s.last.swap.shift hg
    have z : Seat b (insert g C) P (Q.erase g) := by
      have inc := hb.2 _ _ (subset_insert g C)
      exact ⟨fun x hx => (w.1 x hx).trans inc,
        fun x hx => (Safe.smaller hb w.2 (erase_subset g Q) x hx).trans inc⟩
    exact (Nat.add_lt_add_left (card_erase_lt_of_mem hg) _).not_ge
      (small _ _ _ d.swap.last z (le_min le_rfl bad))
  have core := trim ha (disjoint_left.mpr (fun x hx => (s x).2.1 hx))
    (value le) (plus.trans_le pq) lo
  have pc : Safe a P C := by
    intro g hg
    apply respect ha
    by_contra! gt
    obtain ⟨U,V,W,d,z,t⟩ := any_favorite (rank a) b hb (s.shift hg)
      (strict (monorank a) (ssubset_insert (s.free hg))) ne (higher gt)
    exact (hi _ _ _ d z).not_gt t
  have p : Seat a P Q C := ⟨fun g h => respect ha (value (lo g h).le),pc⟩
  have q : Seat a Q P C := ⟨Safe.of_ge ha pq,fun g hg => (pc g hg).trans pq⟩
  have dom := block hb hc no s p q (Or.inl w)
  exact ⟨P,Q,C,s,w,dom.2.top hc,plus,core,ne,dom.1,dom.2,hi⟩

lemma both_top (ha : is_monotone_valuation a) (hb : is_monotone_valuation b)
    (hc : is_monotone_valuation c) (no : ¬ Exact a b c) :
    ∃ P Q C, Split P Q C ∧ a ∅ < a P ∧ Core a Q ∧
      score (rank a) P < score (rank a) Q ∧ Dominates b C P Q ∧ Dominates c C P Q ∧
      Top a b P ∧ Top a c P := by
  obtain ⟨P,Q,C,s,_,_,pos,e,lt,u,v,t⟩ := edge ha hb hc no
  obtain ⟨I,J,L,d,_,w,_,_,ij,_,_,z⟩ := edge ha hc hb (fun h => no h.flip)
  have ub := t _ _ _ d w
  rw [min_eq_left ij.le] at ub
  exact ⟨P,Q,C,s,pos,e,lt,u,v,t,fun _ _ _ p q => (z _ _ _ p q).trans ub⟩

lemma view {P Q C : Bag m} {w : Row m} (hw : is_monotone_valuation w)
    (hb : is_monotone_valuation b) (hc : is_monotone_valuation c)
    (no : ¬ Exact w b c) (s : Split P Q C)
    (lt : score (rank w) P < score (rank w) Q) (dom : Dominates b C P Q) (t : Top w b P)
    (agree : ∀ g ∈ Q, ∀ H, w H < w (Q.erase g) →
      a H < a (Q.erase g)) : Opposed a b c Q := by
  refine ⟨high_rest (monorank w) hb s lt dom t,?_⟩
  intro H K d h k
  have hi (Y Z) (p : Split Y Z Q) (q : Seat b Z Y Q) : w Y ≤ w Q := by
    have r := (min_le_iff.mp (t _ _ _ p.last q)).resolve_right lt.not_ge
    exact respect hw (value (r.trans lt.le))
  have hit := Seat.top hw (hi _ _ d k) (hi _ _ d.swap h)
  have both := block hc hw (fun e => no e.rotate) d h k (Or.inr hit)
  obtain ⟨g,hg,x,y⟩ := both.2
  exact ⟨⟨g,hg,agree g hg _ x,agree g hg _ y⟩,both.1⟩

end PivotChoice

open PivotChoice EpistemicTriple EpistemicSupport Finset
set_option maxHeartbeats 1600000

theorem epistemic_all_critical_deletions {m : ℕ} (a b c : Row m)
    (ha : is_monotone_valuation a) (hb : is_monotone_valuation b)
    (hc : is_monotone_valuation c) (no : ¬ Exact a b c)
    (X : Bag m) (available : ∃ B C, Raw b c X B C)
    (maximal : ∀ Y B C, Raw b c Y B C → X ⊆ Y → Y = X) :
    ∃ B C, Raw b c X B C ∧ ∀ T, (T ⊂ B ∨ T ⊂ C) → ¬ Fits b c T → Both a b c T := by
  classical
  by_contra bad
  let fail (T : Bag m) := ¬ Fits b c T ∧ Disjoint T X ∧ ¬ Both a b c T
  let up (S : Bag m) := ∃ T ⊆ S, fail T
  let M := a univ
  let w : Row m := fun S => if up S then M + 2 else if X ⊆ S then M + 1 else a S
  have bound (S : Bag m) : a S ≤ M := ha.2 _ _ (subset_univ _)
  have lift (S) : a S ≤ w S := by
    have := bound S
    dsimp [w]
    split_ifs <;> linarith
  have high (S) (x : X ⊆ S) : M + 1 ≤ w S := by
    dsimp [w]
    rw [if_pos x]
    split <;> linarith
  have hw : is_monotone_valuation w := by
    refine ⟨ha.1.trans (lift _),?_⟩
    intro S T st
    by_cases h : up S
    · obtain ⟨U,u,f⟩ := h
      have v : up T := ⟨U,u.trans st,f⟩
      simp only [w,if_pos v,if_pos (show up S from ⟨U,u,f⟩),le_refl]
    by_cases z : X ⊆ S
    · rw [show w S = M+1 by simp [w,h,z]]
      exact high T (z.trans st)
    have e : w S = a S := by simp [w,h,z]
    exact e.le.trans ((ha.2 _ _ st).trans (lift _))
  have witness (B C) (r : Raw b c X B C) :
      ∃ T, (T ⊂ B ∨ T ⊂ C) ∧ fail T := by
    by_contra! h
    refine bad ⟨B,C,r,fun T t u => ?_⟩
    by_contra z
    apply h T t
    refine ⟨u,disjoint_left.mpr ?_,z⟩
    intro g hg hx
    exact t.elim (fun v => (r.1 g).2.1 hx (v.1 hg)) (fun v => (r.1 g).2.2.1 hx (v.1 hg))
  have free (Y B C) (d : Raw b c Y B C) : ¬ up Y := by
    rintro ⟨T,t,e,_⟩
    exact e ⟨Y,B,C,d,t⟩
  have drop (B C) (r : Raw b c X B C) : ¬ Seat w X B C := by
    intro x
    have e : w X = M + 1 := by simp [w,free _ _ _ r]
    obtain ⟨T,t,f⟩ := witness B C r
    have inc (Y) (sub : T ⊂ Y) (safe : Safe w X Y) : False := by
      obtain ⟨g,hg,out⟩ := not_subset.mp sub.2
      have z : up (Y.erase g) :=
        ⟨T,fun u hu => mem_erase.mpr ⟨fun q => out (q ▸ hu),sub.1 hu⟩,f⟩
      have v := safe g hg
      rw [e,show w (Y.erase g) = M+2 by simp [w,z]] at v
      linarith
    exact t.elim (fun l => inc _ l x.1) (fun l => inc _ l x.2)
  have loss : ¬ Exact w b c := by
    rintro ⟨Y,B,C,d,y,r,t⟩
    have z : Raw b c Y B C := ⟨d,r,t⟩
    by_cases q : X ⊆ Y
    · have e := maximal _ _ _ z q
      subst Y
      exact drop _ _ z y
    have eq : w Y = a Y := by simp [w,free _ _ _ z,q]
    exact no ⟨Y,B,C,d,⟨fun g hg => (lift _).trans ((y.1 g hg).trans eq.le),
      fun g hg => (lift _).trans ((y.2 g hg).trans eq.le)⟩,r,t⟩
  obtain ⟨P,Q,D,s,pos,core,lt,ub,uc,tb,tc⟩ := both_top hw hb hc loss
  have lower : M + 1 ≤ w P := by
    obtain ⟨B,C,r⟩ := available
    obtain ⟨T,z,f⟩ := witness _ _ r
    have pay (Y) (sub : T ⊂ Y) (u : score (rank w) Y ≤ score (rank w) P) : M+1 ≤ w P := by
      have e : w Y = M+2 := by simp [w,show up Y from ⟨T,sub.1,f⟩]
      have v := respect hw (value u)
      linarith
    have first (u : score (rank w) X ≤ score (rank w) P) :=
      (high X Subset.rfl).trans (respect hw (value u))
    rcases z with z|z
    · exact (min_le_iff.mp (tc _ _ _ r.1 r.2.2)).elim first (pay _ z)
    · exact (min_le_iff.mp (tb _ _ _ r.1.last r.2.1)).elim first (pay _ z)
  have claim : up Q := by
    by_contra h
    have pq := respect hw (value lt.le)
    have sub : X ⊆ Q := by
      by_contra q
      have eq : w Q = a Q := by simp [w,h,q]
      linarith [bound Q]
    have e : w Q = M+1 := by simp [w,h,sub]
    have p : X ⊆ P := by
      by_contra q
      have u := bound P
      by_cases v : up P
      · have p0 : w P = M+2 := by simp [w,v]
        linarith
      have p0 : w P = a P := by simp [w,v,q]
      linarith
    have z : X = ∅ := eq_empty_of_forall_notMem fun g hg => (s g).2.1 (p hg) (sub hg)
    have z0 := high ∅ (by rw [z])
    linarith
  obtain ⟨T,t,f⟩ := claim
  have eq : Q = T := by
    apply Subset.antisymm _ t
    by_contra h
    obtain ⟨g,hg,ng⟩ := not_subset.mp h
    have z : up (Q.erase g) :=
      ⟨T,fun i hi => mem_erase.mpr ⟨fun q => ng (q ▸ hi),t hi⟩,f⟩
    have u := core g hg
    simp only [w,if_pos z,if_pos (show up Q from ⟨T,t,f⟩),lt_self_iff_false] at u
  subst T
  have agree (g) (hg : g ∈ Q) (H) (u : w H < w (Q.erase g)) : a H < a (Q.erase g) := by
    have ng : ¬ up (Q.erase g) := by
      intro z
      have hit : up Q := ⟨Q,Subset.rfl,f⟩
      have low := core g hg
      simp only [w,if_pos z,if_pos hit,lt_self_iff_false] at low
    by_cases x : X ⊆ Q.erase g
    · have dis := f.2.1
      have empty : X = ∅ := eq_empty_of_forall_notMem fun i hi =>
        disjoint_left.mp dis ((erase_subset _ _ (x hi))) hi
      have b0 := high H (by rw [empty]; exact empty_subset _)
      rw [show w (Q.erase g) = M+1 by simp [w,ng,x]] at u
      exact False.elim (by linarith)
    have y : w (Q.erase g) = a (Q.erase g) := by simp [w,ng,x]
    exact (lift _).trans_lt (u.trans_le y.le)
  exact f.2.2 ⟨view hw hb hc loss s lt ub tb agree,
    view hw hc hb (fun h => loss h.flip) s lt uc tc agree⟩
