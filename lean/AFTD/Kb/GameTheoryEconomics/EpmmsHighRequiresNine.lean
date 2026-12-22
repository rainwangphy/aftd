import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# epmms_high_requires_nine

Topic: fair_division   Node: 30ed7a777a93

Provenance: helper lemma. Helper for OP-3130. Compare arXiv:2612.06515 Section 6 and arXiv:2612.28336 Section 3. Insertion by two alternative deletions.

For a voter in a four-agent nonnegative additive instance, the high obstruction of the three-agent split dichotomy forces at least nine goods outside the lower split piece Y.
-/

set_option maxHeartbeats 2000000
open E3130 E3130.Spare E3130.Obstacle Finset
namespace E3130.Obstacle
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ}
  {P Q R A B C X Y Z U V : Goods m} {k : Fin 4}

lemma threeHigh (hu : ∀ k g, 0 ≤ u k g) (k : Fin 4) (h : four A B X Y)
    (ta : worth (u k) Y ≤ worth (u k) A) (tb : worth (u k) Y ≤ worth (u k) B)
    (tx : worth (u k) Y ≤ worth (u k) X) :
    ∃ P Q R, four P Q R Y ∧ takes u k P ∧ takes u k Q ∧ takes u k R ∧
     worth (u k) Y ≤ worth (u k) P ∧ worth (u k) Y ≤ worth (u k) Q ∧
     worth (u k) Y ≤ worth (u k) R := by
  have e : indexed (0 : Fin 4) 1 2 3 := by unfold indexed; decide
  let x := tab (0 : Fin 4) 1 2 3 A B X Y
  obtain ⟨y,hy,fy,ty,sat⟩ := epmms_minimum_squares_divider (u k) (hu k) x (e.tabPart h)
    {3} (worth (u k) Y) (by
      intro j hj
      fin_cases j
      · simpa [x,tab] using ta
      · simpa [x,tab] using tb
      · simpa [x,tab] using tx
      simp at hj)
  have y3 : y 3 = Y := by rw [fy 3 (by simp)]; simp [x,tab]
  have eq := fourOfTab hy e (by intro j; fin_cases j <;> simp)
  rw [y3] at eq
  have acc (t : Fin 4) (nt : t ∉ ({3} : Finset (Fin 4))) : takes u k (y t) := by
    refine ⟨y,hy,t,rfl,?_⟩
    intro j
    by_cases j3 : j = 3
    · subst j
      apply epmms_ok_of_value _ _ _ _ (hy.1 _ _ (by simpa using nt))
      rw [y3]
      exact ty t nt
    exact sat t nt j (by simpa using j3)
  exact ⟨y 0,y 1,y 2,eq,acc 0 (by decide),acc 1 (by decide),acc 2 (by decide),
    ty 0 (by decide),ty 1 (by decide),ty 2 (by decide)⟩

lemma threeHits (h : four A B X Y) (p : across P A B X) : 3 ≤ P.card := by
  obtain ⟨a,ap,aa⟩ := Finset.not_disjoint_iff.mp p.1
  obtain ⟨b,bp,bb⟩ := Finset.not_disjoint_iff.mp p.2.1
  obtain ⟨c,cp,cx⟩ := Finset.not_disjoint_iff.mp p.2.2
  have ab : a ≠ b := by rintro rfl; exact disjoint_left.mp h.dj aa bb
  have ac : a ≠ c := by rintro rfl; exact disjoint_left.mp h.bc.dj aa cx
  have bc : b ≠ c := by rintro rfl; exact disjoint_left.mp h.ab.bc.dj bb cx
  have l := card_le_card (show ({a,b,c} : Goods m) ⊆ P by
    simp [insert_subset_iff,ap,bp,cp])
  simpa [ab,ac,bc] using l

lemma confined (h : four U V C Y) (t : four A B X Y) (ca : A.card ≤ 2)
    (ua : ¬Disjoint U A) (va : ¬Disjoint V A) : A ⊆ U ∪ V := by
  have z : Disjoint A C := by
    by_contra n
    have p : across A U V C :=
      ⟨fun d => ua d.symm,fun d => va d.symm,n⟩
    exact (show ¬3 ≤ A.card by omega) (threeHits h p)
  intro g ga
  have gc := disjoint_left.mp z ga
  have gy := disjoint_left.mp t.cd.bc.dj ga
  have p := h g
  simp only [mem_union]
  grind

lemma rarePair (hu : ∀ k g, 0 ≤ u k g) (d : hardAt u k U V C Y)
    (t : four A B X Y) (q : four P Q R Y)
    (ta : worth (u k) Y ≤ worth (u k) A) (tb : worth (u k) Y ≤ worth (u k) B)
    (tx : worth (u k) Y ≤ worth (u k) X)
    (tp : worth (u k) Y ≤ worth (u k) P) (tq : worth (u k) Y ≤ worth (u k) Q)
    (tr : worth (u k) Y ≤ worth (u k) R) (ca : A.card ≤ 2) (cp : P.card ≤ 2) :
    ¬Disjoint P A := by
  intro pa
  have idx : ∃ a c i : Fin 4, indexed a k c i := by
    fin_cases k
    · exact ⟨1,2,3,by unfold indexed; decide⟩
    · exact ⟨0,2,3,by unfold indexed; decide⟩
    · exact ⟨0,1,3,by unfold indexed; decide⟩
    exact ⟨0,1,2,by unfold indexed; decide⟩
  obtain ⟨a,c,i,e⟩ := idx
  have la := confined d.1 t ca (crosses d hu e t ta tb tx).1 (crosses d.flip hu e t ta tb tx).1
  have lp := confined d.1 q cp (crosses d hu e q tp tq tr).1 (crosses d.flip hu e q tp tq tr).1
  have v := worth_mon _ (hu k) (union_subset lp la)
  rw [worth_add _ pa,worth_add _ d.1.dj] at v
  have l := d.low hu e
  have l' := d.flip.low hu e
  linarith

lemma nineCount (h : four A B X Y) (ha : 3 ≤ A.card) (hb : 3 ≤ B.card) (hx : 3 ≤ X.card) :
    9 ≤ (A ∪ B ∪ X).card := by
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨h.bc.dj,h.ab.bc.dj⟩),
    card_union_of_disjoint h.dj]
  omega

lemma allHitShort (hu : ∀ k g, 0 ≤ u k g) (d : hardAt u k U V C Y)
    (t : four A B X Y) (q : four P Q R Y)
    (ta : worth (u k) Y ≤ worth (u k) A) (tb : worth (u k) Y ≤ worth (u k) B)
    (tx : worth (u k) Y ≤ worth (u k) X)
    (tp : worth (u k) Y ≤ worth (u k) P) (tq : worth (u k) Y ≤ worth (u k) Q)
    (tr : worth (u k) Y ≤ worth (u k) R) (ca : A.card ≤ 2)
    (pq : across P A B X ∨ across Q A B X)
    (pr : across P A B X ∨ across R A B X)
    (qr : across Q A B X ∨ across R A B X) :
    9 ≤ (A ∪ B ∪ X).card := by
  by_contra! small
  have notall : ¬ (3 ≤ P.card ∧ 3 ≤ Q.card ∧ 3 ≤ R.card) := by
    rintro ⟨a,b,c⟩
    rw [eqRest t q] at small
    exact small.not_ge (nineCount q a b c)
  have hp : ¬Disjoint P A := by
    by_cases cp : P.card ≤ 2
    · exact rarePair hu d t q ta tb tx tp tq tr ca cp
    by_cases p : across P A B X
    · exact p.1
    exact False.elim (notall ⟨by omega,threeHits t (pq.resolve_left p),threeHits t (pr.resolve_left p)⟩)
  have hq : ¬Disjoint Q A := by
    by_cases cq : Q.card ≤ 2
    · exact rarePair hu d t q.ab ta tb tx tq tp tr ca cq
    by_cases p : across Q A B X
    · exact p.1
    exact False.elim (notall ⟨threeHits t (pq.resolve_right p),by omega,threeHits t (qr.resolve_left p)⟩)
  have hr : ¬Disjoint R A := by
    by_cases cr : R.card ≤ 2
    · exact rarePair hu d t q.bc.ab ta tb tx tr tp tq ca cr
    by_cases p : across R A B X
    · exact p.1
    exact False.elim (notall ⟨threeHits t (pr.resolve_right p),threeHits t (qr.resolve_right p),by omega⟩)
  have w := threeHits q (show across A P Q R from
    ⟨fun l => hp l.symm,fun l => hq l.symm,fun l => hr l.symm⟩)
  omega
end E3130.Obstacle

theorem epmms_high_requires_nine {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k g, 0 ≤ u k g) (k : Fin 4) (A B X Y : Goods m)
    (d : highFailure u k A B X Y) : 9 ≤ (A ∪ B ∪ X).card := by
  obtain ⟨t,_,_,tx,xa,xb,⟨U,V,C,h⟩,_,_,hits⟩ := d
  have ta := tx.trans xa
  have tb := tx.trans xb
  obtain ⟨P,Q,R,q,ap,aq,ar,tp,tq,tr⟩ := threeHigh hu k t ta tb tx
  have pq := hits P Q R q ap aq ar
  have pr := hits P R Q q.bc ap ar aq
  have qr := hits Q R P q.ab.bc aq ar ap
  have f (D E F : Goods m) (r : four D E F Y)
      (td : worth (u k) Y ≤ worth (u k) D) (te : worth (u k) Y ≤ worth (u k) E)
      (tf : worth (u k) Y ≤ worth (u k) F)
      (g : ∀ L, across L A B X → across L D E F) (small : D.card ≤ 2) :
      9 ≤ (A ∪ B ∪ X).card := by
    rw [eqRest t r]
    exact allHitShort hu h r q td te tf tp tq tr small (pq.imp (g P) (g Q))
      (pr.imp (g P) (g R)) (qr.imp (g Q) (g R))
  by_cases a : A.card ≤ 2
  · exact f A B X t ta tb tx (fun _ z => z) a
  by_cases b : B.card ≤ 2
  · exact f B A X t.ab tb ta tx (fun _ z => ⟨z.2.1,z.1,z.2.2⟩) b
  by_cases x : X.card ≤ 2
  · exact f X A B t.bc.ab tx ta tb (fun _ z => ⟨z.2.2,z.1,z.2.1⟩) x
  exact nineCount t (by omega) (by omega) (by omega)
