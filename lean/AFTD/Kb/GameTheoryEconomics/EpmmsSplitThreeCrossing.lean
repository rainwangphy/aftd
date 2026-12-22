import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsEquivOfTakes
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.V

/-!
# epmms_split_three_crossing

Topic: fair_division   Node: 33385c5edc2a

Provenance: helper lemma. Helper for OP-3130. Compare arXiv:2612.06515 Section 6 and arXiv:2612.28336 Section 3. Insertion by two alternative deletions.

Let a, b, c and i be four distinct agents with nonnegative additive valuations. Let A, B, X, Y be a partition of all goods into four indexed bundles. Suppose b values each of A, B and X at least as highly as Y. Agents b and c reject Y. Let P, Q, R, Y be a second partition where a accepts all of P, Q and R. Suppose P is disjoint from at least one of A, B and X, and Q is also disjoint from at least one, possibly a different one. Then the complement of Y admits a partition into three bundles accepted by a, b and c respectively. Acceptance is in the original instance.
-/

set_option maxHeartbeats 2000000
open E3130 E3130.Spare Finset
namespace E3130.Obstacle
variable {n m : ℕ} {u : Fin n → Fin m → ℝ}
  {P Q R A B C X Y Z : Goods m} {a b c i : Fin n}

lemma upperPair (hu : ∀ k g, 0 ≤ u k g) (e : indexed a b c i)
    (k : Fin n) (h : four A B C Y)
    (ca : worth (u k) C ≤ worth (u k) A) (cb : worth (u k) C ≤ worth (u k) B)
    (ya : worth (u k) Y ≤ worth (u k) A) (yb : worth (u k) Y ≤ worth (u k) B) :
    double u k (A ∪ B) := by
  classical
  have partx := e.tabPart h
  obtain ⟨ab,ac,ai,bc,bi,ci⟩ := e
  let x := tab a b c i A B C Y
  let F := univ \ ({a,b} : Finset (Fin n))
  have xa : x a = A := by simp [x,tab]
  have xb : x b = B := by simp [x,tab,ab.symm]
  have xc : x c = C := by simp [x,tab,ac.symm,bc.symm]
  have xy : x i = Y := by simp [x,tab,ai.symm,bi.symm,ci.symm]
  have low (j) (jf : j ∈ F) : worth (u k) (x j) ≤ worth (u k) A ∧
      worth (u k) (x j) ≤ worth (u k) B := by
    by_cases jc : j = c
    · rw [jc,xc]
      exact ⟨ca,cb⟩
    by_cases ji : j = i
    · rw [ji,xy]
      exact ⟨ya,yb⟩
    simp [F] at jf
    have z : x j = ∅ := by simp [x,tab,jf.1,jf.2,jc,ji]
    rw [z]
    exact ⟨worth_mon _ (hu k) (empty_subset _), worth_mon _ (hu k) (empty_subset _)⟩
  obtain ⟨y,hp,fy,acc⟩ := upper u hu x partx k F (by
    intro j jf l lf
    simp only [F,mem_sdiff,mem_univ,true_and,not_not,mem_insert,mem_singleton] at lf
    unfold vslot
    rcases lf with rfl | rfl
    · rw [xa]
      exact (low _ jf).1
    rw [xb]
    exact (low _ jf).2)
  refine ⟨y a,y b,hp.1 _ _ ab,?_,acc _ (by simp [F]),acc _ (by simp [F])⟩
  have kept (j) (ja : j ≠ a) (jb : j ≠ b) : y j = x j := fy _ (by simp [F,ja,jb])
  have hy := fourOfTab hp (show indexed a b c i from ⟨ab,ac,ai,bc,bi,ci⟩) (by
    intro j ja jb jc ji
    rw [kept _ ja jb]
    simp [x,tab,ja,jb,jc,ji])
  rw [kept c ac.symm bc.symm,kept i ai.symm bi.symm,xc,xy] at hy
  ext g
  have e1 := hy g
  have e2 := h g
  simp only [mem_union]
  grind

def hardAt (u : Fin n → Fin m → ℝ) (b : Fin n) (P Q C Y : Goods m) :=
  four P Q C Y ∧ ¬takes u b P ∧ ¬takes u b Q ∧ ¬takes u b Y ∧
  ¬double u b (C ∪ P) ∧ ¬double u b (C ∪ Q)

lemma hardAt.flip (d : hardAt u b P Q C Y) : hardAt u b Q P C Y := by
  rcases d with ⟨h,j,k,l,f,g⟩
  exact ⟨h.ab,k,j,l,g,f⟩

lemma hardAt.low (d : hardAt u b P Q C Y) (hu : ∀ k g, 0 ≤ u k g)
    (e : indexed a b c i) : worth (u b) P < worth (u b) Y := by
  obtain ⟨h,p,q,y,r,s⟩ := d
  have a1 := valueTop hu e b h.bc.ab p q y
  have a2 := valueTop hu e b h.ab.bc.ab q p y
  by_contra! high
  rcases le_total (worth (u b) P) (worth (u b) Q) with pq|qp
  · exact s (upperPair hu e b h.ab.bc.ab a2 pq (high.trans a2) (high.trans pq))
  exact r (upperPair hu e b h.bc.ab a1 qp (high.trans a2) high)

lemma eqRest (h : four A B C Y) (d : four P Q R Y) : A ∪ B ∪ C = P ∪ Q ∪ R := by
  ext g
  have j := h g
  have k := d g
  simp only [mem_union]
  grind

lemma sum3 (h : four A B C Y) (v : Fin m → ℝ) :
    worth v (A ∪ B ∪ C) = worth v A + worth v B + worth v C := by
  rw [worth_add v (disjoint_union_left.mpr ⟨h.bc.dj,h.ab.bc.dj⟩),worth_add v h.dj]

lemma hardAt.meets (d : hardAt u b P Q C Y) (hu : ∀ k g, 0 ≤ u k g)
    (e : indexed a b c i) (h : four A B X Y)
    (ta : worth (u b) Y ≤ worth (u b) A) (tb : worth (u b) Y ≤ worth (u b) B)
    (tx : worth (u b) Y ≤ worth (u b) X) : ¬ Disjoint P X := by
  classical
  intro dx
  have lo := d.low hu e
  let L := (C ∪ Q) \ X
  have sub : X ⊆ C ∪ Q := by
    intro g gx
    have gp : g ∉ P := fun k => disjoint_left.mp dx k gx
    have j := h g
    have k := d.1 g
    simp only [mem_union]
    grind
  have lx : Disjoint L X := sdiff_disjoint
  have ex : L ∪ X = C ∪ Q := sdiff_union_of_subset sub
  have box := d.1.ab.bc.ab.replace lx ex
  have lt : worth (u b) Y ≤ worth (u b) L := by
    have t := congrArg (worth (u b)) (eqRest box h)
    rw [sum3 box,sum3 h] at t
    linarith
  apply d.2.2.2.2.2
  rw [← ex]
  exact upperPair hu e b box (lo.le.trans lt) (lo.le.trans tx) lt tx

end E3130.Obstacle
namespace E3130.Obstacle
variable {n m : ℕ} {u : Fin n → Fin m → ℝ}
  {P Q R A B C X Y Z : Goods m} {a b c i : Fin n}

lemma block (hu : ∀ k g, 0 ≤ u k g) (e : indexed a b c i)
    (no : ¬ win u a b c Y) (h : four P Q C Y)
    (ap : takes u a P) (aq : takes u a Q)
    (byy : ¬ takes u b Y) (cy : ¬ takes u c Y)
    (bc : takes u b C) (cc : takes u c C) : hardAt u b P Q C Y := by
  have bp : ¬ takes u b P := fun t => no ⟨Q,P,C,h.ab,aq,t,cc⟩
  have bq : ¬ takes u b Q := fun t => no ⟨P,Q,C,h,ap,t,cc⟩
  have cp : ¬ takes u c P := fun t => no ⟨Q,C,P,h.ab.bc,aq,bc,t⟩
  have cq : ¬ takes u c Q := fun t => no ⟨P,C,Q,h.bc,ap,bc,t⟩
  refine ⟨h,bp,bq,byy,?_,?_⟩
  · rintro ⟨U,V,d,w,k,l⟩
    have r := h.bc.ab.replace d w
    rcases choose4 hu e c r cq cy with u1|v1
    · exact no ⟨Q,V,U,r.ab.bc.ab,aq,l,u1⟩
    exact no ⟨Q,U,V,r.bc.ab,aq,k,v1⟩
  rintro ⟨U,V,d,w,k,l⟩
  have r := h.ab.bc.ab.replace d w
  rcases choose4 hu e c r cp cy with u1|v1
  · exact no ⟨P,V,U,r.ab.bc.ab,ap,l,u1⟩
  exact no ⟨P,U,V,r.bc.ab,ap,k,v1⟩

lemma force (hu : ∀ k g, 0 ≤ u k g) (e : indexed a b c i)
    (no : ¬ win u a b c Y) (h : four P Q C Y)
    (ap : takes u a P) (aq : takes u a Q) (ac : takes u a C)
    (byy : ¬ takes u b Y) (cy : ¬ takes u c Y) :
    hardAt u b P Q C Y ∨ hardAt u b C Q P Y ∨ hardAt u b P C Q Y := by
  by_cases bc : takes u b C
  · have cp : ¬ takes u c P := fun t => no ⟨Q,C,P,h.ab.bc,aq,bc,t⟩
    have cq : ¬ takes u c Q := fun t => no ⟨P,C,Q,h.bc,ap,bc,t⟩
    exact .inl (block hu e no h ap aq byy cy bc ((choose4 hu e c h.bc.ab cq cy).resolve_right cp))
  rcases choose4 hu e b h bc byy with bp|bq
  · have cq : ¬ takes u c Q := fun t => no ⟨C,P,Q,h.bc.ab,ac,bp,t⟩
    have cc : ¬ takes u c C := fun t => no ⟨Q,P,C,h.ab,aq,bp,t⟩
    have cp := (choose4 hu e c h cc cy).resolve_right cq
    exact .inr (.inl (block hu e no h.ab.bc.ab ac aq byy cy bp cp))
  have cp : ¬ takes u c P := fun t => no ⟨C,Q,P,h.ab.bc.ab,ac,bq,t⟩
  have cc : ¬ takes u c C := fun t => no ⟨P,Q,C,h,ap,bq,t⟩
  have cq := (choose4 hu e c h cc cy).resolve_left cp
  exact .inr (.inr (block hu e no h.bc ap ac byy cy bq cq))

def across (P A B X : Goods m) := ¬ Disjoint P A ∧ ¬ Disjoint P B ∧ ¬ Disjoint P X
lemma crosses (d : hardAt u b P Q C Y) (hu : ∀ k g, 0 ≤ u k g)
    (e : indexed a b c i) (h : four A B X Y)
    (ta : worth (u b) Y ≤ worth (u b) A) (tb : worth (u b) Y ≤ worth (u b) B)
    (tx : worth (u b) Y ≤ worth (u b) X) : across P A B X :=
  ⟨d.meets hu e h.ab.bc tb tx ta,d.meets hu e h.bc ta tx tb,d.meets hu e h ta tb tx⟩
end E3130.Obstacle
open E3130.Obstacle

theorem epmms_split_three_crossing {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ k g, 0 ≤ u k g) (a b c i : Fin n) (e : indexed a b c i)
    (A B X Y P Q R : Goods m) (h : four A B X Y)
    (ta : worth (u b) Y ≤ worth (u b) A) (tb : worth (u b) Y ≤ worth (u b) B)
    (tx : worth (u b) Y ≤ worth (u b) X)
    (byy : ¬ takes u b Y) (cy : ¬ takes u c Y)
    (g : four P Q R Y) (ap : takes u a P) (aq : takes u a Q) (ar : takes u a R)
    (mp : ¬ across P A B X) (mq : ¬ across Q A B X) :
    win u a b c Y := by
  by_contra no
  rcases force hu e no g ap aq ar byy cy with d|d|d
  · exact mp (crosses d hu e h ta tb tx)
  · exact mq (crosses d.flip hu e h ta tb tx)
  exact mp (crosses d hu e h ta tb tx)
