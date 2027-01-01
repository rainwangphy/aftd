import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# efc_sharp_spare_move

Topic: fair_division   Node: d5b6cd393864

Provenance: original. Related work: OP-4563, IN-3550, related to arXiv:2610.14994. Exact reassignment distance after a single leftover, sharpening the local obstruction in one_leftover_can_destroy_efc_subsidized_welfare. Experiments 97600 and 97601.

Let k be a natural number. Suppose the m goods are two disjoint blocks P and Q of size 2k+1 each and one further good g. The two valuations use P and Q respectively as own block. A bundle scores ten for containing g and at least k+1 goods of the other block. Failing that it scores two for containing the entire own block, one for at least k+1 own goods short of the whole block, and zero otherwise. Both valuations are normalized and monotone. Among disjoint partial allocations satisfying EFX and admitting nonnegative envy-eliminating subsidies, the unique maximum of total value is four, attained at P,Q with zero subsidies. For every integer c from one through k+1, in every complete EFc allocation admitting nonnegative envy-eliminating subsidies, the counts from P and Q in the bundle containing g differ by at most k+c. Some such allocation gives the second agent g with exactly k+c goods of P and no goods of Q. The first and second agents respectively score zero and ten, and subsidies two and zero eliminate envy.
-/

set_option maxHeartbeats 1500000

namespace MoveSpare
open Finset
variable {k m c : ℕ} {g : Fin m} {P Q X Y : Finset (Fin m)}
abbrev Lot (m : ℕ) := Finset (Fin m)

noncomputable def score (k : ℕ) (g : Fin m) (P Q S : Lot m) : ℝ :=
  if g ∈ S ∧ k+1 ≤ (Q ∩ S).card then 10
  else if P ⊆ S then 2 else if k+1 ≤ (P ∩ S).card then 1 else 0

def Paid (v w : Lot m → ℝ) (X Y : Lot m) (p q : ℝ) : Prop :=
  0 ≤ p ∧ 0 ≤ q ∧ v Y + q ≤ v X + p ∧ w X + p ≤ w Y + q

def Partial (v w : Lot m → ℝ) (X Y : Lot m) : Prop :=
  Disjoint X Y ∧ (∀ x ∈ Y, v (Y.erase x) ≤ v X) ∧
    (∀ x ∈ X, w (X.erase x) ≤ w Y) ∧ ∃ p q, Paid v w X Y p q

def Trim (c : ℕ) (v : Lot m → ℝ) (X Y : Lot m) : Prop :=
  ∃ R ⊆ Y, R.card ≤ c ∧ v (Y \ R) ≤ v X

def Full (c : ℕ) (v w : Lot m → ℝ) (X Y : Lot m) : Prop :=
  Disjoint X Y ∧ X ∪ Y = univ ∧ Trim c v X Y ∧ Trim c w Y X ∧
    ∃ p q, Paid v w X Y p q

def Gap (k c : ℕ) (P Q S : Lot m) : Prop :=
  (P ∩ S).card ≤ (Q ∩ S).card + k + c ∧
  (Q ∩ S).card ≤ (P ∩ S).card + k + c

lemma nonneg (k : ℕ) (g : Fin m) (P Q S : Lot m) : 0 ≤ score k g P Q S := by
  unfold score
  split_ifs <;> norm_num

lemma normal (hp : P.card = 2*k+1) (g : Fin m) (Q : Lot m) :
    score k g P Q ∅ = 0 ∧ is_monotone_valuation (score k g P Q) := by
  refine ⟨?_, nonneg _ _ _ _ _, ?_⟩
  · have ne : P ≠ ∅ := (card_pos.mp (show 0 < P.card by omega)).ne_empty
    simp [score, ne]
  intro S T st
  have a : g ∈ S ∧ k+1 ≤ (Q ∩ S).card → g ∈ T ∧ k+1 ≤ (Q ∩ T).card :=
    fun h => ⟨st h.1,h.2.trans (card_le_card (inter_subset_inter (Subset.refl _) st))⟩
  have b : P ⊆ S → P ⊆ T := fun h => h.trans st
  have d : k+1 ≤ (P ∩ S).card → k+1 ≤ (P ∩ T).card :=
    fun h => h.trans (card_le_card (inter_subset_inter (Subset.refl _) st))
  unfold score
  split_ifs <;> norm_num <;> tauto

lemma low (hp : P.card = 2*k+1) (Q : Lot m)
    (s : (P ∩ X).card ≤ k) (off : ¬ (g ∈ X ∧ k+1 ≤ (Q ∩ X).card)) :
    score k g P Q X = 0 := by
  have no : ¬ P ⊆ X := by
    intro sub
    rw [inter_eq_left.mpr sub] at s
    omega
  rw [score, if_neg off, if_neg no, if_neg (show ¬ k+1 ≤ (P ∩ X).card by omega)]

lemma high (h : k+1 ≤ (P ∩ X).card) (g : Fin m) (Q : Lot m) :
    1 ≤ score k g P Q X := by
  unfold score
  rw [if_pos h]
  split_ifs <;> norm_num

lemma cap (P : Lot m) (off : ¬ (g ∈ X ∧ k+1 ≤ (Q ∩ X).card)) :
    score k g P Q X ≤ 2 ∧ (score k g P Q X = 2 → P ⊆ X) := by
  rw [score, if_neg off]
  split_ifs <;> norm_num
  assumption

lemma scarce (hp : P.card = 2*k+1) (Q : Lot m) (d : Disjoint X Y)
    (gy : g ∈ Y) (big : k+1 ≤ (P ∩ Y).card) : score k g P Q X = 0 := by
  have sub : P ∩ X ⊆ P \ Y := fun _ h => mem_sdiff.mpr
    ⟨(mem_inter.mp h).1,disjoint_left.mp d (mem_inter.mp h).2⟩
  have le := card_le_card sub
  have eq := card_sdiff_add_card_inter P Y
  exact low hp Q (by omega) fun t => disjoint_left.mp d t.1 gy

lemma efxCap (hp : P.card = 2*k+1) (gp : g ∉ P) (d : Disjoint X Y)
    (e : ∀ x ∈ Y, score k g P Q (Y.erase x) ≤ score k g P Q X) :
    score k g Q P Y ≤ 2 ∧ (score k g Q P Y = 2 → Q ⊆ Y) := by
  apply cap
  rintro ⟨gy,big⟩
  have keep : P ∩ Y ⊆ P ∩ Y.erase g := by
    intro x hx
    obtain ⟨xp,xy⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨xp,mem_erase.mpr ⟨fun eq => gp (eq ▸ xp),xy⟩⟩
  have t := (high (big.trans (card_le_card keep)) g Q).trans (e g gy)
  rw [scarce hp Q d gy big] at t
  norm_num at t

lemma exactBlock (hp : P.card = 2*k+1) (cover : insert g (P ∪ Q) = univ)
    (d : Disjoint X Y) (p : P ⊆ X) (q : Q ⊆ Y) (h : score k g Q P X ≤ 4) :
    X = P := by
  have no : g ∉ X := by
    intro gx
    have b : k+1 ≤ (P ∩ X).card := by rw [inter_eq_left.mpr p,hp]; omega
    rw [score, if_pos (And.intro gx b)] at h
    norm_num at h
  refine Subset.antisymm (fun x hx => ?_) p
  have hit : x ∈ insert g (P ∪ Q) := by rw [cover]; exact mem_univ _
  rcases mem_insert.mp hit with rfl | t
  · exact (no hx).elim
  exact (mem_union.mp t).resolve_right fun hq => disjoint_left.mp d hx (q hq)

lemma unique (hp : P.card = 2*k+1) (hq : Q.card = 2*k+1)
    (gp : g ∉ P) (gq : g ∉ Q) (cover : insert g (P ∪ Q) = univ)
    (a : Partial (score k g P Q) (score k g Q P) X Y) :
    score k g P Q X + score k g Q P Y ≤ 4 ∧
    (score k g P Q X + score k g Q P Y = 4 → X = P ∧ Y = Q) := by
  obtain ⟨d,e,f,p,q,_,_,h,t⟩ := a
  obtain ⟨y,yo⟩ := efxCap hp gp d e
  obtain ⟨x,xo⟩ := efxCap hq gq d.symm f
  refine ⟨by linarith, fun eq => ?_⟩
  have xx := xo (by linarith)
  have yy := yo (by linarith)
  have cover' : insert g (Q ∪ P) = univ := by rwa [union_comm]
  exact ⟨exactBlock hp cover d xx yy (by linarith [nonneg k g P Q Y]),
    exactBlock hq cover' d.symm yy xx (by linarith [nonneg k g Q P X])⟩

lemma limit (hp : P.card = 2*k+1) (d : Disjoint X Y) (gy : g ∈ Y)
    (fair : Trim c (score k g P Q) X Y) : (P ∩ Y).card ≤ k+c := by
  obtain ⟨R,_,r,e⟩ := fair
  by_contra! bad
  have sub : (P ∩ Y) \ R ⊆ P ∩ (Y \ R) := by
    intro x hx
    obtain ⟨xy,no⟩ := mem_sdiff.mp hx
    exact mem_inter.mpr ⟨(mem_inter.mp xy).1,mem_sdiff.mpr ⟨(mem_inter.mp xy).2,no⟩⟩
  have a := card_sdiff_add_card_inter (P ∩ Y) R
  have b := card_le_card (show (P ∩ Y) ∩ R ⊆ R from inter_subset_right)
  have t := (high ((show k+1 ≤ ((P ∩ Y) \ R).card by omega).trans
    (card_le_card sub)) g Q).trans e
  rw [scarce hp Q d gy (by omega)] at t
  norm_num at t

lemma gapAt (hp : P.card = 2*k+1) (hq : Q.card = 2*k+1) (d : Disjoint X Y)
    (gy : g ∈ Y) (e : Trim c (score k g P Q) X Y)
    (swap : score k g P Q Y + score k g Q P X ≤ score k g P Q X + score k g Q P Y) :
    Gap k c P Q Y := by
  have p := limit hp d gy e
  have q := card_le_card (show Q ∩ Y ⊆ Q from inter_subset_left)
  refine ⟨by omega, ?_⟩
  by_contra! bad
  have no : ¬ (g ∈ Y ∧ k+1 ≤ (P ∩ Y).card) := fun h => by have := h.2; omega
  have lo := (cap Q no).1
  have lx := (cap (k := k) (Q := Q) (X := X) (g := g) P
    (fun h => disjoint_left.mp d h.1 gy)).1
  have t : score k g P Q Y = 10 := by
    rw [score, if_pos (And.intro gy (show k+1 ≤ (Q ∩ Y).card by omega))]
  linarith [nonneg k g Q P X]

lemma sharp (hp : P.card = 2*k+1) (d : Disjoint P Q) (gp : g ∉ P) (gq : g ∉ Q)
    (hc : 1 ≤ c) (ck : c ≤ k+1) :
    ∃ X Y, Full c (score k g P Q) (score k g Q P) X Y ∧ g ∈ Y ∧
      (P ∩ Y).card = k+c ∧ (Q ∩ Y).card = 0 ∧
      score k g P Q X = 0 ∧ score k g Q P Y = 10 ∧
      Paid (score k g P Q) (score k g Q P) X Y 2 0 := by
  obtain ⟨A,ap,ac⟩ := exists_subset_card_eq (show k+c ≤ P.card by omega)
  let Y := insert g A
  let X := Yᶜ
  have gy : g ∈ Y := mem_insert_self _ _
  have dx : Disjoint X Y := disjoint_compl_left
  have cover : X ∪ Y = univ := by ext; simp [X]; tauto
  have ay : P ∩ Y = A := by
    ext x
    rw [mem_inter,show Y = insert g A from rfl,mem_insert]
    exact ⟨fun h => h.2.resolve_left fun eq => gp (eq ▸ h.1),
      fun h => ⟨ap h,Or.inr h⟩⟩
  have dy : Disjoint Q Y := disjoint_insert_right.mpr ⟨gq,Disjoint.mono_right ap d.symm⟩
  have py : (P ∩ Y).card = k+c := by rw [ay,ac]
  have qy : (Q ∩ Y).card = 0 := by rw [disjoint_iff_inter_eq_empty.mp dy,card_empty]
  have vx := scarce hp Q dx gy (show k+1 ≤ (P ∩ Y).card by omega)
  have wy : score k g Q P Y = 10 := by
    rw [score, if_pos (And.intro gy (show k+1 ≤ (P ∩ Y).card by omega))]
  have vy := (cap (k := k) (g := g) (Q := Q) (X := Y) P
    (fun h => by have := h.2; omega)).1
  have wx := (cap (k := k) (g := g) (Q := P) (X := X) Q
    (fun h => disjoint_left.mp dx h.1 gy)).1
  have paid : Paid (score k g P Q) (score k g Q P) X Y 2 0 :=
    ⟨by norm_num,by norm_num,by linarith,by linarith⟩
  refine ⟨X,Y,⟨dx,cover,?_,?_,2,0,paid⟩,gy,py,qy,vx,wy,paid⟩
  · obtain ⟨R,ra,rc⟩ := exists_subset_card_eq (show c ≤ A.card by omega)
    have ry : R ⊆ Y := ra.trans (subset_insert _ _)
    have ps : P ∩ (Y \ R) ⊆ A \ R := by
      intro x hx
      obtain ⟨xp,xyr⟩ := mem_inter.mp hx
      obtain ⟨xy,xr⟩ := mem_sdiff.mp xyr
      exact mem_sdiff.mpr ⟨ay ▸ (show x ∈ P ∩ Y from mem_inter.mpr ⟨xp,xy⟩),xr⟩
    have le := card_le_card ps
    rw [card_sdiff_of_subset ra,ac,rc] at le
    have qle := card_le_card (inter_subset_inter (Subset.refl Q) (show Y \ R ⊆ Y from sdiff_subset))
    refine ⟨R,ry,rc.le,?_⟩
    rw [vx,low (g := g) (X := Y \ R) hp Q (by omega) (fun h => by have := h.2; omega)]
  · exact ⟨∅,empty_subset _,by simp,by rw [sdiff_empty]; linarith⟩

end MoveSpare

open MoveSpare Finset in
/-- Let k be a natural number. Suppose the m goods are two disjoint blocks P and Q of size 2k+1 each and one further good g. The two valuations use P and Q respectively as own block. A bundle scores ten for containing g and at least k+1 goods of the other block. Failing that it scores two for containing the entire own block, one for at least k+1 own goods short of the whole block, and zero otherwise. Both valuations are normalized and monotone. Among disjoint partial allocations satisfying EFX and admitting nonnegative envy-eliminating subsidies, the unique maximum of total value is four, attained at P,Q with zero subsidies. For every integer c from one through k+1, in every complete EFc allocation admitting nonnegative envy-eliminating subsidies, the counts from P and Q in the bundle containing g differ by at most k+c. Some such allocation gives the second agent g with exactly k+c goods of P and no goods of Q. The first and second agents respectively score zero and ten, and subsidies two and zero eliminate envy. -/
theorem efc_sharp_spare_move (k m : ℕ) (g : Fin m) (P Q : Finset (Fin m))
    (hP : P.card = 2*k+1) (hQ : Q.card = 2*k+1) (d : Disjoint P Q)
    (gp : g ∉ P) (gq : g ∉ Q) (cover : insert g (P ∪ Q) = univ) :
    let v := score k g P Q
    let w := score k g Q P
    (v ∅ = 0 ∧ is_monotone_valuation v) ∧
    (w ∅ = 0 ∧ is_monotone_valuation w) ∧
    Partial v w P Q ∧ Paid v w P Q 0 0 ∧ v P + w Q = 4 ∧
    (∀ X Y, Partial v w X Y → v X + w Y ≤ 4 ∧
      (v X + w Y = 4 → X = P ∧ Y = Q)) ∧
    ∀ c : ℕ, 1 ≤ c → c ≤ k+1 →
      (∀ X Y, Full c v w X Y →
        (g ∈ X → Gap k c P Q X) ∧ (g ∈ Y → Gap k c P Q Y)) ∧
      ∃ X Y, Full c v w X Y ∧ g ∈ Y ∧ (P ∩ Y).card = k+c ∧
        (Q ∩ Y).card = 0 ∧ v X = 0 ∧ w Y = 10 ∧ Paid v w X Y 2 0 := by
  dsimp only
  have vp : score k g P Q P = 2 := by simp [score,gp]
  have wq : score k g Q P Q = 2 := by simp [score,gq]
  have vq := (MoveSpare.cap (k := k) (Q := Q) (g := g) (X := Q) P
    (fun h => gq h.1)).1
  have wp := (MoveSpare.cap (k := k) (Q := P) (g := g) (X := P) Q
    (fun h => gp h.1)).1
  have paid : Paid (score k g P Q) (score k g Q P) P Q 0 0 :=
    ⟨le_rfl,le_rfl,by linarith,by linarith⟩
  have nv := MoveSpare.normal hP g Q
  have nw := MoveSpare.normal hQ g P
  refine ⟨nv,nw,⟨d,?_,?_,0,0,paid⟩,paid,by linarith,
    fun _ _ => MoveSpare.unique hP hQ gp gq cover,?_⟩
  · exact fun x _ => (nv.2.2 _ _ (erase_subset x Q)).trans (vq.trans vp.ge)
  · exact fun x _ => (nw.2.2 _ _ (erase_subset x P)).trans (wp.trans wq.ge)
  intro c hc ck
  refine ⟨?_,MoveSpare.sharp hP d gp gq hc ck⟩
  rintro X Y ⟨xy,_,e,f,p,q,_,_,a,b⟩
  constructor
  · intro gx
    have h := MoveSpare.gapAt hQ hP xy.symm gx f (by linarith)
    exact ⟨h.2,h.1⟩
  · exact fun gy => MoveSpare.gapAt hP hQ xy gy e (by linarith)
