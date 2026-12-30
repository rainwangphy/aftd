import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiSixLeafPellLoss
import AFTD.Kb.Tcs.BonsaiDeweightUnboundedLoss
import AFTD.Kb.Tcs.BonsaiBoundedCenterWindow
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.BonsaiHookRow

/-!
# bonsai_center_window_lower

Topic: combinatorics   Node: ca633fe10fe6

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 via Corollary 7.7. Experiment 66956, IN-2257, formalized at harvest IN-3436 using bonsai_six_leaf_pell_loss and bonsai_deweight_unbounded_loss. This tests the cutoff in bonsai_bounded_center_window.

Two nonisomorphic rooted ancestor orders on ten vertices have identical raw hook rows and hook moments at orders five through ten inclusive. Every proper subtree has at most four vertices. Thus the uniform cutoff k in bonsai_bounded_center_window must be at least six for D=4, even with both distinguished vertices at the roots. The first root has three leaf children, a two-vertex path and a unary vertex over a two-leaf star. The second has two leaf children, a two-leaf star and a vertex over a leaf and a two-vertex path.
-/

namespace BonsaiCenterWitness
open BonsaiPell Finset
open scoped Classical
noncomputable section
attribute [local instance] Forest.ft
set_option maxHeartbeats 1600000
set_option maxRecDepth 3800

private def leftForest : Forest :=
  plus (plus (leaves 3) (cap one)) (cap (cap (leaves 2)))

private def rightForest : Forest :=
  plus (plus (leaves 2) (cap (leaves 2))) (cap (plus one (cap one)))

private lemma orders : sz leftForest = 9 ∧ sz rightForest = 9 := by
  norm_num [leftForest,rightForest,sz_plus,sz_leaves,sz_cap,one,sz_nil]

private def narrow (a : Forest) : Prop :=
  ∀ x : a.V, {y | a.A x y}.ncard ≤ 4

private lemma narrow_of_size (a : Forest) (h : sz a ≤ 4) : narrow a := by
  intro x
  have b := Set.ncard_le_card {y | a.A x y}
  rw [Nat.card_eq_fintype_card] at b
  exact b.trans h

private lemma narrow_sum {a b : Forest} (ha : narrow a) (hb : narrow b) :
    narrow (plus a b) := by
  rintro (x|x)
  · have sub : {y | (plus a b).A (.inl x) y} ⊆
        (Sum.inl : a.V → a.V ⊕ b.V) '' {y | a.A x y} := by
      rintro (y|y) hy
      · exact ⟨y,hy,rfl⟩
      · exact False.elim hy
    refine (Set.ncard_le_ncard sub).trans (le_trans ?_ (ha x))
    exact Set.ncard_image_le (Set.toFinite _)
  · have sub : {y | (plus a b).A (.inr x) y} ⊆
        (Sum.inr : b.V → a.V ⊕ b.V) '' {y | b.A x y} := by
      rintro (y|y) hy
      · exact False.elim hy
      · exact ⟨y,hy,rfl⟩
    refine (Set.ncard_le_ncard sub).trans (le_trans ?_ (hb x))
    exact Set.ncard_image_le (Set.toFinite _)

private lemma bounds : narrow leftForest ∧ narrow rightForest := by
  unfold leftForest rightForest
  constructor <;> refine narrow_sum (narrow_sum (narrow_of_size _ ?_)
    (narrow_of_size _ ?_)) (narrow_of_size _ ?_) <;>
    norm_num [sz_cap,one,sz_nil,sz_plus,sz_leaves]

private lemma centered (a : Forest) (h : narrow a) (e : Fin 10 ≃ (cap a).V) :
    ∃ p : Fin 10, (∀ y, liftA (cap a) e p y) ∧
      ∀ x, x ≠ p → {y | liftA (cap a) e x y}.ncard ≤ 4 := by
  obtain ⟨p,hp⟩ := e.surjective (Sum.inl () : Unit ⊕ a.V)
  refine ⟨p,?_,?_⟩
  · intro y
    unfold liftA
    rw [hp]
    exact True.intro
  intro x ne
  obtain ⟨u,hu⟩ : ∃ u : a.V, e x = Sum.inr u := by
    cases hx : e x with
    | inl v =>
      cases v
      exact False.elim (ne (e.injective (hx.trans hp.symm)))
    | inr u => exact ⟨u,rfl⟩
  have sub : {y | liftA (cap a) e x y} ⊆
      (fun v : a.V => e.symm (Sum.inr v)) '' {v | a.A u v} := by
    intro y hy
    change (cap a).A (e x) (e y) at hy
    rw [hu] at hy
    cases he : e y with
    | inl v =>
      rw [he] at hy
      exact False.elim hy
    | inr v =>
      rw [he] at hy
      exact ⟨v,hy,by dsimp only; rw [← he,e.symm_apply_apply]⟩
  refine (Set.ncard_le_ncard sub).trans (le_trans ?_ (h u))
  exact Set.ncard_image_le (Set.toFinite _)

private lemma plain_iso {a b : Forest} (e : a.V ≃ b.V)
    (h : ∀ x y, a.A x y ↔ b.A (e x) (e y)) : E a (1:ℤ) 2 = E b 1 2 := by
  let g := e.finsetCongr
  unfold E
  refine Fintype.sum_equiv g _ _ ?_
  intro s
  have hm : missed a.A s = missed b.A (g s) := by
    unfold missed misses
    apply card_equiv e
    intro x
    simp only [hits,mem_filter,mem_univ,true_and]
    constructor
    · intro q y hy
      obtain ⟨v,rfl⟩ := e.surjective y
      exact fun u => q v (by simpa [g] using hy) ((h x v).mpr u)
    · intro q y hy
      exact fun u => q (e y) (by simpa [g] using hy) ((h x y).mp u)
  simp only [mass,one_pow,hm]

variable {R : Type} [CommRing R]

private lemma plain_difference (t z : R) :
    E leftForest t z - E rightForest t z = t^6 * (1+t*z)^2 * (z-1)^2 * z^4 := by
  simp only [leftForest,rightForest,one,E_add,E_cap,E_leaves,E_nil,
    sz_leaves,sz_plus,sz_cap,sz_nil,Nat.reduceAdd]
  ring

private lemma separated (e : Fin 10 ≃ (cap leftForest).V)
    (f : Fin 10 ≃ (cap rightForest).V) :
    ¬ ∃ p : Equiv.Perm (Fin 10), ∀ x y,
      liftA (cap leftForest) e x y ↔ liftA (cap rightForest) f (p x) (p y) := by
  rintro ⟨p,h⟩
  have same : E (cap leftForest) (1:ℤ) 2 = E (cap rightForest) 1 2 := by
    apply plain_iso (a := cap leftForest) (b := cap rightForest) (e.symm.trans (p.trans f))
    intro x y
    simpa only [liftA,Equiv.trans_apply,Equiv.apply_symm_apply] using
      h (e.symm x) (e.symm y)
  rw [E_cap,E_cap,orders.1,orders.2] at same
  have dif := plain_difference (1:ℤ) 2
  norm_num at same dif
  linarith

private lemma no_lower (a b c : Forest) (ha : 0 < sz a) (hb : 0 < sz b)
    (hab : sz a + sz b = 5) (hc : sz c = 4) (t z : R) (ht : t^6 = 0) :
    t * W (plus (plus a b) c) t z = 0 := by
  have van (d : ℕ) (hd : 5 ≤ d) : t * (t*z)^d = 0 := by
    rw [mul_pow,← mul_assoc,← pow_succ',zero_of ht (by omega),zero_mul]
  calc
    _ = t * (t*z)^(4+sz b) * W a t z + t * (t*z)^(4+sz a) * W b t z +
        t * (t*z)^5 * W c t z := by
      rw [W_add,W_add,sz_plus,hab,hc,pow_add,pow_add]
      ring
    _ = 0 := by rw [van (4+sz b) (by omega),van (4+sz a) (by omega),van 5 le_rfl]; ring

private lemma weighted (t z : R) (ht : t^6 = 0) :
    W (cap leftForest) t z = W (cap rightForest) t z := by
  have h : E leftForest t z = E rightForest t z := sub_eq_zero.mp (by
    rw [plain_difference,ht,zero_mul,zero_mul,zero_mul])
  have hl : t * W leftForest t z = 0 := by
    unfold leftForest
    refine no_lower _ _ _ ?_ ?_ ?_ ?_ t z ht <;>
      norm_num [sz_cap,one,sz_nil,sz_plus,sz_leaves]
  have hr : t * W rightForest t z = 0 := by
    unfold rightForest
    refine no_lower _ _ _ ?_ ?_ ?_ ?_ t z ht <;>
      norm_num [sz_cap,one,sz_nil,sz_plus,sz_leaves]
  rw [W_cap leftForest t z (zero_of ht (by rw [orders.1]; decide)),
    W_cap rightForest t z (zero_of ht (by rw [orders.2]; decide)),h,hl,hr]

open Polynomial BonsaiLiftLoss in
private lemma rows (e : Fin 10 ≃ (cap leftForest).V)
    (f : Fin 10 ≃ (cap rightForest).V) (i : ℕ) (hi : i ≤ 5) :
    bonsai_hook_row (liftA (cap leftForest) e) (10-i) =
      bonsai_hook_row (liftA (cap rightForest) f) (10-i) := by
  obtain ⟨S,inst,g,d,_,_,hm,_⟩ := quotient 6
  have v : g (score (liftA (cap leftForest) e) (X:Poly) (C X)) =
      g (score (liftA (cap rightForest) f) (X:Poly) (C X)) := by
    rw [sendWeighted,sendWeighted]
    exact weighted _ _ hm
  have w := (d _ _).mp v i (by omega)
  rw [readHook _ (by omega),readHook _ (by omega)] at w
  exact w

end
end BonsaiCenterWitness

open BonsaiCenterWitness BonsaiPell

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 3800 in
theorem bonsai_center_window_lower :
    ∃ A B : Fin 10 → Fin 10 → Prop,
      is_bonsai_ancestor_order A ∧ is_bonsai_ancestor_order B ∧
      (∃ p : Fin 10, (∀ y, A p y) ∧ ∀ x, x ≠ p → {y | A x y}.ncard ≤ 4) ∧
      (∃ q : Fin 10, (∀ y, B q y) ∧ ∀ x, x ≠ q → {y | B x y}.ncard ≤ 4) ∧
      (∀ j ≤ 5, bonsai_hook_row A (10-j) = bonsai_hook_row B (10-j)) ∧
      (∀ j ≤ 5, bonsai_hook_moment A (10-j) = bonsai_hook_moment B (10-j)) ∧
      ¬ ∃ p : Equiv.Perm (Fin 10), ∀ x y, A x y ↔ B (p x) (p y) := by
  letI : Fintype (cap leftForest).V := (cap leftForest).ft
  letI : Fintype (cap rightForest).V := (cap rightForest).ft
  have la : sz (cap leftForest) = 10 := by rw [sz_cap,orders.1]
  have lb : sz (cap rightForest) = 10 := by rw [sz_cap,orders.2]
  let e : Fin 10 ≃ (cap leftForest).V := (Fintype.equivFinOfCardEq la).symm
  let f : Fin 10 ≃ (cap rightForest).V := (Fintype.equivFinOfCardEq lb).symm
  refine ⟨liftA (cap leftForest) e,liftA (cap rightForest) f,
    lift_order leftForest e,lift_order rightForest f,centered _ bounds.1 e,
    centered _ bounds.2 f,rows e f,?_,separated e f⟩
  intro j hj
  have w := rows e f j hj
  rw [row_eq,row_eq] at w
  rw [← read_layer,← read_layer,w]
