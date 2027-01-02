import AFTD.Prelude
import AFTD.Kb.Tcs.StTurnInvolution
import AFTD.Kb.Tcs.StSpinPack

/-!
# st_spin_balance

Topic: graphs   Node: 5334edfe9415

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. Use the parity principle in https://www.sciencedirect.com/science/article/pii/S009589561930125X and the rotation argument of arXiv:2406.07942, Lemma 2.4.

Fix a symmetric irreflexive relation and a family F of all simple chains covering S and ending at x, with the first-step and extension properties of st_spin_pack. For any v, modulo two, the number of chains whose head is adjacent to v equals the number with v second plus the number with v first and outside S.
-/

open Finset
namespace STSpin
variable {V : Type*}

noncomputable def bit (p : Prop) : ZMod 2 := by classical exact if p then 1 else 0

theorem bit_true {p : Prop} (h : p) : bit p = 1 := by simp [bit,h]
theorem bit_false {p : Prop} (h : ¬ p) : bit p = 0 := by simp [bit,h]

private theorem sum_bits {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ a ∈ s, bit (p a)) = ∑ _a ∈ s.filter p, (1 : ZMod 2) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : p a <;> simp [bit,h]

private theorem fresh_sum (R : V → V → Prop) (sym : ∀ ⦃a b⦄, R a b → R b a)
    (S : Set V) (x : V) (F : Finset (List V)) (v : V)
    (mem : ∀ l, l ∈ F ↔ Path R S x l)
    (prepend : ∀ l v, v :: l ∈ F ∧ v ∉ S ↔
      l ∈ F ∧ v ∉ l ∧ v ∉ S ∧ R v (l.headD x)) :
    (∑ l ∈ F, bit (R (l.headD x) v ∧ v ∉ l)) =
    ∑ l ∈ F, bit (l.headD x = v ∧ v ∉ S) := by
  classical
  rw [sum_bits, sum_bits]
  apply Finset.sum_bij (fun l _ => v :: l)
  · intro l hl
    obtain ⟨hl,edge,fresh⟩ := mem_filter.mp hl
    have hv : v ∉ S := fun h => fresh (((mem l).mp hl).2.2.2 _ h)
    exact mem_filter.mpr ⟨((prepend l v).mpr ⟨hl,fresh,hv,sym edge⟩).1,rfl,hv⟩
  · exact fun _ _ _ _ e => (List.cons.inj e).2
  · intro l hl
    obtain ⟨hl,hd,hv⟩ := mem_filter.mp hl
    cases l with
    | nil => simp [mem,Path] at hl
    | cons w l =>
      change w = v at hd
      subst w
      obtain ⟨hl',fresh,_,edge⟩ := (prepend l v).mp ⟨hl,hv⟩
      exact ⟨l,mem_filter.mpr ⟨hl',sym edge,fresh⟩,rfl⟩
  · intros
    rfl

private theorem spin_zero [DecidableEq V] (R : V → V → Prop)
    (sym : ∀ ⦃a b⦄, R a b → R b a) (irr : ∀ a, ¬R a a)
    (S : Set V) (x : V) (F : Finset (List V)) (v : V)
    (mem : ∀ l, l ∈ F ↔ Path R S x l) :
    (∑ l ∈ F, bit (R (l.headD x) v ∧ v ∈ l ∧ l[1]? ≠ some v)) = 0 := by
  classical
  let A := F.filter (fun l => R (l.headD x) v ∧ v ∈ l ∧ l[1]? ≠ some v)
  have pair (l) (hl : l ∈ A) :
      turn v l ∈ A ∧ turn v l ≠ l ∧ turn v (turn v l) = l := by
    obtain ⟨hl,edge,hv,ne⟩ := Finset.mem_filter.mp hl
    obtain ⟨nd,ch,last,cov⟩ := (mem l).mp hl
    obtain ⟨perm,back,ch',edge',inv,fix⟩ := st_turn_involution sym irr l x v nd ch hv edge
    have neq := mt fix.mp ne
    have path : Path R S x (turn v l) :=
      ⟨perm.nodup_iff.mpr nd,ch',back.trans last,fun u hu => perm.mem_iff.mpr (cov u hu)⟩
    have ne' : (turn v l)[1]? ≠ some v := by
      intro e
      have h := (st_turn_involution sym irr (turn v l) x v path.1 ch'
        (perm.mem_iff.mpr hv) edge').2.2.2.2.2.mpr e
      exact neq (h.symm.trans inv)
    exact ⟨mem_filter.mpr ⟨(mem _).mpr path,edge',perm.mem_iff.mpr hv,ne'⟩,neq,inv⟩
  rw [sum_bits]
  change (∑ _l ∈ A, (1 : ZMod 2)) = 0
  exact Finset.sum_involution (fun l _ => turn v l)
    (fun _ _ => by decide) (fun l hl _ => (pair l hl).2.1)
    (fun l hl => (pair l hl).1) (fun l hl => (pair l hl).2.2)

end STSpin
open STSpin

theorem st_spin_balance {V : Type*} (R : V → V → Prop)
    (sym : ∀ ⦃a b⦄, R a b → R b a) (irr : ∀ a, ¬R a a)
    (S : Set V) (x : V) (F : Finset (List V)) (v : V)
    (mem : ∀ l, l ∈ F ↔ STSpin.Path R S x l)
    (first : ∀ l ∈ F, 2 ≤ l.length ∧ l.headD x ≠ x ∧
      ∃ w, l[1]? = some w ∧ R (l.headD x) w)
    (prepend : ∀ l v, v :: l ∈ F ∧ v ∉ S ↔
      l ∈ F ∧ v ∉ l ∧ v ∉ S ∧ R v (l.headD x)) :
    (∑ l ∈ F, bit (R (l.headD x) v)) =
      (∑ l ∈ F, bit (l[1]? = some v)) + ∑ l ∈ F, bit (l.headD x = v ∧ v ∉ S) := by
  classical
  rw [← STSpin.fresh_sum R sym S x F v mem prepend]
  have h0 := STSpin.spin_zero R sym irr S x F v mem
  conv_rhs => rw [← add_zero (_ + _), ← h0]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro l hl
  by_cases hv : l[1]? = some v
  · obtain ⟨w,hw,edge⟩ := (first l hl).2.2
    obtain rfl := Option.some.inj (hw.symm.trans hv)
    have hv' : w ∈ l := List.mem_of_getElem? hw
    simp [STSpin.bit,edge,hw,hv',-List.headD_eq_head?_getD]
  · by_cases hv' : v ∈ l <;> simp [STSpin.bit,hv,hv']
