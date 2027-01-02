import AFTD.Prelude
import AFTD.Kb.Tcs.StSpinBalance
import AFTD.Kb.Tcs.StSpinPack

/-!
# st_spin_alternative

Topic: graphs   Node: de19ce59d354

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. Use the parity principle in https://www.sciencedirect.com/science/article/pii/S009589561930125X and the rotation argument of arXiv:2406.07942, Lemma 2.4.

For a finite simple adjacency relation R let x,y be distinct required vertices of S. Suppose all other required vertices have odd degree, y has even degree and all optional vertices have even degree. For each simple chain from y to x visiting S there is another such chain.
-/

open STSpin Finset

namespace STSpin

theorem sum_bit {V : Type*} [Fintype V] (p : V → Prop) :
    (∑ v, STSpin.bit (p v)) = ({v | p v}.ncard : ZMod 2) := by
  classical
  simp only [STSpin.bit, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Set.ncard_eq_toFinset_card']
  congr 2
  ext
  simp

private theorem endpoint_balance {V : Type*} [Fintype V] (R : V → V → Prop)
    (S : Set V) (x y : V) (hy : y ∈ S)
    (par : ∀ z, z ≠ x → ({v | R z v}.ncard : ZMod 2) = STSpin.bit (z ∈ S ∧ z ≠ y))
    (l : List V) (ne : l.headD x ≠ x)
    (first : ∃ w, l[1]? = some w ∧ R (l.headD x) w) :
    (∑ v, STSpin.bit (R (l.headD x) v)) + STSpin.bit (l.headD x = y) =
      (∑ v, STSpin.bit (l[1]? = some v)) + ∑ v, STSpin.bit (l.headD x = v ∧ v ∉ S) := by
  classical
  obtain ⟨w,hw,_⟩ := first
  have h1 : (∑ v, STSpin.bit (l[1]? = some v)) = 1 := by
    simp [hw,STSpin.bit]
  have h2 : (∑ v, STSpin.bit (l.headD x = v ∧ v ∉ S)) = STSpin.bit (l.headD x ∉ S) := by
    rw [Finset.sum_eq_single (l.headD x)]
    · simp
    · intro v _ hv
      exact bit_false (fun h => hv h.1.symm)
    · simp
  rw [sum_bit, par _ ne, h1, h2]
  by_cases h : l.headD x = y
  · simp [-List.headD_eq_head?_getD,STSpin.bit,h,hy]
  · by_cases h' : l.headD x ∈ S
    · simp [-List.headD_eq_head?_getD,STSpin.bit,h,h']
    · simp [-List.headD_eq_head?_getD,STSpin.bit,h,h']
      <;> decide

end STSpin

theorem st_spin_alternative {V : Type*} [Finite V] (R : V → V → Prop)
    (sym : ∀ ⦃a b⦄, R a b → R b a) (irr : ∀ a, ¬R a a)
    (S : Set V) (x y : V) (xy : x ≠ y) (hx : x ∈ S) (hy : y ∈ S)
    (par : ∀ z, z ≠ x → ({v | R z v}.ncard : ZMod 2) = STSpin.bit (z ∈ S ∧ z ≠ y))
    (p : List V) (hp : STSpin.Path R S x p) (epy : p.headD x = y) :
    ∃ l, STSpin.Path R S x l ∧ l.headD x = y ∧ l ≠ p := by
  classical
  letI := Fintype.ofFinite V
  obtain ⟨F,mem,first,prepend⟩ := st_spin_pack R S x y xy hx hy
  have h := Finset.sum_congr (s₁ := F) (s₂ := F) rfl
    (fun l hl => STSpin.endpoint_balance R S x y hy par l (first l hl).2.1 (first l hl).2.2)
  simp only [Finset.sum_add_distrib] at h
  have z : (∑ l ∈ F, STSpin.bit (l.headD x = y)) = 0 := by
    have hh := congrArg (fun f : V → ZMod 2 => ∑ v, f v)
      (funext fun v => st_spin_balance R sym irr S x F v mem first prepend)
    rw [Finset.sum_add_distrib,Finset.sum_comm,Finset.sum_comm
      (s := Finset.univ) (t := F),Finset.sum_comm (s := Finset.univ) (t := F)] at hh
    exact add_left_cancel (h.trans (hh.symm.trans (add_zero _).symm))
  by_contra! only
  have eq : (∑ l ∈ F, STSpin.bit (l.headD x = y)) = 1 := by
    rw [Finset.sum_eq_single p]
    · exact bit_true epy
    · exact fun l hl ne => bit_false (fun he => ne (only l ((mem l).mp hl) he))
    · exact fun h => (h ((mem p).mpr hp)).elim
  exact zero_ne_one (z.symm.trans eq)
