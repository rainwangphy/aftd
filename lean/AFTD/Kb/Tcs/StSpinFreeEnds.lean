import AFTD.Prelude
import AFTD.Kb.Tcs.StSpinAlternative
import AFTD.Kb.Tcs.StSpinBalance
import AFTD.Kb.Tcs.StSpinPack

/-!
# st_spin_free_ends

Topic: graphs   Node: 2a7305ab0def

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. Use the parity principle in https://www.sciencedirect.com/science/article/pii/S009589561930125X and the rotation argument of arXiv:2406.07942, Lemma 2.4.

Let x,y be distinct nonadjacent endpoints of a simple path containing a specified set S of at least three vertices including the endpoints. Suppose all required vertices apart from the endpoints have odd degree and all optional vertices have even degree. There is another simple path between x and y visiting S.
-/

open STSpin

namespace STSpin

private theorem restrict_endpoints {V : Type*} {R H : V → V → Prop}
    {x y : V} (edge : ∀ u v, H u v → R u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x))
    {l : List V} (nd : l.Nodup) (ch : l.IsChain H)
    (last : l.getLast? = some x) (hd : l.headD x = y)
    {z : V} (hz : z ∈ l) (zx : z ≠ x) (zy : z ≠ y) : l.IsChain R := by
  have nl := List.ne_nil_of_mem hz
  have hy : l.head nl = y := by cases l <;> first | exact hd | contradiction
  have hx : l.getLast nl = x := by rwa [List.getLast?_eq_some_getLast nl,Option.some_inj] at last
  rw [List.isChain_iff_forall_rel_of_append_cons_cons] at ch ⊢
  intro a b pre post eq
  rcases edge a b (ch eq) with h|h
  · exact h
  have sub : List.IsInfix [a,b] l := ⟨pre,post,by simpa [List.append_assoc] using eq.symm⟩
  have e : [a,b] = l := nd.eq_of_head_mem_of_getLast_mem_of_infix sub
    (hne := nl) (by rw [hy]; simp; grind) (by rw [hx]; simp; grind)
  rw [← e] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  grind

end STSpin

theorem st_spin_free_ends {V : Type*} [Finite V] (R : V → V → Prop)
    (sym : ∀ ⦃a b⦄, R a b → R b a) (irr : ∀ a, ¬ R a a)
    (S : Set V) (x y : V) (xy : x ≠ y) (hx : x ∈ S) (hy : y ∈ S)
    (apart : ¬ R y x) (z : V) (hz : z ∈ S) (zx : z ≠ x) (zy : z ≠ y)
    (par : ∀ u, u ≠ x → u ≠ y → ({v | R u v}.ncard : ZMod 2) = STSpin.bit (u ∈ S))
    (p : List V) (hp : STSpin.Path R S x p) (epy : p.headD x = y) :
    ∃ l, STSpin.Path R S x l ∧ l.headD x = y ∧ l ≠ p := by
  classical
  let H := fun u v => R u v ∨ Odd {w | R y w}.ncard ∧ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))
  have hs : ∀ ⦃a b⦄, H a b → H b a := by
    rintro a b (h | ⟨ho,h|h⟩)
    · exact Or.inl (sym h)
    · exact Or.inr ⟨ho,Or.inr h.symm⟩
    · exact Or.inr ⟨ho,Or.inl h.symm⟩
  have ir : ∀ a, ¬ H a a := by
    intro a
    simp only [H,irr,false_or]
    grind
  have par' : ∀ u, u ≠ x → ({v | H u v}.ncard : ZMod 2) = STSpin.bit (u ∈ S ∧ u ≠ y) := by
    intro u ux
    by_cases uy : u = y
    · subst u
      rw [bit_false (fun h => h.2 rfl)]
      by_cases ho : Odd {w | R y w}.ncard
      · have eq : {v | H y v} = insert x {v | R y v} := by
          ext
          simp [H,ho,Ne.symm xy,or_comm]
        rw [eq, Set.ncard_insert_of_notMem (by exact apart),Nat.cast_add,ho.natCast_zmod_two,
          Nat.cast_one]
        decide
      · have eq : {v | H y v} = {v | R y v} := by ext; simp [H,ho]
        rw [eq,(Nat.not_odd_iff_even.mp ho).natCast_zmod_two]
    · have eq : {v | H u v} = {v | R u v} := by ext; simp [H,ux,uy]
      rw [eq,par u ux uy]
      simp [uy]
  have pH : STSpin.Path H S x p :=
    ⟨hp.1,hp.2.1.imp (fun {_ _} h => Or.inl h),hp.2.2⟩
  obtain ⟨l,⟨nd,ch,last,cov⟩,hd,ne⟩ := st_spin_alternative H hs ir S x y xy hx hy par' p pH epy
  exact ⟨l,⟨nd,STSpin.restrict_endpoints (fun _ _ h => h.imp_right And.right)
    nd ch last hd (cov z hz) zx zy,last,cov⟩,hd,ne⟩
