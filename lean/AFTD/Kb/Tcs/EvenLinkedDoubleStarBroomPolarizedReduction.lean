import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStar
import AFTD.Kb.Tcs.EvenLinkedDoubleStarBroomTipObstruction
import AFTD.Kb.Tcs.SimpleGraphRamseyNumber
import AFTD.Kb.Tcs.SimpleGraphRamseyProperty
import AFTD.Kb.Tcs.C

/-!
# even_linked_double_star_broom_polarized_reduction

Topic: combinatorics   Node: 8c3cf3b9ef52

Provenance: helper lemma. https://www.combinatorics.org/ojs/index.php/eljc/article/view/v23i3p29 and https://arxiv.org/abs/2611.19632; conditional on the explicit broom formula.

For n≥m≥2, p≥2 and n≤p+2, assume the exact broom Ramsey formula for the linked double star with arms n+m−1 and one. In a host of at least the conjectured Ramsey order avoiding the linked star with arms n,m in both colors, one color has a 2p-vertex path whose last endpoint has fewer than m neighbors outside it. At least n+1 vertices off the path join its first and last endpoints in opposite colors.
-/

open SimpleGraph Classical
open scoped BigOperators

private theorem ds1310_broom_polarized_reduction_src_path {p n m : ℕ} (i j : Fin (2*p)) (hij : i.val+1=j.val) :
    (even_linked_double_star p n m).Adj (.inl i) (.inl j) := by
  refine ⟨?_,Or.inl (Or.inl ⟨i,j,rfl,rfl,Or.inl hij⟩)⟩
  intro h; have := congrArg Fin.val (Sum.inl.inj h); omega

private theorem ds1310_broom_polarized_reduction_ramsey_up {U : Type*} (T : SimpleGraph U) {s N : ℕ} (hle : s ≤ N)
    (h : simple_graph_ramsey_property T T s) : simple_graph_ramsey_property T T N := by
  intro G
  let e : Fin s ↪ Fin N := ⟨fun i => i.castLE hle,fun i j he => Fin.ext (congrArg (fun i : Fin N => i.val) he)⟩
  let H := G.comap e
  have c : H.Copy G := ⟨⟨e,fun h => h⟩,e.injective⟩
  have cc : Hᶜ.Copy Gᶜ := ⟨⟨e,fun {a b} h => ⟨fun he => h.ne (e.injective he),h.2⟩⟩,e.injective⟩
  exact (h H).imp (fun t => t.trans ⟨c⟩) (fun t => t.trans ⟨cc⟩)

theorem even_linked_double_star_broom_polarized_reduction (p n m : ℕ) (hp : 2 ≤ p)
    (hm : 2 ≤ m) (hn : m ≤ n) (hsmall : n ≤ p+2)
    (hbroom : simple_graph_ramsey_number (even_linked_double_star p (n+m-1) 1)
      (even_linked_double_star p (n+m-1) 1) = max (2*(n+m-1)+2*p-1) (n+m-1+3*p+1))
    (N : ℕ) (hN : max (2*n+2*p-1) (n+2*m+3*p-1) ≤ N)
    (G : SimpleGraph (Fin N)) (hred : ¬(even_linked_double_star p n m).IsContained G)
    (hblue : ¬(even_linked_double_star p n m).IsContained Gᶜ) :
    ∃ H : SimpleGraph (Fin N), (H=G ∨ H=Gᶜ) ∧ ∃ P : Fin (2*p) ↪ Fin N,
      (∀ i j, i.val+1=j.val → H.Adj (P i) (P j)) ∧
      (∃ B : Finset (Fin N), B.card < m ∧ ∀ v, v ∉ Set.range P → H.Adj (P ⟨2*p-1,by omega⟩) v → v ∈ B) ∧
      ∃ A : Finset (Fin N), n+1 ≤ A.card ∧ ∀ v ∈ A, v ∉ Set.range P ∧
        H.Adj (P ⟨0,by omega⟩) v ∧ Hᶜ.Adj (P ⟨2*p-1,by omega⟩) v := by
  let T := even_linked_double_star p (n+m-1) 1
  let S := {r : ℕ | 0 < r ∧ simple_graph_ramsey_property T T r}
  have hmin : sInf S=max (2*(n+m-1)+2*p-1) (n+m-1+3*p+1) := hbroom
  have hs : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h,Nat.sInf_empty] at hmin
    omega
  have hmem := (Nat.sInf_mem hs).2
  have hforce := ds1310_broom_polarized_reduction_ramsey_up T (by omega : sInf S ≤ N) hmem G
  have hcol : ∃ H : SimpleGraph (Fin N), (H=G ∨ H=Gᶜ) ∧ T.IsContained H ∧ ¬(even_linked_double_star p n m).IsContained H := by
    rcases hforce with h|h
    · exact ⟨G,Or.inl rfl,h,hred⟩
    · exact ⟨Gᶜ,Or.inr rfl,h,hblue⟩
  obtain ⟨H,h,⟨f⟩,ha⟩ := hcol
  let P : Fin (2*p) ↪ Fin N := ⟨fun i => f (.inl i),fun _ _ he => Sum.inl.inj (f.injective he)⟩
  refine ⟨H,h,P,fun i j hij => f.toHom.map_rel' (ds1310_broom_polarized_reduction_src_path i j hij),?_⟩
  exact even_linked_double_star_broom_tip_obstruction H p n m (by omega) (by omega) f ha
