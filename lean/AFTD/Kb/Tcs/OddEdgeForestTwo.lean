import AFTD.Prelude

/-!
# odd_edge_forest_two

Topic: graphs   Node: d9f7f9879f01

Provenance: helper lemma. GH-8 submitted by @jowicoff, https://joshuawicoff.com/strong-odd-planar/StrongOdd-Planar-192-v1.0.pdf §4. Auxiliary for [6] Proposition 1.4, first part, https://korandi.org/docs/misc/setsgraphsnumbers/setsgraphsnumbers41.pdf#page=4 .

If the vertices of a finite simple graph have natural number depths, adjacent depths differ and each vertex has at most one lower neighbor, two edge colors suffice for every color to occur zero or oddly often at each vertex.
-/

open Finset in
theorem odd_edge_forest_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : V → ℕ) (ne : ∀ v w, G.Adj v w → d v ≠ d w)
    (uniq : ∀ v w u, G.Adj v w → G.Adj v u → d w < d v → d u < d v → w = u) :
    ∃ g : Sym2 V → Bool, ∀ v b,
      ((G.neighborFinset v).filter fun w => g s(v,w) = b) = ∅ ∨
      Odd ((G.neighborFinset v).filter fun w => g s(v,w) = b).card := by
  classical
  let ok := fun (g : Sym2 V → Bool) (v : V) => ∀ b : Bool,
    ((G.neighborFinset v).filter fun w => g s(v,w) = b) = ∅ ∨
      Odd ((G.neighborFinset v).filter fun w => g s(v,w) = b).card
  have go (T : Finset V) : ∃ g : Sym2 V → Bool, ∀ v ∈ T, ok g v := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      rcases T.eq_empty_or_nonempty with rfl | nt
      · exact ⟨fun _ => false, by simp⟩
      obtain ⟨v,hv,mx⟩ := T.exists_max_image d nt
      obtain ⟨g,hg⟩ := ih (T.erase v) (erase_ssubset hv)
      let N := G.neighborFinset v
      rcases N.eq_empty_or_nonempty with empty | nv
      · refine ⟨g,?_⟩
        intro x hx
        by_cases eq : x = v
        · subst x
          intro b
          left
          change (N.filter fun w => g s(v,w) = b) = ∅
          rw [empty,filter_empty]
        exact hg x (mem_erase.mpr ⟨eq,hx⟩)
      obtain ⟨u,hu,mn⟩ := N.exists_min_image d nv
      let c := g s(v,u)
      let h := fun e : Sym2 V =>
        if v ∈ e then (if Odd N.card ∨ e = s(v,u) then c else !c) else g e
      have here (w : V) : h s(v,w) = if Odd N.card ∨ w = u then c else !c := by
        have e : s(v,w) = s(v,u) ↔ w = u := by
          rw [Sym2.eq_iff]
          exact ⟨fun a => a.elim And.right (fun z => z.2.trans z.1),
            fun a => Or.inl ⟨rfl,a⟩⟩
        simp only [h,Sym2.mem_mk_left,if_true,e]
      have at_v : ok h v := by
        intro b
        change (N.filter fun w => h s(v,w) = b) = ∅ ∨
          Odd (N.filter fun w => h s(v,w) = b).card
        by_cases odd : Odd N.card
        · by_cases cb : c = b
          · right
            have eq : (N.filter fun w => h s(v,w) = b) = N :=
              filter_eq_self.mpr fun w _ => by rw [here,if_pos (Or.inl odd),cb]
            rw [eq]
            exact odd
          left
          simp [here,odd,cb]
        by_cases cb : c = b
        · subst b
          right
          have diff : (!c) ≠ c := (show ∀ t : Bool, (!t) ≠ t by decide) c
          have eq : (N.filter fun w => h s(v,w) = c) = {u} := by
            ext w
            by_cases e : w = u
            · subst w
              simp [here,hu]
            simp [here,odd,e,diff]
          rw [eq,card_singleton]
          exact ⟨0,rfl⟩
        right
        have flip : (!c) = b := (show ∀ t z : Bool, t ≠ z → (!t) = z by decide) c b cb
        have eq : (N.filter fun w => h s(v,w) = b) = N.erase u := by
          ext w
          by_cases e : w = u
          · subst w
            simp [here,cb]
          simp [here,odd,e,flip]
        rw [eq,card_erase_of_mem hu,Nat.odd_iff]
        rw [Nat.odd_iff] at odd
        have := card_pos.mpr nv
        omega
      refine ⟨h,?_⟩
      intro x hx
      by_cases xv : x = v
      · exact xv.symm ▸ at_v
      have old (y : V) (hy : y ∈ G.neighborFinset x) : h s(x,y) = g s(x,y) := by
        by_cases yv : y = v
        · subst y
          have adj := ((G.mem_neighborFinset x v).mp hy).symm
          have lt : d x < d v := lt_of_le_of_ne (mx x hx) (ne v x adj).symm
          have eq := uniq v x u adj ((G.mem_neighborFinset v u).mp hu) lt
            ((mn x ((G.mem_neighborFinset v x).mpr adj)).trans_lt lt)
          rw [Sym2.eq_swap (a:=x) (b:=v),here,if_pos (Or.inr eq),eq]
        have out : v ∉ s(x,y) := fun z => (Sym2.mem_iff.mp z).elim (Ne.symm xv) (Ne.symm yv)
        simp only [h,if_neg out]
      intro b
      have eq : ((G.neighborFinset x).filter fun y => h s(x,y) = b) =
          ((G.neighborFinset x).filter fun y => g s(x,y) = b) :=
        filter_congr fun y hy => by rw [old y hy]
      rw [eq]
      exact hg x (mem_erase.mpr ⟨xv,hx⟩) b
  obtain ⟨g,hg⟩ := go univ
  exact ⟨g,fun v => hg v (mem_univ v)⟩
