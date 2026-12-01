import AFTD.Prelude
import AFTD.Kb.Tcs.CubeRipsFaces
import AFTD.Kb.Tcs.FiniteFaceElementaryCollapse
import AFTD.Kb.Tcs.HammingCloseSkewSystem

/-!
# cube_rips_induced_collapse_of_close_skew_bound

Topic: combinatorics   Node: f928378a78d5

Provenance: helper lemma. Constructive vertex-link form of the collapse transfer in https://arxiv.org/html/2611.20820v1, Lemma 5.1 and Theorem 1.2

If every close-skew system with points and witnesses in a vertex set W has at most d pairs, the induced hypercube Rips face family on W collapses to the void family using faces of size at most d.
-/

namespace RipsCollapseProof

private def joinAt {V : Type*} [DecidableEq V] (v : V) (D L : Finset (Finset V)) :=
  D ∪ L.image (insert v)

private theorem join_step {V : Type*} [DecidableEq V] {v : V} {D L L' : Finset (Finset V)}
    (hD : ∀ F ∈ D, v ∉ F) (hL : ∀ F ∈ L, v ∉ F) {d : ℕ}
    (hs : finite_face_elementary_collapse d L L') :
    finite_face_elementary_collapse (d+1) (joinAt v D L) (joinAt v D L') := by
  classical
  obtain ⟨σ, hσ, hc, ⟨τ,hτ,hστ,htop⟩,rfl⟩ := hs
  have lift_mem {F : Finset V} (hF : F ∈ L) : insert v F ∈ joinAt v D L :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hF)
  refine ⟨insert v σ, lift_mem hσ, (Finset.card_insert_le ..).trans (by omega), ?_, ?_⟩
  · refine ⟨insert v τ, lift_mem hτ, Finset.insert_subset_insert _ hστ, ?_⟩
    intro F hF hsub
    rcases Finset.mem_union.mp hF with hF | hF
    · exact False.elim (hD F hF (hsub (Finset.mem_insert_self ..)))
    · obtain ⟨G,hG,rfl⟩ := Finset.mem_image.mp hF
      exact Finset.insert_subset_insert _ (htop G hG ((Finset.insert_subset_insert_iff (hL σ hσ)).mp hsub))
  · ext F
    simp only [joinAt, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro (hF | ⟨G,⟨hG,hσG⟩,rfl⟩)
      · exact ⟨Or.inl hF, fun he => hD F hF (he (Finset.mem_insert_self ..))⟩
      · exact ⟨Or.inr ⟨G,hG,rfl⟩, fun he => hσG ((Finset.insert_subset_insert_iff (hL σ hσ)).mp he)⟩
    · rintro ⟨hF, hn⟩
      rcases hF with hF | ⟨G,hG,rfl⟩
      · exact Or.inl hF
      · exact Or.inr ⟨G,⟨hG, fun he => hn (Finset.insert_subset_insert _ he)⟩,rfl⟩

private theorem join_chain {V : Type*} [DecidableEq V] {v : V} {D L : Finset (Finset V)}
    (hD : ∀ F ∈ D, v ∉ F) (hL : ∀ F ∈ L, v ∉ F) {d : ℕ}
    (hc : Relation.ReflTransGen (finite_face_elementary_collapse d) L ∅) :
    Relation.ReflTransGen (finite_face_elementary_collapse (d+1)) (joinAt v D L) D := by
  induction hc using Relation.ReflTransGen.head_induction_on with
  | refl => simpa [joinAt] using (Relation.ReflTransGen.refl (r := finite_face_elementary_collapse (d+1)) (a := D))
  | @head A B hs _ ih =>
    apply Relation.ReflTransGen.head (join_step hD hL hs)
    apply ih
    obtain ⟨σ,_,_,_,rfl⟩ := hs
    exact fun F hF => hL F (Finset.mem_filter.mp hF).1

private def induced (n r : ℕ) (W : Finset (Fin n → Bool)) :=
  (cube_rips_faces n r).filter (fun F => F ⊆ W)

private theorem mem_induced {n r : ℕ} {W F : Finset (Fin n → Bool)} :
    F ∈ induced n r W ↔ F ⊆ W ∧ ∀ x ∈ F, ∀ y ∈ F, hammingDist x y ≤ r := by
  simp [induced, cube_rips_faces, and_comm]

private def neighbors {n : ℕ} (r : ℕ) (W : Finset (Fin n → Bool)) (v : Fin n → Bool) :=
  (W.erase v).filter (fun x => hammingDist v x ≤ r)

private theorem split_vertex {n r : ℕ} {W : Finset (Fin n → Bool)} {v : Fin n → Bool} (hv : v ∈ W) :
    induced n r W = joinAt v (induced n r (W.erase v)) (induced n r (neighbors r W v)) := by
  classical
  ext F
  simp only [joinAt, Finset.mem_union, Finset.mem_image, mem_induced]
  constructor
  · rintro ⟨hFW, hC⟩
    by_cases h : v ∈ F
    · right
      refine ⟨F.erase v, ⟨?_, ?_⟩, Finset.insert_erase h⟩
      · intro x hx
        obtain ⟨hne,hxF⟩ := Finset.mem_erase.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne,hFW hxF⟩,hC _ h _ hxF⟩
      · exact fun x hx y hy => hC x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
    · exact Or.inl ⟨fun x hx => Finset.mem_erase.mpr ⟨fun e => h (e ▸ hx),hFW hx⟩,hC⟩
  · rintro (⟨hF,hC⟩ | ⟨G,⟨hG,hC⟩,rfl⟩)
    · exact ⟨hF.trans (Finset.erase_subset _ _), hC⟩
    · refine ⟨Finset.insert_subset hv (fun x hx => Finset.mem_of_mem_erase (Finset.mem_filter.mp (hG hx)).1), ?_⟩
      intro x hx y hy
      by_cases ex : x = v
      · subst x
        rcases Finset.mem_insert.mp hy with ey | hyG
        · rw [ey]; simp
        · exact (Finset.mem_filter.mp (hG hyG)).2
      · have hxG := (Finset.mem_insert.mp hx).resolve_left ex
        rcases Finset.mem_insert.mp hy with ey | hyG
        · rw [ey, hammingDist_comm]
          exact (Finset.mem_filter.mp (hG hxG)).2
        · exact hC _ hxG _ hyG

private theorem extend_system {n r k : ℕ} {W : Finset (Fin n → Bool)} {a b : Fin n → Bool}
    (ha : a ∈ W) (hb : b ∈ W) (hfar : r < hammingDist b a)
    (v w : Fin k → Fin n → Bool) (hm : ∀ i, v i ∈ neighbors r W a ∧ w i ∈ neighbors r W a)
    (hs : hamming_close_skew_system r v w) :
    (∀ i : Fin (k+1), (Fin.cons (α := fun _ => Fin n → Bool) a v i) ∈ W ∧ (Fin.cons (α := fun _ => Fin n → Bool) b w i) ∈ W) ∧
      hamming_close_skew_system r (Fin.cons a v) (Fin.cons b w) := by
  rcases hs with ⟨hclose,hdiag,hcross⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    refine Fin.cases ⟨ha,hb⟩ (fun j => ?_) i
    exact ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp (hm j).1).1,
      Finset.mem_of_mem_erase (Finset.mem_filter.mp (hm j).2).1⟩
  · intro i
    refine Fin.cases ?_ (fun x => ?_) i
    · intro j
      refine Fin.cases (by simp) (fun y => ?_) j
      exact (Finset.mem_filter.mp (hm y).1).2
    · intro j
      refine Fin.cases ?_ (fun y => hclose x y) j
      simpa [hammingDist_comm] using (Finset.mem_filter.mp (hm x).1).2
  · intro i
    exact Fin.cases hfar (fun j => hdiag j) i
  · intro i
    refine Fin.cases (by simp) (fun x => ?_) i
    intro j
    refine Fin.cases ?_ (fun y hy => hcross x y (Fin.succ_lt_succ_iff.mp hy)) j
    intro _
    simpa [hammingDist_comm] using (Finset.mem_filter.mp (hm x).2).2

end RipsCollapseProof

open RipsCollapseProof

theorem cube_rips_induced_collapse_of_close_skew_bound (n r d : ℕ) (W : Finset (Fin n → Bool)) (hBound : ∀ (k : ℕ) (v w : Fin k → Fin n → Bool), (∀ i, v i ∈ W ∧ w i ∈ W) → hamming_close_skew_system r v w → k ≤ d) : Relation.ReflTransGen (finite_face_elementary_collapse d) ((cube_rips_faces n r).filter (fun F => F ⊆ W)) ∅ := by
  classical
  change Relation.ReflTransGen _ (induced n r W) ∅
  induction W using Finset.strongInductionOn generalizing d with
  | _ W ih =>
    by_cases hcl : ∀ a ∈ W, ∀ b ∈ W, hammingDist b a ≤ r
    · apply Relation.ReflTransGen.single
      have hW : W ∈ induced n r W := mem_induced.mpr ⟨Finset.Subset.rfl, fun a ha b hb => hcl b hb a ha⟩
      exact ⟨∅, mem_induced.mpr (by simp), by simp, ⟨W,hW,by simp,
        fun F hF _ => (mem_induced.mp hF).1⟩, by simp⟩
    · push_neg at hcl
      obtain ⟨a,ha,b,hb,hfar⟩ := hcl
      have hdel := ih (W.erase a) (Finset.erase_ssubset ha) d (fun k v w hm =>
        hBound k v w (fun i => ⟨Finset.mem_of_mem_erase (hm i).1,Finset.mem_of_mem_erase (hm i).2⟩))
      have hplus (k : ℕ) (v w : Fin k → Fin n → Bool)
          (hm : ∀ i, v i ∈ neighbors r W a ∧ w i ∈ neighbors r W a) (hs : hamming_close_skew_system r v w) :
          k + 1 ≤ d := by
        have h := extend_system ha hb hfar v w hm hs
        exact hBound (k+1) _ _ h.1 h.2
      have hd : 0 + 1 ≤ d := hplus 0 Fin.elim0 Fin.elim0 (fun i => i.elim0)
        ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
      obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      have hlink := ih (neighbors r W a) (lt_of_le_of_lt (Finset.filter_subset ..) (Finset.erase_ssubset ha)) d
        (fun k v w hm hs => Nat.le_of_succ_le_succ (hplus k v w hm hs))
      rw [split_vertex ha]
      refine (join_chain (d := d) ?_ ?_ hlink).trans hdel
      · exact fun F hF hvF => Finset.notMem_erase _ _ ((mem_induced.mp hF).1 hvF)
      · exact fun F hF hvF => Finset.notMem_erase _ _ (Finset.mem_filter.mp ((mem_induced.mp hF).1 hvF)).1
