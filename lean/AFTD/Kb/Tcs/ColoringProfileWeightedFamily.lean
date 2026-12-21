import AFTD.Prelude

/-!
# coloring_profile_weighted_family

Topic: information   Node: f2df3041d45f

Provenance: helper lemma. Disjoint signatures and the independence polynomial toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

For any finite set L of letters in Fin q with symmetric neighborhoods N and real weights p, there exists a family of real functions V indexed by symbol sets, identically one at the empty set, satisfying V(T ∪ {x},s) = V(T,s) − s p(x) V(T outside N(x),s) whenever T ⊆ L and x ∈ L outside T.
-/

open Finset in
theorem coloring_profile_weighted_family {q : ℕ}
    (L : Finset (Fin q)) (N : Fin q → Finset (Fin q)) (p : Fin q → ℝ)
    (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) :
    ∃ V : Finset (Fin q) → ℝ → ℝ, (∀ s, V ∅ s = 1) ∧
      ∀ T ⊆ L, ∀ x ∈ L, x ∉ T → ∀ s : ℝ,
        V (insert x T) s = V T s - s * p x * V (T \ N x) s := by
  induction L using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => 1,fun _ => rfl,?_⟩
    simp
  | @insert y L hy ih =>
    obtain ⟨U,hu,hr⟩ := ih
    let V (T : Finset (Fin q)) (s : ℝ) := if y ∈ T then
        U (T.erase y) s - s*p y*U (T.erase y \ N y) s else U T s
    have hv (A : Finset (Fin q)) (ha : y ∉ A) (s : ℝ) :
        V (insert y A) s = U A s - s*p y*U (A \ N y) s := by simp [V,ha]
    have hno (A : Finset (Fin q)) (ha : y ∉ A) (s : ℝ) : V A s = U A s := if_neg ha
    refine ⟨V,fun s => by simp [V,hu],?_⟩
    intro T ht x hx hn s
    rcases mem_insert.mp hx with rfl|hx
    · rw [hv T hn,hno T hn,hno _ (fun h => hn (mem_sdiff.mp h).1)]
    have hxy : x ≠ y := by rintro rfl; contradiction
    by_cases hyT : y ∈ T
    · let A := T.erase y
      have hA : A ⊆ L := fun z hz => (mem_insert.mp (ht (mem_of_mem_erase hz))).resolve_left
        (mem_erase.mp hz).1
      have hyA : y ∉ A := notMem_erase _ _
      have hxA : x ∉ A := fun h => hn (mem_of_mem_erase h)
      have he : T = insert y A := (insert_erase hyT).symm
      rw [he,insert_comm x y,hv _ (by simp [Ne.symm hxy,hyA]),hv _ hyA,hr A hA x hx hxA]
      by_cases hxy' : x ∈ N y
      · have h1 : insert x A \ N y = A \ N y := by ext; simp; grind
        have hyx := (hs _ _).mp hxy'
        have h2 : insert y A \ N x = A \ N x := by ext; simp; grind
        rw [h1,h2,hno _ (fun h => hyA (mem_sdiff.mp h).1)]
        ring
      · have h1 : insert x A \ N y = insert x (A \ N y) := by ext; simp; grind
        have hyx : y ∉ N x := mt (hs _ _).mpr hxy'
        have h2 : insert y A \ N x = insert y (A \ N x) := by ext; simp; grind
        have h3 : (A \ N x) \ N y = (A \ N y) \ N x := by ext; simp; tauto
        rw [h1,h2,hv _ (fun h => hyA (mem_sdiff.mp h).1),h3,
          hr _ (sdiff_subset.trans hA) x hx (fun h => hxA (mem_sdiff.mp h).1)]
        ring
    have hT : T ⊆ L := fun z hz => (mem_insert.mp (ht hz)).resolve_left (by rintro rfl; contradiction)
    rw [hno _ (by simp [hyT,Ne.symm hxy]),hno T hyT,hno _ (fun h => hyT (mem_sdiff.mp h).1),
      hr T hT x hx hn]
