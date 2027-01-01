import AFTD.Prelude
import AFTD.Kb.Tcs.TwoBlockGraph
import AFTD.Kb.Tcs.BookGraph
import AFTD.Kb.Tcs.SimpleGraphRamseyNumber
import AFTD.Kb.Tcs.SimpleGraphRamseyProperty
import AFTD.Kb.Tcs.SimpleGraphRamseyPropertyMono

/-!
# two_block_graph_ramsey_lower_bound

Topic: combinatorics   Node: 4c7bcaeee300

Provenance: helper lemma. arXiv:2612.48612 Section 4.3

For integers 1 ≤ a ≤ b with m = a + b, symmetric set A ⊆ ZMod m \ {0}, and set B ⊆ ZMod m of cardinality a, if the two-block graph on ZMod m ⊕ ZMod m contains neither a red book B_a nor a blue book B_b (in its complement), then the book Ramsey number R(B_a, B_b) is at least 2(a + b) + 1.
-/

open scoped Classical

theorem two_block_graph_ramsey_lower_bound_clique_copy {V U : Type*} [Fintype U] (F : SimpleGraph U)
    (G : SimpleGraph V) (K : Finset V) (size : Fintype.card U ≤ K.card) (cl : G.IsClique (K : Set V)) :
    F.IsContained G := by
  classical
  obtain ⟨f⟩ : Nonempty (U ↪ ↥K) := Function.Embedding.nonempty_of_card_le (by simpa using size)
  let e := f.trans (Function.Embedding.subtype _)
  refine ⟨⟨⟨e, ?_⟩, e.injective⟩⟩
  intro i j h
  exact cl (f i).property (f j).property (fun he => h.ne (e.injective he))

def two_block_graph_ramsey_lower_bound_clique_in {V : Type*} (G : SimpleGraph V) (a : ℕ) (S : Finset V) : Prop :=
  ∃ K ⊆ S, a ≤ K.card ∧ G.IsClique (K : Set V)

theorem two_block_graph_ramsey_lower_bound_clique_enlarge {V : Type*} [DecidableEq V] (G : SimpleGraph V) (a : ℕ)
    {R S : Finset V} (x : V) (xs : x ∈ S) (sub : R ⊆ S.erase x) (ed : ∀ v ∈ R, G.Adj x v) :
    two_block_graph_ramsey_lower_bound_clique_in G a R → two_block_graph_ramsey_lower_bound_clique_in G (a + 1) S := by
  rintro ⟨K, hK, hc, cl⟩
  have xK : x ∉ K := fun h => (Finset.mem_erase.mp (sub (hK h))).1 rfl
  refine ⟨insert x K, Finset.insert_subset xs (hK.trans (sub.trans (Finset.erase_subset ..))), ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem xK]; omega
  · rw [Finset.coe_insert]; exact cl.insert fun v hv _ => ed v (hK hv)

theorem two_block_graph_ramsey_lower_bound_finite_ramsey {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (a b : ℕ) : ∀ S : Finset V, 2^(a+b) ≤ S.card →
    two_block_graph_ramsey_lower_bound_clique_in G a S ∨ two_block_graph_ramsey_lower_bound_clique_in Gᶜ b S := by
  classical
  have mono (K : SimpleGraph V) (j : ℕ) {R S : Finset V} (sub : R ⊆ S) :
      two_block_graph_ramsey_lower_bound_clique_in K j R → two_block_graph_ramsey_lower_bound_clique_in K j S :=
    fun ⟨X, hX, sz, cl⟩ => ⟨X, hX.trans sub, sz, cl⟩
  induction a generalizing b with
  | zero => exact fun S _ => Or.inl ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  | succ a ia =>
    induction b with
    | zero => exact fun S _ => Or.inr ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    | succ b ib =>
      intro S hS
      let c := 2^(a+b+1)
      have size : 2*c ≤ S.card := by
        dsimp [c]; have eq : a+1+(b+1)=(a+b+1)+1 := by omega
        rw [eq, pow_succ, Nat.mul_comm] at hS; exact hS
      have pos : 0 < 2 * c := by dsimp [c]; positivity
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
      let D := S.erase x
      let R := D.filter (G.Adj x)
      let B := D.filter (fun v => ¬G.Adj x v)
      have parts : R.card + B.card = S.card - 1 := by
        rw [show R.card + B.card = D.card from Finset.card_filter_add_card_filter_not (s:=D) (p:=G.Adj x), Finset.card_erase_of_mem hx]
      by_cases red : c ≤ R.card
      · rcases ia (b+1) R (by simpa [c, Nat.add_assoc] using red) with h|h
        · exact Or.inl (two_block_graph_ramsey_lower_bound_clique_enlarge G a x hx (Finset.filter_subset ..)
            (fun _ hv => (Finset.mem_filter.mp hv).2) h)
        · exact Or.inr (mono _ _ ((Finset.filter_subset ..).trans (Finset.erase_subset ..)) h)
      · have blue : 2^(a+1+b) ≤ B.card := by
          rw [show a+1+b=a+b+1 by omega]; change c ≤ B.card; omega
        rcases ib B blue with h|h
        · exact Or.inl (mono _ _ ((Finset.filter_subset ..).trans (Finset.erase_subset ..)) h)
        · exact Or.inr (two_block_graph_ramsey_lower_bound_clique_enlarge Gᶜ b x hx (Finset.filter_subset ..) (by
            intro v hv; obtain ⟨vd,neg⟩ := Finset.mem_filter.mp hv
            exact ⟨(Finset.mem_erase.mp vd).1.symm, neg⟩) h)

theorem two_block_graph_ramsey_lower_bound_ramsey_property_nonempty {U W : Type*} [Fintype U] [Fintype W]
    (F : SimpleGraph U) (H : SimpleGraph W) :
    {N : ℕ | 0 < N ∧ simple_graph_ramsey_property F H N}.Nonempty := by
  classical
  let u := Fintype.card U
  let w := Fintype.card W
  let N := 2^(u + w)
  refine ⟨N, by dsimp [N]; positivity, ?_⟩
  intro G
  rcases two_block_graph_ramsey_lower_bound_finite_ramsey G u w Finset.univ (by simp [N]) with ⟨K, _, sz, cl⟩ | ⟨K, _, sz, cl⟩
  · exact Or.inl (two_block_graph_ramsey_lower_bound_clique_copy F G K sz cl)
  · exact Or.inr (two_block_graph_ramsey_lower_bound_clique_copy H Gᶜ K sz cl)

lemma two_block_graph_ramsey_lower_bound_isContained_comap_iff {V W α : Type*} (e : V ≃ W) (G : SimpleGraph W) (H : SimpleGraph α) :
    H.IsContained (G.comap e) ↔ H.IsContained G := by
  constructor
  · rintro ⟨⟨f, hf_inj⟩⟩
    refine ⟨⟨⟨e ∘ f, ?_⟩, ?_⟩⟩
    · intro u v huv
      exact f.map_rel' huv
    · exact e.injective.comp hf_inj
  · rintro ⟨⟨f, hf_inj⟩⟩
    refine ⟨⟨⟨e.symm ∘ f, ?_⟩, ?_⟩⟩
    · intro u v huv
      simp only [Function.comp_apply, SimpleGraph.comap_adj, Equiv.apply_symm_apply]
      exact f.map_rel' huv
    · exact e.symm.injective.comp hf_inj

lemma two_block_graph_ramsey_lower_bound_comap_compl {V W : Type*} (e : V ≃ W) (G : SimpleGraph W) :
    (G.comap e)ᶜ = (Gᶜ).comap e := by
  ext u v
  simp [SimpleGraph.comap_adj, SimpleGraph.compl_adj, e.injective.eq_iff]

/-- Two-block avoidance graph on 2(a+b) vertices implies R(B_a, B_b) ≥ 2(a+b)+1. -/
theorem two_block_graph_ramsey_lower_bound
    (a b : ℕ) [NeZero a] (hab : a ≤ b)
    (A : Finset (ZMod (a + b))) (hA_zero : (0 : ZMod (a + b)) ∉ A)
    (hA_symm : ∀ x, x ∈ A ↔ -x ∈ A)
    (B : Finset (ZMod (a + b))) (hB : B.card = a)
    (h_avoid : ¬ (book_graph a).IsContained (two_block_graph (a + b) A B hA_symm) ∧
               ¬ (book_graph b).IsContained (two_block_graph (a + b) A B hA_symm)ᶜ) :
    2 * (a + b) + 1 ≤ simple_graph_ramsey_number (book_graph a) (book_graph b) := by
  have hcard : Fintype.card (ZMod (a + b) ⊕ ZMod (a + b)) = 2 * (a + b) := by
    simp [Fintype.card_sum, ZMod.card]
    ring
  let e : Fin (2 * (a + b)) ≃ ZMod (a + b) ⊕ ZMod (a + b) := (Fintype.equivFinOfCardEq hcard).symm
  let G0 := two_block_graph (a + b) A B hA_symm
  let G := G0.comap e
  have hnot_prop : ¬ simple_graph_ramsey_property (book_graph a) (book_graph b) (2 * (a + b)) := by
    intro hprop
    rcases hprop G with h1 | h2
    · have h1' : (book_graph a).IsContained G0 :=
        (two_block_graph_ramsey_lower_bound_isContained_comap_iff e G0 (book_graph a)).mp h1
      exact h_avoid.1 h1'
    · rw [two_block_graph_ramsey_lower_bound_comap_compl] at h2
      have h2' : (book_graph b).IsContained (G0ᶜ) :=
        (two_block_graph_ramsey_lower_bound_isContained_comap_iff e (G0ᶜ) (book_graph b)).mp h2
      exact h_avoid.2 h2'
  unfold simple_graph_ramsey_number
  let S := {N | 0 < N ∧ simple_graph_ramsey_property (book_graph a) (book_graph b) N}
  have hS_nonempty : S.Nonempty :=
    two_block_graph_ramsey_lower_bound_ramsey_property_nonempty (book_graph a) (book_graph b)
  have hS_mem : sInf S ∈ S := Nat.sInf_mem hS_nonempty
  rcases hS_mem with ⟨-, hprop_sInf⟩
  by_contra! hlt
  have hle : sInf S ≤ 2 * (a + b) := Nat.le_of_lt_succ hlt
  have hprop_2ab : simple_graph_ramsey_property (book_graph a) (book_graph b) (2 * (a + b)) :=
    simple_graph_ramsey_property_mono (book_graph a) (book_graph b) hle hprop_sInf
  exact hnot_prop hprop_2ab
