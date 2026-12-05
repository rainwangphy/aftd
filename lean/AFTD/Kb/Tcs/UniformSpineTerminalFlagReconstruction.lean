import AFTD.Prelude
import AFTD.Kb.Tcs.SpineSymbolFromRecord
import AFTD.Kb.Tcs.TerminalBlockInventoryReconstruction
import AFTD.Kb.Tcs.EndpointPeelNoisyWordReconstruction
import AFTD.Kb.Tcs.TerminalBlockConvexParametrization
import AFTD.Kb.Tcs.SpineBlockWidthCriterion
import AFTD.Kb.Tcs.EndpointWordOrderSum

/-!
# uniform_spine_terminal_flag_reconstruction

Topic: graphs   Node: 55a5abe707e4

Provenance: original. Related work: arXiv:2612.02091v1, Corollary 4.6 and Theorem G.4. The former makes terminal hull sizes and masses observable; the latter treats asymmetry assumptions on a caterpillar core and explicitly excludes fully mirror-symmetric spines. The new theorem proves reconstruction from specified terminal-flag coordinates on all equal-group spines.

On a spine with n>0 hubs indexed by Fin n, let the terminal slots at every hub be the same arbitrary finite type T with decidable equality and at least two elements. Fix any first and last elements of T, which need not be distinct. Compare two arrays of nonnegative integer hub masses and terminal masses. Each permutation p of Fin n × T produces ONE length-n sequence of four-tuples, spine_terminal_observed h a first last p. At boundary i take the images under p of all slots in rows i through n−1. The entries give their inclusive interval width in hubs, their hull mass, their hull mass after erasing p(i,first), and, in the final row only, the mass at p(i,last) (zero in other rows). A hull with at least two terminals contains the selected terminals and their intervening hubs; a singleton contains its terminal alone. Assume that for every entire sequence r from Fin n to quadruples of naturals, the number of permutations p giving exactly r at all n boundaries simultaneously is identical for the two arrays. Then either at every hub i the hub counts match and some permutation of T depending on i matches the terminal counts, or the same assertion holds at every i against its reflected hub i.rev under one reversal of the full path.
-/

open Finset

theorem finite_observation_histogram_relabel {I V : Type*} [Fintype I] [DecidableEq V]
    (f g : I → V) (h : ∀ z, (univ.filter fun i => f i = z).card =
      (univ.filter fun i => g i = z).card) :
    ∃ e : Equiv.Perm I, ∀ i, g (e i) = f i := by
  classical
  have cards (z : V) : Fintype.card {i // f i = z} = Fintype.card {i // g i = z} := by
    simpa only [Fintype.card_subtype] using h z
  let E (z : V) := Fintype.equivOfCardEq (cards z)
  let e := (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv g))
  exact ⟨e,fun i => (E (f i) ⟨i,rfl⟩).property⟩

theorem terminal_symbol_relabel {I T A : Type*} [Fintype T] [Nonempty T] [DecidableEq A]
    (v w : I → T → A) (i j : I) (h : terminal_symbol_row v i = terminal_symbol_row w j) :
    ∃ e : Equiv.Perm T, ∀ k, w j (e k) = v i k := by
  apply finite_observation_histogram_relabel
  intro z
  have hh := congrFun h z
  simp only [terminal_symbol_row,Finset.sum_boole] at hh
  have hc : (Fintype.card T:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have := (div_left_inj' hc).mp hh
  exact_mod_cast this

theorem terminal_block_relabel_of_tests {n : ℕ} (hn : 0<n) {T A : Type*}
    [Fintype T] [DecidableEq T] [Nonempty T] [DecidableEq A]
    (v w : Fin n → T → A) (slot : Fin n → T)
    (hlaw : ∀ F, terminal_block_test_sum v slot F = terminal_block_test_sum w slot F) :
    (∀ i, ∃ e : Equiv.Perm T, ∀ j, w i (e j) = v i j) ∨
      (∀ i, ∃ e : Equiv.Perm T, ∀ j, w i.rev (e j) = v i j) := by
  classical
  let S : Finset A := univ.image (fun u : Fin n × T => v u.1 u.2) ∪
    univ.image (fun u : Fin n × T => w u.1 u.2)
  have hv (i j) : v i j ∈ S := mem_union_left _ (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)
  have hw (i j) : w i j ∈ S := mem_union_right _ (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)
  let v' (i j) : S := ⟨v i j,hv i j⟩
  let w' (i j) : S := ⟨w i j,hw i j⟩
  have h' (F : Fin n → S → ℝ) : terminal_block_test_sum v' slot F = terminal_block_test_sum w' slot F := by
    let G (i : Fin n) (x : A) := if hx : x ∈ S then F i ⟨x,hx⟩ else 0
    have hh := hlaw G
    unfold terminal_block_test_sum at hh ⊢
    simpa only [G,hv,hw,dif_pos, v',w'] using hh
  rcases terminal_block_inventory_reconstruction hn v' w' slot h' with H|H
  · left
    intro i
    obtain ⟨e,he⟩ := terminal_symbol_relabel v' w' _ _ (H i)
    exact ⟨e,fun k => congrArg Subtype.val (he k)⟩
  · right
    intro i
    obtain ⟨e,he⟩ := terminal_symbol_relabel v' w' _ _ (H i)
    exact ⟨e,fun k => congrArg Subtype.val (he k)⟩

theorem spine_record_test_sum {n : ℕ} {T : Type*} [Fintype T] [DecidableEq T] [Nontrivial T]
    (h : Fin n → ℕ) (a : Fin n → T → ℕ) (first last : T) (F : Fin n → ℕ × ℕ → ℝ) :
    terminal_block_test_sum (spine_inventory_symbol h a) (fun i => if i.val+1<n then first else last) F =
      ∑ p : Equiv.Perm (Fin n × T),
        (if ∀ i : Fin n, (spine_terminal_observed h a first last p i).1=n-i.val then
          ∏ i, F i (spine_read_symbol (spine_terminal_observed h a first last p) i) else 0) := by
  classical
  unfold terminal_block_test_sum
  rw [sum_filter]
  apply sum_congr rfl
  intro p _
  change (if terminal_block_convex p then _ else _) = _
  by_cases good : terminal_block_convex p
  · obtain ⟨e,he,s,rfl⟩ := (terminal_block_convex_parametrization p).mp good
    have hwidth := (spine_block_width_criterion _).mp good
    simp only [if_pos good,if_pos (show ∀ i, (spine_terminal_observed h a first last
      (terminal_block_permutation e s) i).1 = n-i.val from hwidth),terminal_block_draw]
    apply prod_congr rfl
    intro i _
    rw [spine_symbol_from_record _ _ _ _ _ _ he]
  · have hw : ¬∀ i, (spine_terminal_observed h a first last p i).1=n-i.val :=
      fun hh => good ((spine_block_width_criterion p).mpr hh)
    simp [good,hw]

open Finset in
theorem uniform_spine_terminal_flag_reconstruction {n : ℕ} (hn : 0<n) {T : Type*}
    [Fintype T] [DecidableEq T] [Nontrivial T] (first last : T)
    (h h' : Fin n → ℕ) (a b : Fin n → T → ℕ)
    (hlaw : ∀ r : Fin n → ℕ × ℕ × ℕ × ℕ,
      (univ.filter (fun p : Equiv.Perm (Fin n × T) => spine_terminal_observed h a first last p = r)).card =
      (univ.filter (fun p : Equiv.Perm (Fin n × T) => spine_terminal_observed h' b first last p = r)).card) :
    (∀ i, h i = h' i ∧ ∃ s : Equiv.Perm T, ∀ j, a i j = b i (s j)) ∨
      (∀ i, h i = h' i.rev ∧ ∃ s : Equiv.Perm T, ∀ j, a i j = b i.rev (s j)) := by
  classical
  let slot (i : Fin n) := if i.val+1<n then first else last
  obtain ⟨E,hE⟩ := finite_observation_histogram_relabel _ _ hlaw
  have equal (F : Fin n → ℕ × ℕ → ℝ) : terminal_block_test_sum (spine_inventory_symbol h a) slot F =
      terminal_block_test_sum (spine_inventory_symbol h' b) slot F := by
    unfold slot
    rw [spine_record_test_sum,spine_record_test_sum]
    let test (r : Fin n → ℕ × ℕ × ℕ × ℕ) : ℝ :=
      if ∀ i, (r i).1=n-i.val then ∏ i, F i (spine_read_symbol r i) else 0
    change ∑ p, test (spine_terminal_observed h a first last p) =
      ∑ p, test (spine_terminal_observed h' b first last p)
    calc _ = ∑ p, test (spine_terminal_observed h' b first last (E p)) :=
          sum_congr rfl fun p _ => congrArg test (hE p).symm
         _ = _ := Equiv.sum_comp E (fun p => test (spine_terminal_observed h' b first last p))
  have extract (i k : Fin n) (s : Equiv.Perm T)
      (H : ∀ j, spine_inventory_symbol h' b k (s j) = spine_inventory_symbol h a i j) :
      h i = h' k ∧ ∃ s : Equiv.Perm T, ∀ j, a i j = b k (s j) := by
    have hj (j : T) : a i j = b k (s j) := (congrArg Prod.snd (H j)).symm
    have Hsum : ∑ j, a i j = ∑ j, b k j := (sum_congr rfl (fun j _ => hj j)).trans (Equiv.sum_comp s (b k))
    have ht : h' k + ∑ j, b k j = h i + ∑ j, a i j := congrArg Prod.fst (H first)
    exact ⟨by omega,s,hj⟩
  rcases terminal_block_relabel_of_tests hn _ _ slot equal with H|H
  · left
    intro i
    obtain ⟨s,hs⟩ := H i
    exact extract i i s hs
  · right
    intro i
    obtain ⟨s,hs⟩ := H i
    exact extract i i.rev s hs
