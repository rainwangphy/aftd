import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetLocalDistinctFourthPower
import AFTD.Kb.GameTheoryEconomics.CondorcetRankSparseWindow
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# condorcet_distinct_local_gap

Topic: social_choice   Node: a00c1f23e60c

Provenance: helper lemma. OP-4157, IN-2563 local scoring approach, 2026-12-22. A fresh reduction using a uniform truncation radius and a high-girth common predecessor graph. Related lower bounds https://hexagonmath.org/pdf/2611.00898v1 and upper bound https://arxiv.org/abs/2506.22133 .

With positive b and all cutoffs at least 100000b, any finite-radius scoring rule satisfies the local gap inequality with 4731/10000 for every labelling with distinct tags through depth r+1.
-/

open Finset
set_option maxHeartbeats 2800000

theorem condorcet_distinct_local_gap
    {X : Type} [Fintype X] [DecidableEq X] {r N b : ℕ} (hN : 0 < N) (hb : 0 < b)
    (t : Fin N → ℕ) (ht : ∀ i, 100000*b ≤ t i)
    (f : (List (Fin 4) → Fin N) → ℕ)
    (loc : ∀ u v, (∀ p : List (Fin 4), p.length ≤ r → u p = v p) → f u = f v)
    (c : List (Fin 4) → X)
    (inj : ∀ p w : List (Fin 4), p.length ≤ r+1 → w.length ≤ r+1 → c p = c w → p = w) :
    ∃ j : ℕ, 9*b < j ∧ (∀ i, j ≤ t i) ∧
      10000 * (Finset.univ.filter (fun u : X → Fin N => f (fun p => u (c p)) < j)).card ≤
        4731 * Fintype.card (X → Fin N) + 10000 * (Finset.univ.filter (fun u : X → Fin N =>
          (Finset.univ.sup fun i : Fin 4 => f (fun p => u (c (i::p)))) + 9*b < j)).card := by
  classical
  have poly (a m n : ℕ) (hn : 0 < n) (h : a^4 ≤ m*n^3) :
      10000*a ≤ 4730*n + 10000*m := by
    have za : (0:ℤ) ≤ a := by positivity
    have zn : (0:ℤ) < n := by exact_mod_cast hn
    have zh : (a:ℤ)^4 ≤ m*(n:ℤ)^3 := by exact_mod_cast h
    have sq : (0:ℤ) ≤ (100*a - 63*n : ℤ)^2 *
        ((100*a : ℤ)^2 + 2*(100*a)*(63*n) + 3*(63*n)^2) := by positivity
    have ah : (0:ℤ) ≤ (a:ℤ)*n^3 := by positivity
    have nn : (0:ℤ) ≤ (n:ℤ)^4 := by positivity
    have z : 10000*(a:ℤ)*n^3 ≤ (4730*(n:ℤ)+10000*m)*n^3 := by
      linarith only [sq,zh,ah,nn]
    have res := le_of_mul_le_mul_right z (pow_pos zn 3)
    exact_mod_cast res
  let V := X → Fin N
  let M (u : V) := univ.sup fun i : Fin 4 => f (fun p => u (c (i::p)))
  let L (i : Fin 10000) := (10*i.val+1)*b
  let H (i : Fin 10000) := (10*i.val+10)*b-1
  have sep (i k : Fin 10000) (hik : i < k) : H i < L k := by
    have he : (10*i.val+10)*b < (10*k.val+1)*b :=
      Nat.mul_lt_mul_of_pos_right (by omega) hb
    unfold H L
    omega
  obtain ⟨i,thin⟩ := condorcet_rank_sparse_window M 10000 (by decide) L H sep
  let j := (10*i.val+10)*b
  have jl : 9*b < j := Nat.mul_lt_mul_of_pos_right (by omega) hb
  have ju (l : Fin N) : j ≤ t l := (Nat.mul_le_mul_right b (by omega : 10*i.val+10 ≤ 100000)).trans (ht l)
  refine ⟨j,jl,ju,?_⟩
  letI : Nonempty V := ⟨fun _ => ⟨0,hN⟩⟩
  let A := univ.filter (fun u : V => f (fun p => u (c p)) < j)
  let B := univ.filter (fun u : V => M u < j)
  let C := univ.filter (fun u : V => M u + 9*b < j)
  let E := univ.filter (fun u : V => L i ≤ M u ∧ M u ≤ H i)
  have count : B.card ≤ C.card + E.card := by
    refine (card_le_card ?_).trans (card_union_le C E)
    intro u hu
    have h : M u < j := (mem_filter.mp hu).2
    by_cases lo : M u + 9*b < j
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,lo⟩)
    apply mem_union_right
    have li : L i + 9*b = j := by unfold L j; ring
    have hi : H i = j-1 := rfl
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have p := poly A.card B.card (Fintype.card V) Fintype.card_pos
    (condorcet_local_distinct_fourth_power hN f loc c inj j)
  change 10000*E.card ≤ Fintype.card V at thin
  change 10000*A.card ≤ 4731*Fintype.card V + 10000*C.card
  omega
