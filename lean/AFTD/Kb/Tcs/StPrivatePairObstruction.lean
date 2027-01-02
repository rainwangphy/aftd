import AFTD.Prelude

/-!
# st_private_pair_obstruction

Topic: graphs   Node: 9a12adcad211

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. Experiments 103147 and 103148.

Let B be a set of natural numbers meeting each of the seven triples of positions 6i+2j+1 for 0 ≤ i < 7 and 0 ≤ j < 3. One of the eleven pairs in STPairs.pairs has both entries at distance one from B.
-/

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

namespace STPairs

-- Positions in the block are numbered 0 through 42. These are the actual
-- even positions, obtained by doubling each of the eleven leaf-index pairs.
def pairs : List (ℕ × ℕ) :=
  [(6,18), (24,36), (0,22), (2,26), (4,28), (8,30),
   (10,32), (12,34), (14,38), (16,40), (20,42)]

def Touched (B : Set ℕ) (i : ℕ) : Prop :=
  ∃ b ∈ B, b+1 = i ∨ i+1 = b

private def regular (i : Fin 7) (j : Fin 3) : ℕ := 6*i.val + 2*j.val + 1

private def picks (a b c d e f g : Fin 3) : List ℕ :=
  [regular 0 a, regular 1 b, regular 2 c, regular 3 d,
   regular 4 e, regular 5 f, regular 6 g]

private def near (L : List ℕ) (i : ℕ) : Bool :=
  L.any fun b => decide (b+1 = i ∨ i+1 = b)

-- It suffices to test the 3^7 ways to take one center per regular triple.
private lemma check_picks : ∀ a b c d e f g : Fin 3,
    (pairs.any fun p =>
      near (picks a b c d e f g) p.1 && near (picks a b c d e f g) p.2) = true := by
  decide +kernel

end STPairs

open STPairs

theorem st_private_pair_obstruction (B : Set ℕ)
    (hit : ∀ i : Fin 7, ∃ j : Fin 3, 6*i.val + 2*j.val + 1 ∈ B) :
    ∃ p ∈ STPairs.pairs, Touched B p.1 ∧ Touched B p.2 := by
  choose z hz using hit
  let L := picks (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6)
  have inside (b : ℕ) (hb : b ∈ L) : b ∈ B := by
    simp only [L, picks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hz 0
    · exact hz 1
    · exact hz 2
    · exact hz 3
    · exact hz 4
    · exact hz 5
    · exact hz 6
  have lift (i : ℕ) (h : near L i = true) : Touched B i := by
    simp only [near, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨b,hb,edge⟩ := h
    exact ⟨b,inside b hb,edge⟩
  have witness := check_picks (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6)
  simp only [List.any_eq_true, Bool.and_eq_true] at witness
  obtain ⟨p,hp,hl,hr⟩ := witness
  exact ⟨p,hp,lift _ hl,lift _ hr⟩
