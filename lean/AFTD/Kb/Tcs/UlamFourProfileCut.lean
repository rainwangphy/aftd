import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# ulam_four_profile_cut

Topic: combinatorics   Node: 8fb89e64bfb3

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/rotation-3959.md

A four-mark layout with nine ordinary letters has one of 715 gap profiles. The 360 tickets of UFourHall give distinct profiles, no two of which admit a transport with every gap displacement at least two in absolute value, at most one occupied cell of displacement +2 and at most one of displacement −2.
-/

set_option maxHeartbeats 1200000

namespace UFourHall
open Finset
noncomputable section

abbrev Gap := Fin 5
abbrev Profile := Sym Gap 9

/-- At most one of the three cells on the second upper diagonal is occupied. -/
def Sparse (w : Gap → Gap → ℕ) : Prop :=
  (w 0 2 = 0 ∨ w 1 3 = 0) ∧ (w 0 2 = 0 ∨ w 2 4 = 0) ∧ (w 1 3 = 0 ∨ w 2 4 = 0)

/-- Transport of nine ordinary letters between the five gaps on either side. -/
structure Valid (x y : Profile) (w : Gap → Gap → ℕ) : Prop where
  row : ∀ i, (∑ j, w i j) = x.val.count i
  col : ∀ j, (∑ i, w i j) = y.val.count j
  far : ∀ i j, i.val ≤ j.val + 1 → j.val ≤ i.val + 1 → w i j = 0
  up : Sparse w
  down : Sparse (fun i j => w j i)

def Pairing : Prop :=
  ∃ e : Equiv.Perm Profile, ∀ x, ∃ w, Valid x (e x) w

def Small (x : Profile) : Prop :=
  0 < x.val.count 2 ∧ x.val.count 0 + x.val.count 4 ≤ 4

variable {x y : Profile} {w : Gap → Gap → ℕ}

lemma Valid.swap (h : Valid x y w) : Valid y x (fun i j => w j i) :=
  ⟨h.col, h.row, fun i j a b => h.far j i b a, h.down, h.up⟩

-- With both central gaps occupied, using 1→3 would force both 2→0 and 4→2.
lemma Valid.block (h : Valid x y w) (hx : Small x) (hy : Small y) : w 1 3 = 0 := by
  by_contra ne
  have r := h.row 2
  have c := h.col 2
  have a : w 0 2 = 0 := h.up.1.resolve_right ne
  have b : w 2 4 = 0 := h.up.2.2.resolve_left ne
  have z : w 2 0 = 0 ∨ w 4 2 = 0 := h.down.2.1
  have px := hx.1
  have py := hy.1
  rw [Fin.sum_univ_five, h.far 2 1 (by decide) (by decide),
    h.far 2 2 (by decide) (by decide), h.far 2 3 (by decide) (by decide)] at r
  rw [Fin.sum_univ_five, h.far 1 2 (by decide) (by decide),
    h.far 2 2 (by decide) (by decide), h.far 3 2 (by decide) (by decide)] at c
  omega

lemma Valid.exclude (h : Valid x y w) (hx : Small x) (hy : Small y) : False := by
  have r1 := h.row 1
  have r2 := h.row 2
  have r3 := h.row 3
  have a : w 1 3 = 0 := h.block hx hy
  have b : w 3 1 = 0 := h.swap.block hy hx
  rw [Fin.sum_univ_five, h.far 1 1 (by decide) (by decide),
    h.far 1 2 (by decide) (by decide), a] at r1
  rw [Fin.sum_univ_five, h.far 2 1 (by decide) (by decide),
    h.far 2 2 (by decide) (by decide), h.far 2 3 (by decide) (by decide)] at r2
  rw [Fin.sum_univ_five, b, h.far 3 2 (by decide) (by decide),
    h.far 3 3 (by decide) (by decide)] at r3
  have cap (j : Gap) : w 1 j + w 2 j + w 3 j ≤ y.val.count j := by
    rw [← h.col, Fin.sum_univ_five]
    omega
  have total : (∑ i, x.val.count i) = 9 :=
    (Multiset.sum_count_eq_card (m := x.val) (fun _ _ => mem_univ _)).trans x.property
  rw [Fin.sum_univ_five] at total
  have xlim := hx.2
  have ylim := hy.2
  have left := cap 0
  have right := cap 4
  omega

-- For i letters at the ends, choose how many of them go on the left.
-- Reserve one letter in the center and distribute the remaining 8−i freely.
abbrev Ticket := Σ i : Fin 5, Fin (i.val+1) × Sym (Fin 3) (8-i.val)

def pack (t : Ticket) : Profile :=
  ⟨Multiset.replicate t.2.1.val 0 +
   Multiset.replicate (t.2.2.val.count 0) 1 +
   Multiset.replicate (t.2.2.val.count 1 + 1) 2 +
   Multiset.replicate (t.2.2.val.count 2) 3 +
   Multiset.replicate (t.1.val - t.2.1.val) 4, by
     have size : (∑ i, t.2.2.val.count i) = 8 - t.1.val :=
       (Multiset.sum_count_eq_card (m := t.2.2.val) (fun _ _ => mem_univ _)).trans t.2.2.property
     rw [Fin.sum_univ_three] at size
     simp only [Multiset.card_add, Multiset.card_replicate]
     omega⟩

lemma readout (t : Ticket) :
    (pack t).val.count 0 = t.2.1.val ∧
    (pack t).val.count 1 = t.2.2.val.count 0 ∧
    (pack t).val.count 2 = t.2.2.val.count 1 + 1 ∧
    (pack t).val.count 3 = t.2.2.val.count 2 ∧
    (pack t).val.count 4 = t.1.val - t.2.1.val := by
  simp +decide only [pack, Multiset.count_add, Multiset.count_replicate,
    add_zero, zero_add, if_true, if_false, and_self]

lemma ends (t : Ticket) : (pack t).val.count 0 + (pack t).val.count 4 = t.1.val := by
  rw [(readout t).1, (readout t).2.2.2.2]
  omega

lemma small (t : Ticket) : Small (pack t) := by
  unfold Small
  rw [(readout t).2.2.1, ends]
  omega

lemma unique : Function.Injective pack := by
  rintro ⟨i, p, v⟩ ⟨j, q, z⟩ eq
  have h : i = j := by
    apply Fin.ext
    exact (ends ⟨i,p,v⟩).symm.trans (by rw [eq, ends])
  subst j
  have letter (k : Gap) := congrArg (fun x : Profile => x.val.count k) eq
  have h0 := letter 0
  have h1 := letter 1
  have h2 := letter 2
  have h3 := letter 3
  rw [(readout _).1, (readout _).1] at h0
  rw [(readout _).2.1, (readout _).2.1] at h1
  rw [(readout _).2.2.1, (readout _).2.2.1] at h2
  rw [(readout _).2.2.2.1, (readout _).2.2.2.1] at h3
  have hp : p = q := Fin.ext h0
  have hv : v = z := by
    apply Sym.ext
    ext k
    fin_cases k
    · exact h1
    · exact Nat.add_right_cancel h2
    · exact h3
  rw [hp, hv]

lemma tickets : Fintype.card Ticket = 360 := by
  unfold Ticket
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Sym.card_sym_eq_choose, Fintype.card_fin]
  rw [Fin.sum_univ_five]
  decide

lemma profiles : Fintype.card Profile = 715 := by
  unfold Profile Gap
  rw [Sym.card_sym_eq_choose, Fintype.card_fin]
  decide

end
end UFourHall
open UFourHall

theorem ulam_four_profile_cut :
    Fintype.card Profile = 715 ∧ Fintype.card Ticket = 360 ∧
    Function.Injective pack ∧ ∀ p q : Ticket, ¬∃ w, Valid (pack p) (pack q) w := by
  refine ⟨profiles,tickets,UFourHall.unique,?_⟩
  rintro p q ⟨w,h⟩
  exact h.exclude (small p) (small q)
