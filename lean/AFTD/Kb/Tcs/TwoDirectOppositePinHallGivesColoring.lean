import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneSharpEdgeBoundAtMostOneEdgeBetweenNoncubicVertices
import AFTD.Kb.Tcs.TwoImmuneBipartiteCubicSideSharpEdgeBound
import AFTD.Kb.Tcs.F

/-!
# two_direct_opposite_pin_hall_gives_coloring

Topic: graphs   Node: cd97e0d50a1b

Provenance: helper lemma.

Disjoint leaf reservations with the usual two-pin quotas yield a valid coloring with the first direct edge crossing.
-/

open Finset
open scoped Classical
noncomputable section
namespace CriticalWing2092
variable {H L : Type} [DecidableEq H] [DecidableEq L]
theorem signal_majority {J : Type} [DecidableEq J] (C : Finset H) (a b : H) (ab : a ≠ b)
    (signals : H → Finset J) (red : Set H → H → Set J)
    (mono : ∀ R R' : Set H, R ⊆ R' → ∀ i, red R i ⊆ red R' i)
    (size : ∀ i ∈ C, (signals i).card ≤ if i=a ∨ i=b then 2 else 5) :
    ∃ R : Set H, a ∈ R ∧ b ∉ R ∧ ∀ i ∈ C,
      ((signals i).filter (fun j => ¬(j ∈ red R i ↔ i ∈ R))).card ≤ 2 := by
  classical
  let yes (R : Set H) i := 3 ≤ ((signals i).filter (fun j => j ∈ red R i)).card
  let F : Set H →o Set H := {
    toFun := fun R => {i | i=a ∨ (i≠b ∧ yes R i)}
    monotone' := by
      intro R R' sub i h
      rcases h with e|⟨ne,k⟩
      · exact Or.inl e
      · refine Or.inr ⟨ne,k.trans (Finset.card_le_card ?_)⟩
        intro j hj
        obtain ⟨js,jr⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨js,mono R R' sub i jr⟩ }
  let R := F.lfp
  have fx (i : H) : i ∈ R ↔ i=a ∨ (i≠b ∧ yes R i) := by
    change i ∈ R ↔ i ∈ F R
    rw [show F R=R from F.map_lfp]
  refine ⟨R,(fx a).mpr (Or.inl rfl),fun br => ?_,?_⟩
  · rcases (fx b).mp br with eq|⟨ne,_⟩; exact ab eq.symm; exact ne rfl
  · intro i ic
    have sz := size i ic
    by_cases pin : i=a ∨ i=b
    · exact (Finset.card_filter_le _ _).trans (by simpa [pin] using sz)
    simp only [pin,if_false] at sz
    by_cases ir : i ∈ R
    · have v := (((fx i).mp ir).resolve_left (fun ia => pin (Or.inl ia))).2
      change 3 ≤ ((signals i).filter (fun j => j ∈ red R i)).card at v
      have parts := Finset.card_filter_add_card_filter_not (s := signals i) (p := fun j => j ∈ red R i)
      simp only [ir,iff_true]
      omega
    · have v : ¬yes R i := fun y => ir ((fx i).mpr (Or.inr ⟨fun h => pin (Or.inr h),y⟩))
      change ¬3 ≤ ((signals i).filter (fun j => j ∈ red R i)).card at v
      simpa [ir] using (show ((signals i).filter (fun j => j ∈ red R i)).card ≤ 2 by omega)

def ends (a b i : H) : ℕ := if i=a ∨ i=b then 1 else 0

def quota (N : H → Finset L) (a b c d i : H) : ℕ :=
  (N i).card + ends a b i + ends c d i - (if i=a ∨ i=b then 2 else 5)

theorem free_hall_cut (C : Finset H) (N : H → Finset L) (a b c d : H)
    (ab : a ≠ b) (cd : c ≠ d)
    (hall : ∀ S ⊆ C, (∑ i ∈ S,quota N a b c d i) ≤ (S.biUnion N).card) :
    ∃ (R : Set H) (B : Set L), a ∈ R ∧ b ∉ R ∧ ∀ i ∈ C,
      ImmuneOne2092.errors N R B i + ImmuneOne2092.penalty R a b i + ImmuneOne2092.penalty R c d i ≤ 2 := by
  classical
  obtain ⟨P,own,dis⟩ := ImmuneReserve2092.reserve C N (quota N a b c d) hall
  let Q i := N i \ P i
  let B (R : Set H) : Set L := {l | ∃ j ∈ C, j ∈ R ∧ l ∈ P j}
  let bits (i : H) : Finset Bool :=
    (if i=a ∨ i=b then {false} else ∅) ∪ (if i=c ∨ i=d then {true} else ∅)
  let signals i := (Q i).disjSum (bits i)
  let other (i : H) (j : Bool) := if j then (if i=c then d else c) else (if i=a then b else a)
  let red (R : Set H) (i : H) : Set (L ⊕ Bool) := {s | match s with
    | Sum.inl l => l ∈ B R
    | Sum.inr j => other i j ∈ R}
  have cardBits (i : H) : (bits i).card = ends a b i + ends c d i := by
    by_cases p : i=a ∨ i=b <;> by_cases t : i=c ∨ i=d <;> simp [bits,ends,p,t]
  have mono (R R' : Set H) (sub : R ⊆ R') (i : H) : red R i ⊆ red R' i := by
    intro s h
    cases s with
    | inl l =>
      obtain ⟨j,jc,jr,lp⟩ := h
      exact ⟨j,jc,sub jr,lp⟩
    | inr j => exact sub h
  have sz (i : H) (ic : i ∈ C) : (signals i).card ≤ if i=a ∨ i=b then 2 else 5 := by
    have num := (own i ic).2
    have sum := Finset.card_sdiff_add_card_eq_card (own i ic).1
    change (Q i).card + _ = _ at sum
    simp only [signals,Finset.card_disjSum,cardBits]
    unfold quota at num
    omega
  obtain ⟨R,ar,br,cap⟩ := signal_majority C a b ab signals red mono sz
  refine ⟨R,B R,ar,br,?_⟩
  intro i ic
  have same {l : L} (lp : l ∈ P i) : l ∈ B R ↔ i ∈ R := by
    constructor
    · rintro ⟨j,jc,jr,lj⟩
      by_contra h
      exact Finset.disjoint_left.mp (dis i ic j jc (fun eq => h (eq ▸ jr))) lp lj
    · exact fun ir => ⟨i,ic,ir,lp⟩
  let bad (s : L ⊕ Bool) := ¬(s ∈ red R i ↔ i ∈ R)
  have Lbound : ImmuneOne2092.errors N R (B R) i ≤ ((Q i).filter (fun l => bad (Sum.inl l))).card := by
    apply Finset.card_le_card
    intro l hl
    simp only [Finset.mem_filter] at hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hl.1,fun lp => hl.2 (same lp)⟩,hl.2⟩
  have bitsum : ((bits i).filter (fun k => bad (Sum.inr k))).card =
      ImmuneOne2092.penalty R a b i + ImmuneOne2092.penalty R c d i := by
    have one (x y : H) : (if (i=x ∨ i=y) ∧ ¬((if i=x then y else x) ∈ R ↔ i ∈ R) then 1 else 0 : ℕ) =
        ImmuneOne2092.penalty R x y i := by
      by_cases ix : i=x <;> by_cases iy : i=y <;> simp_all [ImmuneOne2092.penalty,iff_comm]
    have count (s : Finset Bool) (p : Bool → Prop) [DecidablePred p] :
        (s.filter p).card = (if false ∈ s ∧ p false then 1 else 0) + (if true ∈ s ∧ p true then 1 else 0) := by
      have eq : s.filter p = (if false ∈ s ∧ p false then {false} else ∅) ∪
          (if true ∈ s ∧ p true then {true} else ∅) := by
        ext x; cases x <;> split_ifs <;> simp_all
      rw [eq]; split_ifs <;> decide
    rw [count]
    have ff : false ∈ bits i ↔ i=a ∨ i=b := by
      by_cases p : i=a ∨ i=b <;> by_cases t : i=c ∨ i=d <;> simp [bits,p,t]
    have tt : true ∈ bits i ↔ i=c ∨ i=d := by
      by_cases p : i=a ∨ i=b <;> by_cases t : i=c ∨ i=d <;> simp [bits,p,t]
    simp only [ff,tt]
    exact congrArg₂ (· + ·) (one a b) (one c d)
  have h := cap i ic
  change ((signals i).filter bad).card ≤ 2 at h
  have split : (signals i).filter bad = ((Q i).filter (fun l => bad (.inl l))).disjSum
        ((bits i).filter (fun k => bad (.inr k))) := by
    ext s; cases s <;> simp [signals]
  rw [split,Finset.card_disjSum,bitsum] at h
  omega
end CriticalWing2092
end

open scoped Classical in
theorem two_direct_opposite_pin_hall_gives_coloring {H L : Type} [DecidableEq H] [DecidableEq L] (C : Finset H) (N : H → Finset L) (a b c d : H) (ac : a ∈ C) (bc : b ∈ C) (cc : c ∈ C) (dc : d ∈ C) (ab : a ≠ b) (cd : c ≠ d) (hall : ∀ S ⊆ C, (∑ i ∈ S, ((N i).card + (if i = a ∨ i = b then 1 else 0) + (if i = c ∨ i = d then 1 else 0) - (if i = a ∨ i = b then 2 else 5))) ≤ (S.biUnion N).card) : ∃ (R : Set H) (B : Set L), a ∈ R ∧ b ∉ R ∧ ∀ i ∈ C, ImmuneOne2092.errors N R B i + ImmuneOne2092.penalty R a b i + ImmuneOne2092.penalty R c d i ≤ 2 := by
  exact CriticalWing2092.free_hall_cut C N a b c d ab cd hall
