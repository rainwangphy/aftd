import AFTD.Prelude

/-!
# st_spin_pack

Topic: graphs   Node: c94b746d02f7

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. Use the parity principle in https://www.sciencedirect.com/science/article/pii/S009589561930125X and the rotation argument of arXiv:2406.07942, Lemma 2.4.

For a relation R on a finite type and a set S containing distinct x,y, collect all simple R-chains ending at x and visiting S. Each chain has a second vertex and starts away from x. Prepending a vertex outside S is allowed exactly when it is fresh and relates to the old head.
-/

namespace STSpin
variable {V : Type*}

def Path (R : V → V → Prop) (S : Set V) (x : V) (l : List V) : Prop :=
  l.Nodup ∧ l.IsChain R ∧ l.getLast? = some x ∧ ∀ v ∈ S, v ∈ l

private lemma first_step {R : V → V → Prop} {S : Set V} {x y : V}
    (xy : x ≠ y) (hx : x ∈ S) (hy : y ∈ S) {l : List V} (p : Path R S x l) :
    2 ≤ l.length ∧ l.headD x ≠ x ∧ ∃ v, l[1]? = some v ∧ R (l.headD x) v := by
  obtain ⟨nd,ch,last,cover⟩ := p
  cases l with
  | nil => simp at last
  | cons a l =>
    cases l with
    | nil =>
      have xa : x = a := by simpa using cover x hx
      have ya : y = a := by simpa using cover y hy
      exact (xy (xa.trans ya.symm)).elim
    | cons b l =>
      rw [List.getLast?_cons_cons] at last
      have mem : x ∈ b :: l := List.mem_of_mem_getLast? last
      have ne : a ≠ x := fun e => (List.nodup_cons.mp nd).1 (e.symm ▸ mem)
      exact ⟨by simp only [List.length_cons]; omega, ne, b, rfl,
        (List.isChain_cons_cons.mp ch).1⟩

private lemma prepend_iff {R : V → V → Prop} {S : Set V} {x : V}
    (hx : x ∈ S) (l : List V) (v : V) :
    Path R S x (v :: l) ∧ v ∉ S ↔
      Path R S x l ∧ v ∉ l ∧ v ∉ S ∧ R v (l.headD x) := by
  constructor
  · rintro ⟨⟨nd,ch,last,cover⟩,hv⟩
    have tail : ∀ u ∈ S, u ∈ l := by
      intro u hu
      exact (List.mem_cons.mp (cover u hu)).resolve_left (fun e => hv (e ▸ hu))
    cases l with
    | nil =>
      have := tail x hx
      simp at this
    | cons a l =>
      rw [List.getLast?_cons_cons] at last
      obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
      obtain ⟨edge,ch'⟩ := List.isChain_cons_cons.mp ch
      exact ⟨⟨nd',ch',last,tail⟩,fresh,hv,edge⟩
  · rintro ⟨⟨nd,ch,last,cover⟩,fresh,hv,edge⟩
    cases l with
    | nil => simp at last
    | cons a l =>
      exact ⟨⟨List.nodup_cons.mpr ⟨fresh,nd⟩, List.isChain_cons_cons.mpr ⟨edge,ch⟩,
        by rw [List.getLast?_cons_cons]; exact last,
        fun u hu => List.mem_cons.mpr (Or.inr (cover u hu))⟩,hv⟩

end STSpin

open STSpin

theorem st_spin_pack {V : Type*} [Finite V] (R : V → V → Prop) (S : Set V)
    (x y : V) (xy : x ≠ y) (hx : x ∈ S) (hy : y ∈ S) :
    ∃ F : Finset (List V), (∀ l, l ∈ F ↔ STSpin.Path R S x l) ∧
      (∀ l ∈ F, 2 ≤ l.length ∧ l.headD x ≠ x ∧ ∃ v, l[1]? = some v ∧ R (l.headD x) v) ∧
      (∀ l v, v :: l ∈ F ∧ v ∉ S ↔ l ∈ F ∧ v ∉ l ∧ v ∉ S ∧ R v (l.headD x)) := by
  classical
  letI := Fintype.ofFinite V
  have fin : {l : List V | STSpin.Path R S x l}.Finite := by
    refine (List.finite_length_le V (Fintype.card V)).subset ?_
    intro l hl
    exact (show STSpin.Path R S x l from hl).1.length_le_card
  have mem (l : List V) : l ∈ fin.toFinset ↔ STSpin.Path R S x l := fin.mem_toFinset
  refine ⟨fin.toFinset,mem,fun l hl => first_step xy hx hy ((mem l).mp hl),?_⟩
  intro l v
  rw [mem,mem]
  exact prepend_iff hx l v
