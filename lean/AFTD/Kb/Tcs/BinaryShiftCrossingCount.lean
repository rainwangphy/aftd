import AFTD.Prelude
import AFTD.Kb.Tcs.BinaryShiftGraphBounds

/-!
# binary_shift_crossing_count

Topic: graphs   Node: 99806872a9ec

Provenance: helper lemma. OP-4818, Conjecture 1.2 and Problem 3.1 of arXiv:2612.48394, https://arxiv.org/pdf/2612.48394#page=4. Theorem 2.1 establishes the bound for paths on eight vertices. The proposed bound for all larger orders is a conjecture. Refined routing estimate for the path-isolation problem. General forwarding-index background at https://fanchung.ucsd.edu/mypaps/fanpap/78index.pdf.

Let A and B be disjoint anticomplete sets of length d binary words, both disjoint from D. Each forward shift from outside D into D lands in P or starts in Q. Twice the product of the sizes of A and B is at most (d minus one, truncated at zero) times 2 to the d times the sum of the sizes of P, Q and the complement of the union of A, B and D.
-/

namespace BinaryShift

variable {d : ℕ}
set_option maxHeartbeats 1000000

/-- For a step numbered i+1, the offset chooses its source (0) or target (1). -/
def routePairs (offset : ℕ) (T : Finset (Word d)) : Finset (Word d × Word d) :=
  (Finset.range (d-1) ×ˢ ((Finset.univ : Finset (Word d)) ×ˢ T)).image fun t =>
    (mix t.2.1 t.2.2 (d-(t.1+offset)),mix t.2.2 t.2.1 (d-(t.1+offset)))

theorem routePairs_card (offset : ℕ) (T : Finset (Word d)) :
    (routePairs offset T).card ≤ (d-1) * 2^d * T.card := by
  unfold routePairs
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product,Finset.card_product,Finset.card_range,Finset.card_univ,
    card_word,Nat.mul_assoc]

theorem routePairs_hit (offset : ℕ) (T : Finset (Word d)) {x y : Word d}
    (i : ℕ) (hi : i < d-1) (ht : i+offset ≤ d) (hit : mix x y (i+offset) ∈ T) :
    (x,y) ∈ routePairs offset T := by
  refine Finset.mem_image.mpr ⟨(i,mix y x (i+offset),mix x y (i+offset)),?_,?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi,
      Finset.mem_product.mpr ⟨Finset.mem_univ _,hit⟩⟩
  change (mix (mix y x (i+offset)) (mix x y (i+offset)) (d-(i+offset)),
    mix (mix x y (i+offset)) (mix y x (i+offset)) (d-(i+offset))) = (x,y)
  rw [recover x y ht,recover y x ht]

theorem route_entry {D : Finset (Word d)} {x y : Word d} (hx : x ∉ D)
    {r : ℕ} (hit : mix x y r ∈ D) :
    ∃ i, i < r ∧ mix x y i ∉ D ∧ mix x y (i+1) ∈ D := by
  induction r with
  | zero =>
    rw [mix_zero] at hit
    exact (hx hit).elim
  | succ r ih =>
    by_cases h : mix x y r ∈ D
    · obtain ⟨i,hi,out,inside⟩ := ih h
      exact ⟨i,by omega,out,inside⟩
    exact ⟨r,by omega,h,hit⟩

theorem cross_count (d : ℕ) (A B D P Q : Finset (Word d)) (hd : Disjoint A B)
    (he : ∀ x∈A, ∀ y∈B, ¬(graph d).Adj x y)
    (ha : Disjoint A D) (hb : Disjoint B D)
    (bd : ∀ x, x∉D → ∀ b, step x b ∈ D → step x b ∈ P ∨ x ∈ Q) :
    2 * (A.card * B.card) ≤
      (d-1) * 2^d * ((2^d - (A.card + B.card + D.card)) + (P.card + Q.card)) := by
  let R := Finset.univ \ (A ∪ B ∪ D)
  let routes := routePairs 1 R ∪ (routePairs 1 P ∪ routePairs 0 Q)
  have cover (X Y : Finset (Word d)) (eq : X ∪ Y = A ∪ B)
      (dis : Disjoint X Y) (sep : ∀ x∈X, ∀ y∈Y, ¬(graph d).Adj x y)
      (clear : Disjoint X D) : X ×ˢ Y ⊆ routes := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
    obtain ⟨r,lo,hi,out⟩ := crossing (x:=x) (y:=y) dis sep hx hy
    rw [eq] at out
    by_cases hit : mix x y r ∈ D
    · obtain ⟨i,lt,old,new⟩ := route_entry (Finset.disjoint_left.mp clear hx) hit
      have e := mix_succ x y (show i < d by omega)
      have boundary : mix x y (i+1) ∈ P ∨ mix x y i ∈ Q := by
        rw [e] at new ⊢
        exact bd _ old _ new
      apply Finset.mem_union.mpr
      right
      apply Finset.mem_union.mpr
      rcases boundary with p|q
      · exact .inl (routePairs_hit 1 P i (by omega) (by omega) p)
      exact .inr (routePairs_hit 0 Q i (by omega) (by omega) q)
    have rest : mix x y r ∈ R := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
      intro h
      exact (Finset.mem_union.mp h).elim out hit
    apply Finset.mem_union.mpr
    left
    apply routePairs_hit 1 R (r-1) (by omega) (by omega)
    rwa [show r-1+1=r by omega]
  have sub : (A ×ˢ B) ∪ (B ×ˢ A) ⊆ routes := by
    apply Finset.union_subset
    · exact cover A B rfl hd he ha
    exact cover B A (Finset.union_comm _ _) hd.symm
      (fun x hx y hy adj => he y hy x hx adj.symm) hb
  have dis : Disjoint (A ×ˢ B) (B ×ˢ A) := by
    exact Finset.disjoint_left.mpr fun _ hp hq =>
      Finset.disjoint_left.mp hd (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hq).1
  have size : R.card = 2^d - (A.card + B.card + D.card) := by
    have h : Disjoint (A ∪ B) D := Finset.disjoint_union_left.mpr ⟨ha,hb⟩
    dsimp only [R]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,card_word,
      Finset.card_union_of_disjoint h,Finset.card_union_of_disjoint hd]
  calc
    2 * (A.card * B.card) = ((A ×ˢ B) ∪ (B ×ˢ A)).card := by
      rw [Finset.card_union_of_disjoint dis,Finset.card_product,Finset.card_product,
        Nat.mul_comm B.card A.card,two_mul]
    _ ≤ routes.card := Finset.card_le_card sub
    _ ≤ (d-1) * 2^d * R.card + ((d-1) * 2^d * P.card + (d-1) * 2^d * Q.card) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add (routePairs_card 1 R)
        ((Finset.card_union_le _ _).trans
          (Nat.add_le_add (routePairs_card 1 P) (routePairs_card 0 Q))))
    _ = (d-1) * 2^d * ((2^d - (A.card + B.card + D.card)) + (P.card + Q.card)) := by
      rw [size,← Nat.mul_add,← Nat.mul_add]

end BinaryShift

theorem binary_shift_crossing_count (d : ℕ) (A B D P Q : Finset (BinaryShift.Word d))
    (hd : Disjoint A B) (he : ∀ x∈A, ∀ y∈B, ¬(BinaryShift.graph d).Adj x y)
    (ha : Disjoint A D) (hb : Disjoint B D)
    (bd : ∀ x, x∉D → ∀ b, BinaryShift.step x b ∈ D →
      BinaryShift.step x b ∈ P ∨ x ∈ Q) :
    2 * (A.card * B.card) ≤
      (d-1) * 2^d * ((2^d - (A.card + B.card + D.card)) + (P.card + Q.card)) := by
  exact BinaryShift.cross_count d A B D P Q hd he ha hb bd
