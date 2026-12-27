import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileTripleEval
import AFTD.Kb.Tcs.ColoringProfileTripleRealize
import AFTD.Kb.Tcs.ColoringProfileTripleScalar
import AFTD.Kb.Tcs.ColoringProfileExistsRadius
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.GraphIndepPoly

/-!
# coloring_profile_three_nested

Topic: information   Node: 912588b5323f

Provenance: original. Related work: OP-4256, IN-2886. Proposed extension of arXiv:2612.29650 Theorem 11 to arbitrary row sizes via arXiv:2612.27023 Theorem IV.13. The three-channel case with unrestricted sizes and alphabet. Experiment 82101 checked the strict advantage of nested over nonnested profiles in particular examples.

For any three prescribed channel sizes at least two, there exist three distinct rows of these sizes covering a finite alphabet with nested shared supports and smallest possible independence radius among all such size profiles, including competitors without nesting on any other finite alphabet they cover. The radius is the first positive zero of the signed independence polynomial of the covered graph.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ColoringRows
open Finset

lemma cardRow {n : ℕ} (X Y Z : Finset (Fin n)) :
    X.card = (X \ (Y ∪ Z)).card + (X ∩ Y ∩ Z).card +
      ((X ∩ Z) \ Y).card + ((X ∩ Y) \ Z).card := by
  have e : (X \ Y) \ Z = X \ (Y ∪ Z) := by
    ext x
    simp only [mem_sdiff, mem_union]
    tauto
  have f : (X \ Y) ∩ Z = (X ∩ Z) \ Y := by
    ext x
    simp only [mem_sdiff, mem_inter]
    tauto
  have a := card_sdiff_add_card_inter (X \ Y) Z
  have b := card_sdiff_add_card_inter (X ∩ Y) Z
  have c := card_sdiff_add_card_inter X Y
  rw [e, f] at a
  omega

lemma nested {n : ℕ} (X Y Z : Finset (Fin n))
    (hb : ((X ∩ Z) \ Y).card = 0) (hc : ((X ∩ Y) \ Z).card = 0) :
    let A : Fin 3 → Finset (Fin n) := ![X,Y,Z]
    let B := fun x : Fin n => Finset.univ.filter (fun i : Fin 3 => x ∈ A i)
    ∀ x y, 2 ≤ (B x).card → 2 ≤ (B y).card → B x ⊆ B y ∨ B y ⊆ B x := by
  intro A B
  have share (x : Fin n) (hx : 2 ≤ (B x).card) : x ∈ Y ∧ x ∈ Z := by
    have b : x ∉ (X ∩ Z) \ Y := by rw [card_eq_zero.mp hb]; exact notMem_empty _
    have c : x ∉ (X ∩ Y) \ Z := by rw [card_eq_zero.mp hc]; exact notMem_empty _
    simp only [mem_sdiff, mem_inter] at b c
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hx
    fin_cases i <;> fin_cases j <;> simp [B, A] at hi hj hij <;> tauto
  have sub (x y : Fin n) (hy : 2 ≤ (B y).card) (h : x ∈ X → y ∈ X) : B x ⊆ B y := by
    obtain ⟨hy₁, hy₂⟩ := share y hy
    intro i hi
    fin_cases i <;> simp [B, A] at hi ⊢
    · exact h hi
    · exact hy₁
    · exact hy₂
  intro x y hx hy
  by_cases h : y ∈ X
  · exact Or.inl (sub x y hy (fun _ => h))
  · exact Or.inr (sub y x hx (fun e => (h e).elim))

lemma inject {n : ℕ} (X Y Z : Finset (Fin n))
    (hp : 0 < (X \ (Y ∪ Z)).card)
    (hq : 0 < (Y \ (X ∪ Z)).card)
    (hr : 0 < (Z \ (X ∪ Y)).card) :
    Function.Injective (![X,Y,Z] : Fin 3 → Finset (Fin n)) := by
  obtain ⟨x, hx⟩ := card_pos.mp hp
  obtain ⟨y, hy⟩ := card_pos.mp hq
  obtain ⟨z, hz⟩ := card_pos.mp hr
  rw [mem_sdiff, mem_union] at hx hy hz
  have xy : X ≠ Y := fun e => hx.2 (.inl (e ▸ hx.1))
  have yz : Y ≠ Z := fun e => hy.2 (.inr (e ▸ hy.1))
  have zx : Z ≠ X := fun e => hz.2 (.inl (e ▸ hz.1))
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [xy, xy.symm, yz, yz.symm, zx, zx.symm] at h ⊢

end ColoringRows

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace ColoringRows
open Finset
set_option maxHeartbeats 500000

lemma tripleSize {n : ℕ} (X Y Z : Finset (Fin n)) :
    X.card = (X \ (Y ∪ Z)).card + (X ∩ Y ∩ Z).card +
      ((X ∩ Z) \ Y).card + ((X ∩ Y) \ Z).card ∧
    Y.card = (Y \ (X ∪ Z)).card + (X ∩ Y ∩ Z).card +
      ((Y ∩ Z) \ X).card + ((X ∩ Y) \ Z).card ∧
    Z.card = (Z \ (X ∪ Y)).card + (X ∩ Y ∩ Z).card +
      ((Y ∩ Z) \ X).card + ((X ∩ Z) \ Y).card := by
  refine ⟨cardRow X Y Z, ?_, ?_⟩
  · simpa only [inter_comm Y X] using cardRow Y X Z
  simpa only [inter_comm,inter_assoc,inter_left_comm,add_comm,add_assoc,add_left_comm]
    using cardRow Z X Y

lemma image3 {n : ℕ} (A : Fin 3 → Finset (Fin n)) :
    univ.image A = {A 0,A 1,A 2} := by
  ext x
  simp [Fin.exists_fin_succ,eq_comm]

lemma union3 {n : ℕ} (A : Fin 3 → Finset (Fin n)) :
    univ.biUnion A = A 0 ∪ A 1 ∪ A 2 := by
  ext x
  simp [Fin.exists_fin_succ]

def chain {n : ℕ} (A : Fin 3 → Finset (Fin n)) : Prop :=
  let B := fun x : Fin n => univ.filter (fun i : Fin 3 => x ∈ A i)
  ∀ x y, 2 ≤ (B x).card → 2 ≤ (B y).card → B x ⊆ B y ∨ B y ⊆ B x

lemma permute {n : ℕ} {A : Fin 3 → Finset (Fin n)} (hc : chain A)
    (e : Equiv.Perm (Fin 3)) :
    chain (A ∘ e.symm) ∧ univ.image (A ∘ e.symm) = univ.image A ∧
      univ.biUnion (A ∘ e.symm) = univ.biUnion A := by
  refine ⟨?_,?_,?_⟩
  · let B (x : Fin n) := univ.filter (fun i : Fin 3 => x ∈ A i)
    have he (x) : univ.filter (fun i : Fin 3 => x ∈ (A ∘ e.symm) i) =
        (B x).image e := by
      ext j
      simp [B,← Equiv.eq_symm_apply]
    unfold chain
    dsimp only
    intro x y
    simp only [he,card_image_of_injective _ e.injective]
    intro a b
    exact (hc x y a b).imp (fun h => image_subset_image h) (fun h => image_subset_image h)
  · ext x
    simp only [mem_image,mem_univ,true_and,Function.comp_apply]
    exact ⟨fun ⟨i,h⟩ => ⟨e.symm i,h⟩, fun ⟨i,h⟩ => ⟨e i,by simpa using h⟩⟩
  ext x
  simp only [mem_biUnion,mem_univ,true_and,Function.comp_apply]
  exact ⟨fun ⟨i,h⟩ => ⟨e.symm i,h⟩, fun ⟨i,h⟩ => ⟨e i,by simpa using h⟩⟩

end ColoringRows

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace ColoringRows
open ColoringTri Finset
set_option maxHeartbeats 700000

lemma test {n : ℕ} (A : Fin 3 → Finset (Fin n)) (full : univ.biUnion A = univ)
    {z : ℝ} (hz : IsGraphIndepRadius (coloring_profile_covered_graph (univ.image A)) z) :
    ColoringTri.below (A 0).card (A 1).card (A 2).card z := by
  rw [union3] at full
  rw [image3] at hz
  have ev := coloring_profile_triple_eval (A 0) (A 1) (A 2) full z
  refine ⟨hz.1.le,_,_,_,_,_,_,_, tripleSize (A 0) (A 1) (A 2),?_⟩
  exact (ev.symm.trans hz.2.1).le

lemma realize {x : ℝ} {s t u : ℕ} (hx : 0 < x) (w : nest s t u x) :
    ∃ (n : ℕ) (A : Fin 3 → Finset (Fin n)) (z : ℝ),
      Function.Injective A ∧ (A 0).card = s ∧ (A 1).card = t ∧ (A 2).card = u ∧
      univ.biUnion A = univ ∧ chain A ∧
      IsGraphIndepRadius (coloring_profile_covered_graph (univ.image A)) z ∧ z ≤ x⁻¹ := by
  obtain ⟨i,k,ik,is',kt,ku,good⟩ := w
  obtain ⟨n,X,Y,Z,full,h,a,b,c,p,q,r⟩ :=
    coloring_profile_triple_realize i (k-i) (s-i) (t-k) (u-k) (by omega) (by omega) (by omega)
  obtain ⟨ex,ey,ez⟩ := tripleSize X Y Z
  let A : Fin 3 → Finset (Fin n) := ![X,Y,Z]
  have nc : 0 < n := by
    have := X.card_le_univ
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨z,hz⟩ := coloring_profile_exists_radius nc (univ.image A)
  refine ⟨n,A,z,inject X Y Z (by omega) (by omega) (by omega),?_,?_,?_,?_,nested X Y Z b c,hz,?_⟩
  · change X.card = s
    omega
  · change Y.card = t
    omega
  · change Z.card = u
    omega
  · rw [union3]
    exact full
  by_contra! lt
  have bad := hz.2.2 x⁻¹ (by positivity) lt
  have im : univ.image A = {X,Y,Z} := image3 A
  rw [im] at bad
  have ev := coloring_profile_triple_eval X Y Z full x⁻¹
  dsimp only at ev
  rw [h,a,b,c,p,q,r] at ev
  have v : 0 < ColoringTri.val i (k-i) 0 0 (s-i) (t-k) (u-k) x⁻¹ := lt_of_lt_of_eq bad ev
  have fv : 0 < ColoringTri.F x i (k-i : ℕ) 0 0 (s-i : ℕ) (t-k : ℕ) (u-k : ℕ) := by
    simpa only [← ColoringTri.scale _ _ _ _ _ _ _ hx,Nat.cast_zero] using
      mul_pos (pow_pos hx 3) v
  rw [Nat.cast_sub ik,Nat.cast_sub is'.le,Nat.cast_sub kt.le,Nat.cast_sub ku.le] at fv
  unfold ColoringTri.F at fv
  unfold ColoringTri.G at good
  linarith only [fv,good]

lemma chooseOrder {x : ℝ} {c : Fin 3 → ℕ} (w : win (c 0) (c 1) (c 2) x) :
    ∃ e : Equiv.Perm (Fin 3), nest (c (e 0)) (c (e 1)) (c (e 2)) x := by
  rcases w with h|h|h
  · exact ⟨Equiv.refl _,h⟩
  · refine ⟨Equiv.swap 0 1,?_⟩
    simpa [Equiv.swap_apply_def] using h
  refine ⟨Equiv.swap 0 2,?_⟩
  simpa [Equiv.swap_apply_def] using h.flip

end ColoringRows

set_option maxHeartbeats 600000 in
open ColoringRows Finset in
theorem coloring_profile_three_nested (c : Fin 3 → ℕ) (hc : ∀ i, 2 ≤ c i) :
    ∃ (q : ℕ) (A : Fin 3 → Finset (Fin q)) (r : ℝ),
      Function.Injective A ∧ (∀ i, (A i).card = c i) ∧
      Finset.univ.biUnion A = Finset.univ ∧
      IsGraphIndepRadius (coloring_profile_covered_graph (Finset.univ.image A)) r ∧
      (let B := fun x : Fin q => Finset.univ.filter (fun i : Fin 3 => x ∈ A i)
       ∀ x y, 2 ≤ (B x).card → 2 ≤ (B y).card → B x ⊆ B y ∨ B y ⊆ B x) ∧
      ∀ (q' : ℕ) (D : Fin 3 → Finset (Fin q')), Function.Injective D →
        (∀ i, (D i).card = c i) → Finset.univ.biUnion D = Finset.univ →
        ∀ s : ℝ, IsGraphIndepRadius (coloring_profile_covered_graph (Finset.univ.image D)) s →
        r ≤ s := by
  obtain ⟨x,hx,w,minimal⟩ := coloring_profile_triple_scalar (c 0) (c 1) (c 2) (hc 0) (hc 1) (hc 2)
  obtain ⟨e,good⟩ := chooseOrder (c:=c) w
  obtain ⟨n,A,r,inj,a,b,d,cover,ch,rad,le⟩ := realize hx good
  obtain ⟨ch',im,full⟩ := permute ch e
  rw [← im] at rad
  refine ⟨n,A ∘ e.symm,r,inj.comp e.symm.injective,?_,full.trans cover,rad,ch',?_⟩
  · intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [Function.comp_apply,e.symm_apply_apply]
    fin_cases j
    · exact a
    · exact b
    exact d
  intro n D _ sz cov s hs
  have f := test D cov hs
  rw [sz,sz,sz] at f
  exact le.trans (minimal _ f)
