import AFTD.Prelude
import AFTD.Kb.Tcs.HammingProductOddCechFacesEqTubeDownclosure
import AFTD.Kb.Tcs.HammingProductCechFaces

/-!
# hamming_product_rich_coordinates_embed_cech

Topic: combinatorics   Node: 1734a83d30ba

Provenance: helper lemma. AFTD follow-up OP-2958 on finite Hamming products, building on arXiv:2607.17261 Theorem 2.2 and arXiv:2212.05871 Lemma 2.2.

If k+1 coordinates each have at least three letters and all coordinates have at least two letters, the ternary product on k+1 coordinates embeds into the Hamming product and preserves and reflects the odd Čech face relation on all finite sets at scale 2k+1.
-/

open Finset
namespace HammingRichSlice
variable {n d : ℕ} {q : Fin n → ℕ}
abbrev TernaryWord (d : ℕ) := Fin d → Fin 3
abbrev Big (q : Fin n → ℕ) := (i : Fin n) → Fin (q i)

theorem face_image {a : TernaryWord d → Big q} {b : Big q → TernaryWord d} (ba : Function.LeftInverse b a)
    (ha : ∀ x y, hammingDist (a x) (a y) ≤ hammingDist x y)
    (hb : ∀ x y, hammingDist (b x) (b y) ≤ hammingDist x y) (k : ℕ) (F : Finset (TernaryWord d)) :
    F.image a ∈ hamming_product_cech_faces q (2*k+1) ↔ F ∈ hamming_product_cech_faces (fun _ : Fin d => 3) (2*k+1) := by
  rw [HammingOddGenerators.face,HammingOddGenerators.face]
  constructor
  · rintro ⟨u,v,had,hF⟩
    refine ⟨b u,b v,(hb _ _).trans had,?_⟩
    intro x hx
    have h := hF (mem_image_of_mem a hx)
    rw [HammingOddGenerators.mem_tube] at h ⊢
    have hdist (c : Big q) : hammingDist (b c) x ≤ hammingDist c (a x) := by
      simpa only [ba x] using hb c (a x)
    exact h.imp ((hdist u).trans ·) ((hdist v).trans ·)
  · rintro ⟨u,v,had,hF⟩
    refine ⟨a u,a v,(ha _ _).trans had,?_⟩
    intro z hz; obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have h := hF hx
    rw [HammingOddGenerators.mem_tube] at h ⊢
    exact h.imp ((ha u x).trans ·) ((ha v x).trans ·)

end HammingRichSlice
open HammingRichSlice

theorem hamming_product_rich_coordinates_embed_cech (n k : ℕ) (q : Fin n → ℕ) (hq : ∀ i, 2 ≤ q i)
    (hrich : k+1 ≤ (univ.filter (fun i : Fin n => 3 ≤ q i)).card) :
    ∃ a : (Fin (k+1) → Fin 3) ↪ ((i : Fin n) → Fin (q i)), ∀ F : Finset (Fin (k+1) → Fin 3),
      F.image a ∈ hamming_product_cech_faces q (2*k+1) ↔ F ∈ hamming_product_cech_faces (fun _ : Fin (k+1) => 3) (2*k+1) := by
  classical
  let I := univ.filter (fun i : Fin n => 3 ≤ q i)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (k+1)) (β := I) (by simpa only [Fintype.card_fin,Fintype.card_coe] using hrich)
  let e : Fin (k+1) ↪ Fin n := f.trans (Function.Embedding.subtype _)
  have h3 (j : Fin (k+1)) : 3 ≤ q (e j) := (mem_filter.mp (f j).prop).2
  let back := Function.invFun e
  have hback (j : Fin (k+1)) : back (e j)=j := Function.leftInverse_invFun e.injective j
  let val (x : TernaryWord (k+1)) (i : Fin n) := if e (back i)=i then (x (back i)).val else 0
  have hv (x : TernaryWord (k+1)) (i : Fin n) : val x i < q i := by
    dsimp [val]; split_ifs with h
    · have hh := h3 (back i); rw [h] at hh; exact (x (back i)).isLt.trans_le hh
    · have := hq i; omega
  let a (x : TernaryWord (k+1)) (i : Fin n) : Fin (q i) := ⟨val x i,hv x i⟩
  have hval (x : TernaryWord (k+1)) (j : Fin (k+1)) : (a x (e j)).val=(x j).val := by simp [a,val,hback]
  let read3 (z : ℕ) : Fin 3 := if h : z < 3 then ⟨z,h⟩ else 0
  let b (y : Big q) (j : Fin (k+1)) := read3 (y (e j)).val
  have ba : Function.LeftInverse b a := by
    intro x; funext j
    simp only [b,hval,read3,dif_pos (x j).isLt]
  have hb (u v : Big q) : hammingDist (b u) (b v) ≤ hammingDist u v := by
    apply card_le_card_of_injOn e _ e.injective.injOn
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _,fun he => (mem_filter.mp hj).2 ?_⟩
    exact congrArg (fun z : Fin (q (e j)) => read3 z.val) he
  have ha (u v : TernaryWord (k+1)) : hammingDist (a u) (a v) ≤ hammingDist u v := by
    let S := univ.filter (fun j => u j ≠ v j)
    have hs : (univ.filter (fun i => a u i ≠ a v i)) ⊆ S.map e := by
      intro i hi
      have hn := (mem_filter.mp hi).2
      by_cases h : e (back i)=i
      · refine mem_map.mpr ⟨back i,mem_filter.mpr ⟨mem_univ _,fun he => hn ?_⟩,h⟩
        apply Fin.ext; simp [a,val,h,he]
      · exact (hn (Fin.ext (by simp [a,val,h]))).elim
    simpa [S,hammingDist] using card_le_card hs
  exact ⟨⟨a,ba.injective⟩,fun F => face_image ba ha hb k F⟩
