import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.SplitSidesProjectionLossAndSquares
import AFTD.Kb.Tcs.SplitFourLabelTraceCard

/-!
# two_weakly_compatible_square_bound

Topic: combinatorics   Node: a3e1220696ca

Provenance: helper lemma. OP-3554, arXiv:2612.01710 §6 and Appendix A, arXiv:2608.23275 §2. The AFTD technique note 2026-12-13-op-2807-3 proposed bounding the complete squares by puncturing the double derivative. Experiments 67448, 67468 and 67475 led to a proof with only two four-label exclusions.

Let n be at least seven and S a 2-weakly compatible finite family of subsets of Fin n all omitting the same label r. For any two distinct labels x and y different from r, there are at most n−2 complete squares, meaning bases omitting x and y for which adjoining any subset of {x,y}, including the empty subset, gives a member of S. These bases constitute the iterated SplitPuncture.face at x and y.
-/

namespace SplitFour
open Finset SplitPuncture
variable {n : ℕ} {x y : Fin n} {S : Finset (Finset (Fin n))}

def rest (x y : Fin n) := (univ.erase x).erase y

lemma rest_mem {a : Fin n} : a ∈ rest x y ↔ a ≠ x ∧ a ≠ y := by simp [rest,and_comm]

lemma outside {A : Finset (Fin n)} (h : A ∈ face (face S x) y) : A ⊆ rest x y := by
  obtain ⟨ha,g,_⟩ := mem_face.mp h
  intro a hp
  apply rest_mem.mpr
  exact ⟨by rintro rfl; exact (mem_face.mp ha).2.1 hp,by rintro rfl; contradiction⟩

lemma extend {A : Finset (Fin n)} (h : A ∈ face (face S x) y)
    (xy : x ≠ y) (P Q : Prop) :
    ∃ B ∈ S, (x ∈ B ↔ P) ∧ (y ∈ B ↔ Q) ∧ ∀ z ∈ rest x y, (z ∈ B ↔ z ∈ A) := by
  obtain ⟨ha,g,hb⟩ := mem_face.mp h
  obtain ⟨ha,u,hx⟩ := mem_face.mp ha
  obtain ⟨hb,_,hy⟩ := mem_face.mp hb
  by_cases p : P <;> by_cases q : Q
  · refine ⟨_,hy,by simp [p],by simp [q],?_⟩
    intro z hz
    simp [(rest_mem.mp hz).1,(rest_mem.mp hz).2]
  · refine ⟨_,hx,by simp [p],by simp [q,xy.symm,g],?_⟩
    intro z hz
    simp [(rest_mem.mp hz).1]
  · refine ⟨_,hb,by simp [p,xy,u],by simp [q],?_⟩
    intro z hz
    simp [(rest_mem.mp hz).2]
  · exact ⟨_,ha,by simp [p,u],by simp [q,g],fun _ _ => Iff.rfl⟩

lemma one {a b c d : Fin n} (ha : a ∈ rest x y) (hb : b ∈ rest x y)
    (hc : c ∈ rest x y) (hd : d ∈ rest x y)
    (h : flag (face (face S x) y) a b c d false) :
    ∃ A ∈ face (face S x) y, ¬(b ∈ A ↔ a ∈ A) ∧ ¬(c ∈ A ↔ a ∈ A) ∧ ¬(d ∈ A ↔ a ∈ A) := by
  simpa [flag] using h

lemma no_four (hs : split_sides_two_weakly_compatible S) (xy : x ≠ y)
    (V : Finset (Fin n)) (hv : V ⊆ rest x y) (hh : V.card = 4)
    (h : ∀ a ∈ V, ∃ A ∈ face (face S x) y, ∀ b ∈ V, b ≠ a → ¬(b ∈ A ↔ a ∈ A)) :
    False := by
  apply hs
  refine ⟨x,y,V,xy,fun m => (rest_mem.mp (hv m)).1 rfl,fun m => (rest_mem.mp (hv m)).2 rfl,
    hh,?_⟩
  intro a ha
  obtain ⟨A,hA,g⟩ := h a ha
  obtain ⟨B,hB,u,v,w⟩ := extend hA xy (a ∈ A) (a ∈ A)
  refine ⟨B,hB,u.trans v.symm,?_⟩
  intro b hb
  rw [w b (hv hb),u]
  by_cases e : b = a
  · simp [e]
  · simp [g b hb e,e]

lemma no_three (hs : split_sides_two_weakly_compatible S) (xy : x ≠ y)
    (a b c d : Fin n) (ha : a ∈ rest x y) (hb : b ∈ rest x y)
    (hc : c ∈ rest x y) (hd : d ∈ rest x y) (ab : a ≠ b)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (f : flag (face (face S x) y) a b c d false)
    (g : flag (face (face S x) y) b a c d false)
    (k : flag (face (face S x) y) a b c d true) : False := by
  obtain ⟨ax,ay⟩ := rest_mem.mp ha
  obtain ⟨bx,by'⟩ := rest_mem.mp hb
  obtain ⟨cx,cy⟩ := rest_mem.mp hc
  obtain ⟨dx,dy⟩ := rest_mem.mp hd
  apply hs
  refine ⟨c,d,{a,b,x,y},cd,by simp [ac.symm,bc.symm,cx,cy],by simp [ad.symm,bd.symm,dx,dy],
    by simp [ab,ax,ay,bx,by',xy],?_⟩
  obtain ⟨P,hP,r,s,t⟩ := one ha hb hc hd f
  obtain ⟨Q,hQ,u,v,w⟩ := one hb ha hc hd g
  obtain ⟨R,hR,i,j,l⟩ := k
  simp only [iff_true] at i
  intro z hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with hz|hz|hz|hz <;> subst z
  · obtain ⟨B,hB,hx,hy,e⟩ := extend hQ xy (b ∈ Q) (b ∈ Q)
    refine ⟨B,hB,?_,?_⟩
    · rw [e c hc,e d hd]; clear * - v w; tauto
    · simp [e _ ha,e _ hb,e _ hc,hx,hy,
        Ne.symm ab,Ne.symm ax,Ne.symm ay]
      clear * - u v; tauto
  · obtain ⟨B,hB,hx,hy,e⟩ := extend hP xy (a ∈ P) (a ∈ P)
    refine ⟨B,hB,?_,?_⟩
    · rw [e c hc,e d hd]; clear * - s t; tauto
    · simp [e _ ha,e _ hb,e _ hc,hx,hy,
        ab,Ne.symm bx,Ne.symm by']
      clear * - r s; tauto
  · obtain ⟨B,hB,hx,hy,e⟩ := extend hR xy (c ∈ R) (a ∈ R)
    refine ⟨B,hB,?_,?_⟩
    · rw [e c hc,e d hd]; clear * - j l; tauto
    · simp [e _ ha,e _ hb,e _ hc,hx,hy,
        ax,bx,Ne.symm xy]
      clear * - i j; tauto
  · obtain ⟨B,hB,hx,hy,e⟩ := extend hR xy (a ∈ R) (c ∈ R)
    refine ⟨B,hB,?_,?_⟩
    · rw [e c hc,e d hd]; clear * - j l; tauto
    · simp [e _ ha,e _ hb,e _ hc,hx,hy,
        ay,by',xy]
      clear * - i j; tauto

end SplitFour

namespace SplitFour
open Finset SplitPuncture

lemma necessary {n : ℕ} {S : Finset (Finset (Fin n))} (hs : split_sides_two_weakly_compatible S)
    {x y : Fin n} (xy : x ≠ y) : clean (rest x y) (face (face S x) y) := by
  intro a ha b hb c hc d hd ab ac ad bc bd cd f g
  refine ⟨no_three hs xy a b c d ha hb hc hd ab ac ad bc bd cd f g,?_⟩
  rintro ⟨u,v⟩
  apply no_four hs xy {a,b,c,d} _ (by simp [ab,ac,ad,bc,bd,cd])
  · intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with hk|hk|hk|hk <;> subst k
    · obtain ⟨A,hA,h1,h2,h3⟩ := one ha hb hc hd f
      exact ⟨A,hA,by simp [h1,h2,h3]⟩
    · obtain ⟨A,hA,h1,h2,h3⟩ := one hb ha hc hd g
      exact ⟨A,hA,by simp [h1,h2,h3]⟩
    · obtain ⟨A,hA,h1,h2,h3⟩ := one hc hd ha hb u
      exact ⟨A,hA,by simp [h1,h2,h3]⟩
    · obtain ⟨A,hA,h1,h2,h3⟩ := one hd hc ha hb v
      exact ⟨A,hA,by simp [h1,h2,h3]⟩
  · intro k hk
    simp at hk
    rcases hk with rfl|rfl|rfl|rfl <;> assumption

end SplitFour

theorem two_weakly_compatible_square_bound {n : ℕ} (hn : 7 ≤ n)
    (S : Finset (Finset (Fin n))) (hs : split_sides_two_weakly_compatible S)
    (x y r : Fin n) (xy : x ≠ y) (rx : r ≠ x) (ry : r ≠ y) (hr : ∀ B ∈ S, r ∉ B) :
    (SplitPuncture.face (SplitPuncture.face S x) y).card ≤ n - 2 := by
  have e : (SplitFour.rest x y).card = n - 2 := by
    unfold SplitFour.rest
    rw [Finset.card_erase_of_mem (by simp [xy.symm]),Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp; omega
  rw [← e]
  apply split_four_label_trace_card _ _ r (by omega) (SplitFour.rest_mem.mpr ⟨rx,ry⟩)
    _ (fun A h => SplitFour.outside h) (SplitFour.necessary hs xy)
  intro A h
  exact hr _ (SplitPuncture.mem_face.mp (SplitPuncture.mem_face.mp h).1).1
