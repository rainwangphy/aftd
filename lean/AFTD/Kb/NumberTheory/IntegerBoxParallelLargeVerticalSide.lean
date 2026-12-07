import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# integer_box_parallel_large_vertical_side

Topic: elementary_number_theory   Node: 0f721c13478c

Provenance: helper lemma. arXiv:2610.16562, Conjecture 1 (supporting geometry)

A near-maximal triangle with a vertical base and a parallel second chord has a full-side base on one side and its opposite vertex on the other.
-/

theorem integer_box_parallel_large_vertical_side
    (L ax ay bx byv cx cy dx dy : ℤ)
    (hL : 1 ≤ L)
    (hax : 0 ≤ ax ∧ ax ≤ L) (hay : 0 ≤ ay ∧ ay ≤ L)
    (hbx : 0 ≤ bx ∧ bx ≤ L) (hby : 0 ≤ byv ∧ byv ≤ L)
    (hcx : 0 ≤ cx ∧ cx ≤ L) (hcy : 0 ≤ cy ∧ cy ≤ L)
    (hdx : 0 ≤ dx ∧ dx ≤ L) (hdy : 0 ≤ dy ∧ dy ≤ L)
    (hvert : ax = bx)
    (hparallel : (bx-ax)*(dy-cy) = (byv-ay)*(dx-cx))
    (hlarge : L^2-L < |(bx-ax)*(cy-ay)-(byv-ay)*(cx-ax)|) :
    (ax=0 ∨ ax=L) ∧ |ay-byv|=L ∧ cx=L-ax ∧ dx=L-ax := by
  have habs (x y : ℤ) (hx : 0 ≤ x ∧ x ≤ L) (hy : 0 ≤ y ∧ y ≤ L) : |x-y| ≤ L := by
    rw [abs_le]; omega
  have hprod (p q : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpL : p ≤ L) (hqL : q ≤ L)
      (h : L^2-L < p*q) : p=L ∧ q=L := by
    constructor
    · by_contra! hn
      have h1 : 0 ≤ (L-1-p)*q := mul_nonneg (by omega) hq
      have h2 : 0 ≤ (L-1)*(L-q) := mul_nonneg (by omega) (by omega)
      nlinarith
    · by_contra! hn
      have h1 : 0 ≤ (L-1-q)*p := mul_nonneg (by omega) hp
      have h2 : 0 ≤ (L-1)*(L-p) := mul_nonneg (by omega) (by omega)
      nlinarith
  have hlarge' : L^2-L < |byv-ay| * |cx-ax| := by
    simpa [← hvert, abs_mul] using hlarge
  have ⟨hP,hQ⟩ := hprod |byv-ay| |cx-ax| (abs_nonneg _) (abs_nonneg _)
    (habs byv ay hby hay) (habs cx ax hcx hax) hlarge'
  have hside : (ax=0 ∨ ax=L) ∧ cx=L-ax := by
    by_cases h : cx ≤ ax
    · have he : -(cx-ax)=L := by simpa [abs_of_nonpos (by omega : cx-ax ≤ 0)] using hQ
      omega
    · have he : cx-ax=L := by simpa [abs_of_nonneg (by omega : 0 ≤ cx-ax)] using hQ
      omega
  have hne : byv-ay ≠ 0 := by
    intro h
    simp [h] at hP
    omega
  have hdx : dx=cx := by
    have hz : (byv-ay)*(dx-cx)=0 := by simpa [← hvert] using hparallel.symm
    have := (mul_eq_zero.mp hz).resolve_left hne
    omega
  have hP' : |ay-byv|=L := by simpa [abs_sub_comm] using hP
  exact ⟨hside.1,hP',hside.2,by omega⟩
