import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# four_column_positive_boundary_pair_independent

Topic: elementary_number_theory   Node: 6bd6c439dbdc

Provenance: helper lemma. arXiv:2610.16562, Conjecture 1 (four-column boundary reduction)

Two columns in a three-point positive boundary relation are independent when a strictly positive rank-two four-column kernel vector exists.
-/

open Finset

theorem four_indices_univ (i j l k : Fin 4)
    (hij : i≠j) (hil : i≠l) (hik : i≠k)
    (hjl : j≠l) (hjk : j≠k) (hlk : l≠k) :
    ({i,j,l,k} : Finset (Fin 4))=Finset.univ := by
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simp [hij,hil,hik,hjl,hjk,hlk]

theorem four_indices_sum (f : Fin 4 → ℤ) (i j l k : Fin 4)
    (hij : i≠j) (hil : i≠l) (hik : i≠k)
    (hjl : j≠l) (hjk : j≠k) (hlk : l≠k) :
    (∑ t, f t)=f i+f j+f l+f k := by
  rw [←four_indices_univ i j l k hij hil hik hjl hjk hlk]
  simp [hij,hil,hik,hjl,hjk,hlk,add_assoc]

theorem four_indices_select (l k : Fin 4) (hlk : l≠k) :
    ∃ i j : Fin 4, i≠j ∧ i≠l ∧ i≠k ∧ j≠l ∧ j≠k := by
  fin_cases l <;> fin_cases k <;> first | contradiction | decide

theorem four_column_positive_boundary_pair_independent
    (a b x u : Fin 4 → ℤ) (hx : ∀ z, 0 < x z)
    (hxa : (∑ z, x z*a z)=0) (hxb : (∑ z, x z*b z)=0)
    (hind : a 0*b 1-a 1*b 0≠0)
    (hua : (∑ z, u z*a z)=0) (hub : (∑ z, u z*b z)=0)
    (i j l k : Fin 4)
    (hij : i≠j) (hil : i≠l) (hik : i≠k)
    (hjl : j≠l) (hjk : j≠k) (hlk : l≠k)
    (hul : 0<u l) (huk : u k=0) :
    a i*b j-a j*b i ≠ 0 := by
  intro hz
  have hux : u i*a i+u j*a j+u l*a l=0 := by
    have h := hua
    rw [four_indices_sum _ i j l k hij hil hik hjl hjk hlk,huk] at h
    simpa using h
  have huy : u i*b i+u j*b j+u l*b l=0 := by
    have h := hub
    rw [four_indices_sum _ i j l k hij hil hik hjl hjk hlk,huk] at h
    simpa using h
  have hxx : x i*a i+x j*a j+x l*a l+x k*a k=0 := by
    simpa [four_indices_sum _ i j l k hij hil hik hjl hjk hlk] using hxa
  have hxy : x i*b i+x j*b j+x l*b l+x k*b k=0 := by
    simpa [four_indices_sum _ i j l k hij hil hik hjl hjk hlk] using hxb
  have hil0 : a i*b l-a l*b i=0 := by
    have ht : u l*(a i*b l-a l*b i)=0 := by
      calc
        _ = a i*(u i*b i+u j*b j+u l*b l) -
            b i*(u i*a i+u j*a j+u l*a l) - u j*(a i*b j-a j*b i) := by ring
        _ = 0 := by rw [huy,hux,hz]; ring
    exact (mul_eq_zero.mp ht).resolve_left (ne_of_gt hul)
  have hjl0 : a j*b l-a l*b j=0 := by
    have ht : u l*(a j*b l-a l*b j)=0 := by
      calc
        _ = a j*(u i*b i+u j*b j+u l*b l) -
            b j*(u i*a i+u j*a j+u l*a l) + u i*(a i*b j-a j*b i) := by ring
        _ = 0 := by rw [huy,hux,hz]; ring
    exact (mul_eq_zero.mp ht).resolve_left (ne_of_gt hul)
  have hik0 : a i*b k-a k*b i=0 := by
    have ht : x k*(a i*b k-a k*b i)=0 := by
      calc
        _ = a i*(x i*b i+x j*b j+x l*b l+x k*b k) -
            b i*(x i*a i+x j*a j+x l*a l+x k*a k) -
            x j*(a i*b j-a j*b i)-x l*(a i*b l-a l*b i) := by ring
        _ = 0 := by rw [hxy,hxx,hz,hil0]; ring
    exact (mul_eq_zero.mp ht).resolve_left (ne_of_gt (hx k))
  have hjk0 : a j*b k-a k*b j=0 := by
    have ht : x k*(a j*b k-a k*b j)=0 := by
      calc
        _ = a j*(x i*b i+x j*b j+x l*b l+x k*b k) -
            b j*(x i*a i+x j*a j+x l*a l+x k*a k) +
            x i*(a i*b j-a j*b i)-x l*(a j*b l-a l*b j) := by ring
        _ = 0 := by rw [hxy,hxx,hz,hjl0]; ring
    exact (mul_eq_zero.mp ht).resolve_left (ne_of_gt (hx k))
  have hlk0 : a l*b k-a k*b l=0 := by
    have ht : x k*(a l*b k-a k*b l)=0 := by
      calc
        _ = a l*(x i*b i+x j*b j+x l*b l+x k*b k) -
            b l*(x i*a i+x j*a j+x l*a l+x k*a k) +
            x i*(a i*b l-a l*b i)+x j*(a j*b l-a l*b j) := by ring
        _ = 0 := by rw [hxy,hxx,hil0,hjl0]; ring
    exact (mul_eq_zero.mp ht).resolve_left (ne_of_gt (hx k))
  have hset : ({i,j,l,k} : Finset (Fin 4))=Finset.univ :=
    four_indices_univ i j l k hij hil hik hjl hjk hlk
  have hall (z : Fin 4) : z=i ∨ z=j ∨ z=l ∨ z=k := by
    have hz : z∈({i,j,l,k}:Finset (Fin 4)) := by rw [hset]; simp
    simpa using hz
  have hji0 : a j*b i-a i*b j=0 := by linarith only [hz]
  have hli0 : a l*b i-a i*b l=0 := by linarith only [hil0]
  have hki0 : a k*b i-a i*b k=0 := by linarith only [hik0]
  have hlj0 : a l*b j-a j*b l=0 := by linarith only [hjl0]
  have hkj0 : a k*b j-a j*b k=0 := by linarith only [hjk0]
  have hkl0 : a k*b l-a l*b k=0 := by linarith only [hlk0]
  have hzero (p q : Fin 4) : a p*b q-a q*b p=0 := by
    rcases hall p with rfl | rfl | rfl | rfl <;>
    rcases hall q with rfl | rfl | rfl | rfl <;>
      first | exact hz | exact hil0 | exact hik0 | exact hjl0 | exact hjk0 | exact hlk0
            | exact hji0 | exact hli0 | exact hki0 | exact hlj0 | exact hkj0 | exact hkl0
            | ring
  exact hind (hzero 0 1)
