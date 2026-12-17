import AFTD.Prelude
import AFTD.Kb.Tcs.BilinearAATScheme

/-!
# trivial_1x1_aat_scheme

Topic: algebraic_complexity   Node: d24d6078c226

Provenance: original. Related work: folklore

For a commutative ring R, trivial_1x1_aat_scheme R is the BilinearAATScheme 1 0 1 R with 0 general products, 1 self-transpose product with all-ones matrix w 0 = 1, and output coefficient γ 0 0 0 = 1.
-/

/-- The canonical trivial 1x1 block bilinear scheme for A Aᵀ using 0 general products and 1 self-transpose product. -/
def trivial_1x1_aat_scheme (R : Type*) [CommRing R] : BilinearAATScheme 1 0 1 R where
  u := fun t => Fin.elim0 t
  v := fun t => Fin.elim0 t
  w := fun _ _ _ => 1
  α := fun _ _ t => Fin.elim0 t
  β := fun _ _ t => Fin.elim0 t
  γ := fun _ _ _ => 1
