import AFTD.Prelude

/-!
# ordinal_ef1_step_recourse

Topic: fair_division   Node: 5709cf70f428

Provenance: helper lemma. step towards ordinal_ef1_batch_recourse_tight

For an insertion map f : Fin m ↪o Fin m' (old goods into the new ranking) and owner words x on the old goods and y on the new ranking, the step recourse is the number of old goods whose owner changes, i.e. the number of indices i with y (f i) ≠ x i. This is exactly the quantity summed over steps in ordinal_ef1_batch_recourse_tight.
-/

/-- Number of old goods whose owner changes in one insertion step. -/
def ordinal_ef1_step_recourse {n m m' : ℕ} (f : Fin m ↪o Fin m')
    (x : Fin m → Fin n) (y : Fin m' → Fin n) : ℕ := (Finset.univ.filter (fun i : Fin m => y (f i) ≠ x i)).card
