import AFTD.Prelude

/-!
# coloring_profile_trace_count

Topic: information   Node: dc6a4ec3379b

Provenance: formalization of a published result. Source: arXiv:2612.27023, Capacity and Reconstructibility of Coloring Channels, Section II and Section IV

For an implicit natural number q, a finite set F : Finset (Finset (Fin q)), and a natural number n, coloring_profile_trace_count F n is defined as the cardinality of the image of Finset.univ under the map sending each word w : Fin n → Fin q to the function on (I : F) given by (List.ofFn w).filter (fun x => x ∈ (I : Finset (Fin q))).
-/

/-- The number of distinct tuples of subsequences retained by the members of a coloring profile F from length-n words. -/
def coloring_profile_trace_count {q : ℕ} (F : Finset (Finset (Fin q))) (n : ℕ) : ℕ := ((Finset.univ : Finset (Fin n → Fin q)).image (fun w => fun (I : F) => (List.ofFn w).filter (fun x => x ∈ (I : Finset (Fin q))))).card
