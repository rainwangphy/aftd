import AFTD.Prelude

/-!
# coloring_profile_output

Topic: information   Node: 9f4ed50fbaee

Provenance: formalization of a published result. Source: scout/2612-27023-capacity-and-reconstructibility-of-coloring-channels.md:218

Given a type α with decidable equality, a list calI of finite subsets of α (representing a coloring profile), and a list w of elements of α, coloring_profile_output calI w is the list of lists obtained by filtering w by each finite subset in calI.
-/

/-- The joint output of a coloring profile on a word, given by the tuple of colored subsequences. -/
def coloring_profile_output {α : Type*} [DecidableEq α] (calI : List (Finset α)) (w : List α) : List (List α) := calI.map (fun I => w.filter (· ∈ I))
