import AFTD.Prelude

/-!
# parallel_list_next_start

Topic: approximation   Node: 4568348622e4

Provenance: formalization of a published result. Source: von Aspern, Schulz and Vairo, arXiv:2611.30731, §§4.2–4.3, LP (8) and Lemma 4. https://arxiv.org/html/2611.30731v1

Start with a sorted list of m zero machine loads. For each real length in the given list, add it to the smallest current load and sort the loads again. Return the smallest final load, or zero if m is zero. This is the start time of the next job under list scheduling when the lengths are nonnegative.
-/

noncomputable def parallel_list_next_start (m : ℕ) (p : List ℝ) : ℝ :=
  let loads := p.foldl (fun (loads : List ℝ) (x : ℝ) =>
    match loads with
    | [] => []
    | l :: ls => ((l + x) :: ls).mergeSort (· ≤ ·)) (List.replicate m 0)
  loads.headD 0
