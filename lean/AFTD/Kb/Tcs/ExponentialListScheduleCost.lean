import AFTD.Prelude
import AFTD.Kb.Tcs.ParallelListNextStart

/-!
# exponential_list_schedule_cost

Topic: approximation   Node: 9787b10bbe1b

Provenance: formalization of a published result. Source: von Aspern, Schulz and Vairo, arXiv:2611.30731, §§4.2–4.3, LP (8) and Lemma 4. https://arxiv.org/html/2611.30731v1

Under the finite product measure of exponential job lengths with rate vector r, integrate the weighted completion cost of list scheduling in job-index order. The integrand is the sum over j of w_j times the quantity p_j + parallel_list_next_start(m, first j realized lengths). With positive rates and a positive machine count this is the expected total weighted completion time on m identical machines.
-/

noncomputable def exponential_list_schedule_cost (m n : ℕ) (r w : Fin n → ℝ) : ℝ :=
  MeasureTheory.integral (MeasureTheory.Measure.pi (fun j => ProbabilityTheory.expMeasure (r j)))
    (fun p : Fin n → ℝ => ∑ j : Fin n, w j * (p j + parallel_list_next_start m ((List.ofFn p).take j.val)))
