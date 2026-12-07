import AFTD.Prelude

/-!
# weighted_priority_allocation

Topic: fair_division   Node: 3110b9171a33

Provenance: formalization of a published result. Source: arXiv:2612.05266 Algorithm 1

Given numbers of agents and goods p, m : ℕ (implicit), a proof hp : 0 < p, a real threshold a : ℝ, weights w : Fin p → ℝ, and valuations v : Fin p → Fin m → ℝ, weighted_priority_allocation is the total allocation function Fin m → Fin p (Algorithm 1 of arXiv:2612.05266) that sequentially processes goods t = 0, ..., m-1. Maintaining active set S ⊆ Fin p (initially all agents) and accumulated utilities u (initially 0), each good t is assigned to agent j: if G = {i ∈ S | a ≤ v(i, t)} is nonempty, j = max G; else if S is nonempty, j = min {i ∈ S | w(i) * v(i, t) = max_{k ∈ S} w(k) * v(k, t)}; else if all agents are deactivated (S = ∅), fallback assigns j = ⟨0, hp⟩. Then u(j) increases by v(j, t), and j is deactivated from S if a ≤ u(j).
-/

/-- The online allocation produced by the weighted-priority threshold algorithm (Algorithm 1 of arXiv:2612.05266). -/
noncomputable def weighted_priority_allocation {p m : ℕ} (hp : 0 < p) (a : ℝ) (w : Fin p → ℝ)
    (v : Fin p → Fin m → ℝ) : Fin m → Fin p :=
  let step (v_col : Fin p → ℝ) (st : Finset (Fin p) × (Fin p → ℝ)) :
      Fin p × (Finset (Fin p) × (Fin p → ℝ)) :=
    let S := st.1
    let u := st.2
    let j : Fin p :=
      let G : Finset (Fin p) := S.filter (fun i => a ≤ v_col i)
      if hG : G.Nonempty then
        G.max' hG
      else if hS : S.Nonempty then
        let maxVal : Finset ℝ := S.image (fun i => w i * v_col i)
        have hmax : maxVal.Nonempty := hS.image _
        let M : Finset (Fin p) := S.filter (fun i => w i * v_col i = maxVal.max' hmax)
        have hM : M.Nonempty := by
          obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp (maxVal.max'_mem hmax)
          exact ⟨x, Finset.mem_filter.mpr ⟨hx, heq⟩⟩
        M.min' hM
      else
        ⟨0, hp⟩
    let u' : Fin p → ℝ := Function.update u j (u j + v_col j)
    let S' : Finset (Fin p) := if j ∈ S ∧ a ≤ u' j then S.erase j else S
    (j, (S', u'))
  let rec states : ℕ → Finset (Fin p) × (Fin p → ℝ)
    | 0 => (Finset.univ, fun _ => 0)
    | t + 1 =>
      if ht : t < m then
        (step (fun i => v i ⟨t, ht⟩) (states t)).2
      else
        states t
  fun t => (step (fun i => v i t) (states t.1)).1
