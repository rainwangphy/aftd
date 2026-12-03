import AFTD.Prelude

/-!
# simple_walk_mean_hit

Topic: graphs   Node: 2466703de92c

Provenance: formalization of a published result. Source: Palacios, Tamura, Wiberg and Petojević, The hitting time index: bounds, a sharp threshold, the proof of a conjecture and the disproof of another conjecture, §§1 and 3 after Table 1, https://arxiv.org/html/2611.34295v1.

For any finite type V with Fintype V, simple graph G on V and vertices u and t, define a rational number as follows. Make a square rational matrix M with target row t equal to the t-th identity row. In every other row i the diagonal is deg(i), and off the diagonal the entry is −1 on edges and zero elsewhere. Make the rational vector d equal to zero at t and deg(i) elsewhere. Return the u-th entry of M⁻¹ times d, using Mathlib's total inverse. On connected graphs this is the expected time to first hit t from u under simple random walk.
-/

noncomputable def simple_walk_mean_hit {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u t : V) : ℚ := by
  classical
  let M : Matrix V V ℚ := fun i j =>
    if i = t then (if i = j then 1 else 0)
    else if i = j then (G.degree i : ℚ) else if G.Adj i j then -1 else 0
  exact (M⁻¹.mulVec (fun i => if i = t then 0 else (G.degree i : ℚ))) u
