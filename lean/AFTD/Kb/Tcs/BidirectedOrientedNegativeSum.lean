import AFTD.Prelude

/-!
# bidirected_oriented_negative_sum

Topic: graphs   Node: dafb3b601889

Provenance: original. Related work: AFTD OP-3190 and OP-3234. Chen and Fan, Bidirected trails and integral flows on bidirected graphs, Theorems 1.2–1.3, https://doi.org/10.1016/j.disc.2026.115148. Echeverría and Henderschedt, Appendix A, https://arxiv.org/html/2612.06685v1.

For an implicit edge type E with a Fintype E instance, take in order two functions srcOut,tgtOut:E→Bool and an assignment f:E→ℤ. True means outward. Return the integer sum over all inhabitants of E, using Finset.univ. Each edge contributes f(e) if both end flags are true, −f(e) if both are false, and zero if the end flags differ. There is no vertex parameter or edge-subset parameter.
-/

def bidirected_oriented_negative_sum {E : Type*} [Fintype E] (srcOut tgtOut : E → Bool) (f : E → ℤ) : ℤ := ∑ e, if srcOut e = tgtOut e then (if srcOut e then f e else -f e) else 0
