import AFTD.Prelude
import AFTD.Kb.Tcs.IsOneStronglyEuclidean

/-!
# ose_one_strong_chord_distance_identity

Topic: algorithms   Node: d802cdc47562

Provenance: helper lemma. One-point realization for OP-1304 and the squared-distance identity along a Hilbert segment.

For four points in the same one-point augmentation of a one-strongly Euclidean set, if one lies strictly between two others in metric distance, the fourth point's squared distances to that chord satisfy the weighted segment identity.
-/

open EuclideanGeometry

theorem ose_one_strong_chord_distance_identity {X : Type*} [MetricSpace X] {U : Set X} (hU : IsOneStronglyEuclidean U)
    (e a b c p : X) (ha : a ∈ U ∪ {e}) (hb : b ∈ U ∪ {e}) (hc : c ∈ U ∪ {e})
    (hp : p ∈ U ∪ {e}) (hbp : 0 < dist b p) (hcp : 0 < dist c p)
    (hseg : dist b c = dist b p + dist c p) :
    dist a b ^ 2 * dist c p + dist a c ^ 2 * dist b p =
      dist b c * (dist a p ^ 2 + dist b p * dist c p) := by
  obtain ⟨H, _, _, _, f, hf⟩ := hU e
  let lift (v : X) (hv : v ∈ U ∪ {e}) := f ⟨v,hv⟩
  have hd (v w : X) (hv : v ∈ U ∪ {e}) (hw : w ∈ U ∪ {e}) :
      dist (lift v hv) (lift w hw) = dist v w := hf.dist_eq _ _
  have hb' : lift b hb ≠ lift p hp := dist_pos.mp (by rwa [hd])
  have hc' : lift c hc ≠ lift p hp := dist_pos.mp (by rwa [hd])
  have ang := (dist_eq_add_dist_iff_angle_eq_pi hb' hc').mp (by simpa only [hd] using hseg)
  simpa only [hd] using dist_sq_mul_dist_add_dist_sq_mul_dist
    (lift a ha) (lift b hb) (lift c hc) (lift p hp) ang
