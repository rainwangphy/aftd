import AFTD.Prelude
import AFTD.Kb.Tcs.OseOneStrongChordDistanceIdentity
import AFTD.Kb.Tcs.IsOneStronglyEuclidean

/-!
# ose_l1_product_one_strong_card_le_two

Topic: algorithms   Node: 6a672e18fb85

Provenance: original. Related work: Related work: arXiv:2611.08546, sections 1.1 and 2; OP-1304. The product restriction is derived here.

In the full Cartesian product of two metric spaces with the sum of their distances, if each factor has at least two points then every one-strongly Euclidean subset has extended cardinality at most two, including for infinite factors.
-/

namespace OSEProduct

private theorem strict_chord (A B p q S : ℝ) (hp : 0<p) (hq : 0<q)
    (hA : 0≤A) (hB : 0≤B) (hd : |A-B| < p+q)
    (heq : A^2*q+B^2*p = (p+q)*(S^2+p*q)) :
    (p+q)*S < q*A+p*B := by
  have hsq : (A-B)^2 < (p+q)^2 := by
    simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mpr hd
  have hid : (q*A+p*B)^2 - ((p+q)*S)^2 = p*q*((p+q)^2-(A-B)^2) := by
    linear_combination (p+q)*heq
  have hpos := mul_pos (mul_pos hp hq) (sub_pos.mpr hsq)
  have hr : 0≤q*A+p*B := by positivity
  nlinarith only [hid,hpos,hr, sq_nonneg ((p+q)*S-(q*A+p*B)),
    abs_le.mp (le_of_lt hd)]

abbrev P (Y Z : Type*) := WithLp 1 (Y × Z)
variable {Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

private theorem sum_dist (a b : P Y Z) : dist a b = dist a.fst b.fst + dist a.snd b.snd := by
  simpa using WithLp.prod_dist_eq_add (p := 1) (by norm_num) a b

private theorem mixed {U : Set (P Y Z)} (hU : IsOneStronglyEuclidean U)
    (a c b : P Y Z) (ha : a ∈ U) (hc : c ∈ U) (hb : b ∈ U)
    (h₁ : a.fst ≠ c.fst) (h₂ : a.snd ≠ c.snd) :
    dist a c ≤ |dist b a - dist b c| := by
  let x : P Y Z := WithLp.toLp 1 (c.fst,a.snd)
  let y : P Y Z := WithLp.toLp 1 (a.fst,c.snd)
  let p := dist a.fst c.fst
  let q := dist a.snd c.snd
  have hp : 0<p := dist_pos.mpr h₁
  have hq : 0<q := dist_pos.mpr h₂
  have hD : dist a c = p+q := sum_dist _ _
  have hax : dist a x = p := by simp [sum_dist,x,p]
  have hcx : dist c x = q := by simp [sum_dist,x,q,dist_comm]
  have hay : dist a y = q := by simp [sum_dist,y,q]
  have hcy : dist c y = p := by simp [sum_dist,y,p,dist_comm]
  have hsum : dist b x + dist b y = dist b a + dist b c := by
    simp only [sum_dist]; dsimp [x,y]; ring
  rw [hD]
  by_contra! hd
  have hx := ose_one_strong_chord_distance_identity hU x b a c x (Or.inl hb) (Or.inl ha) (Or.inl hc) (Or.inr rfl)
    (hax.symm ▸ hp) (hcx.symm ▸ hq) (by rw [hD,hax,hcx])
  have hy := ose_one_strong_chord_distance_identity hU y b a c y (Or.inl hb) (Or.inl ha) (Or.inl hc) (Or.inr rfl)
    (hay.symm ▸ hq) (hcy.symm ▸ hp) (by rw [hD,hay,hcy,add_comm])
  rw [hax,hcx,hD] at hx
  rw [hay,hcy,hD,add_comm p q] at hy
  have hx' := strict_chord _ _ p q _ hp hq dist_nonneg dist_nonneg hd hx
  have hy' := strict_chord _ _ q p _ hq hp dist_nonneg dist_nonneg (by rwa [add_comm]) hy
  linarith only [hx',hy',show (p+q)*(dist b x + dist b y) = _ from congrArg ((p+q)*·) hsum]

private theorem fork {X : Type*} [MetricSpace X] {U : Set X} (hU : IsOneStronglyEuclidean U)
    (a b c x : X) (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hab : a ≠ b)
    (hbx : 0 < dist x b) (hax : dist a x = dist a b + dist x b)
    (hcx : dist c x = dist c b + dist x b) :
    dist c a ≤ |dist a b - dist c b| := by
  have h := ose_one_strong_chord_distance_identity hU x c a x b (Or.inl hc) (Or.inl ha) (Or.inr rfl) (Or.inl hb)
    (dist_pos.mpr hab) hbx hax
  rw [hax,hcx] at h
  have hprod : dist x b * ((dist c a)^2 - (dist a b - dist c b)^2) = 0 := by
    linear_combination h
  have heq := (mul_eq_zero.mp hprod).resolve_left hbx.ne'
  apply (sq_le_sq₀ dist_nonneg (abs_nonneg _)).mp
  rw [sq_abs]
  linarith only [heq]

private theorem diameter_fork {U : Set (P Y Z)} (hU : IsOneStronglyEuclidean U)
    (a b c : P Y Z) (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (hab : a ≠ b) (hbc : b ≠ c)
    (hA : dist a b ≤ dist a c) (hB : dist b c ≤ dist a c)
    (x : P Y Z) (hx : 0 < dist x b)
    (hax : dist a x = dist a b + dist x b)
    (hcx : dist c x = dist c b + dist x b) : False := by
  have h := fork hU a b c x ha hb hc hab hx hax hcx
  rw [dist_comm c a,dist_comm c b] at h
  have hsmall : |dist a b-dist b c| < dist a c := abs_lt.mpr
    ⟨by linarith [dist_pos.mpr hab],by linarith [dist_pos.mpr hbc]⟩
  exact (not_lt_of_ge h) hsmall

private theorem diameter_impossible [Nontrivial Y] [Nontrivial Z]
    {U : Set (P Y Z)} (hU : IsOneStronglyEuclidean U)
    (a b c : P Y Z) (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hab : a ≠ b) (hbc : b ≠ c)
    (hA : dist a b ≤ dist a c) (hB : dist b c ≤ dist a c) : False := by
  have pure : a.fst = c.fst ∨ a.snd = c.snd := by
    by_contra! h
    have bad := mixed hU a c b ha hc hb h.1 h.2
    rw [dist_comm b a] at bad
    exact (not_lt_of_ge bad) (abs_lt.mpr
      ⟨by linarith [dist_pos.mpr hab],by linarith [dist_pos.mpr hbc]⟩)
  have align :
      (a.fst ≠ b.fst ∧ a.snd ≠ b.snd) ∨ (b.fst ≠ c.fst ∧ b.snd ≠ c.snd) →
      dist a b + dist b c ≤ dist a c := by
    rintro (h|h)
    · have hl := mixed hU a b c ha hb hc h.1 h.2
      rw [dist_comm c a,dist_comm c b,abs_of_nonneg (sub_nonneg.mpr hB)] at hl
      linarith
    · have hl := mixed hU b c a hb hc ha h.1 h.2
      rw [abs_of_nonpos (sub_nonpos.mpr hA)] at hl
      linarith
  have hac : a ≠ c := by
    rintro rfl
    simp at hA
    exact hab hA
  rcases pure with h|h
  · have same : a.fst = b.fst := by
      by_contra hn
      have hm : (a.fst ≠ b.fst ∧ a.snd ≠ b.snd) ∨ (b.fst ≠ c.fst ∧ b.snd ≠ c.snd) := by
        by_cases h' : a.snd = b.snd
        · right
          exact ⟨by simpa only [←h] using Ne.symm hn,fun h'' =>
            hac (((WithLp.equiv 1 _).injective (Prod.ext h (h'.trans h''))))⟩
        · exact Or.inl ⟨hn,h'⟩
      have hh := align hm
      simp only [sum_dist,←h,dist_self,zero_add,dist_comm b.fst a.fst] at hh
      linarith [dist_triangle a.snd b.snd c.snd,dist_pos.mpr hn]
    obtain ⟨i,hi⟩ := exists_ne b.fst
    let x : P Y Z := WithLp.toLp 1 (i,b.snd)
    apply diameter_fork hU a b c ha hb hc hab hbc hA hB x
    · simpa [sum_dist,x] using dist_pos.mpr hi
    · simp [sum_dist,x,same,dist_comm,add_comm]
    · simp [sum_dist,x,←h,same,dist_comm,add_comm]
  · have same : a.snd = b.snd := by
      by_contra hn
      have hm : (a.fst ≠ b.fst ∧ a.snd ≠ b.snd) ∨ (b.fst ≠ c.fst ∧ b.snd ≠ c.snd) := by
        by_cases h' : a.fst = b.fst
        · right
          exact ⟨fun h'' => hac (((WithLp.equiv 1 _).injective (Prod.ext (h'.trans h'') h))),
            by simpa only [←h] using Ne.symm hn⟩
        · exact Or.inl ⟨h',hn⟩
      have hh := align hm
      simp only [sum_dist,←h,dist_self,add_zero,dist_comm b.snd a.snd] at hh
      linarith [dist_triangle a.fst b.fst c.fst,dist_pos.mpr hn]
    obtain ⟨j,hj⟩ := exists_ne b.snd
    let x : P Y Z := WithLp.toLp 1 (b.fst,j)
    apply diameter_fork hU a b c ha hb hc hab hbc hA hB x
    · simpa [sum_dist,x] using dist_pos.mpr hj
    · simp [sum_dist,x,same,dist_comm,add_comm]
    · simp [sum_dist,x,←h,same,dist_comm,add_comm]

private theorem no_triple [Nontrivial Y] [Nontrivial Z]
    {U : Set (P Y Z)} (hU : IsOneStronglyEuclidean U) (a b c : P Y Z)
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    False := by
  by_cases h₁ : dist a b ≤ dist a c
  · by_cases h₂ : dist b c ≤ dist a c
    · exact diameter_impossible hU a b c ha hb hc hab hbc h₁ h₂
    · exact diameter_impossible hU b a c hb ha hc hab.symm hac
        (by rw [dist_comm b a]; linarith) (by linarith)
  · by_cases h₂ : dist a b ≤ dist b c
    · exact diameter_impossible hU b a c hb ha hc hab.symm hac
        (by rwa [dist_comm b a]) (by linarith)
    · exact diameter_impossible hU a c b ha hc hb hac hbc.symm
        (by linarith) (by rw [dist_comm c b]; linarith)
end OSEProduct

theorem ose_l1_product_one_strong_card_le_two
    {Y Z : Type*} [MetricSpace Y] [MetricSpace Z] [Nontrivial Y] [Nontrivial Z]
    (U : Set (WithLp 1 (Y × Z))) (hU : IsOneStronglyEuclidean U) : U.encard ≤ 2 := by
  classical
  by_cases h : 1 < U.encard
  · obtain ⟨a,b,ha,hb,hab⟩ := Set.one_lt_encard_iff.mp h
    have sub : U ⊆ ({a,b} : Set _) := by
      intro c hc
      by_contra hn
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hn
      exact OSEProduct.no_triple hU a b c ha hb hc hab (Ne.symm hn.2) (Ne.symm hn.1)
    exact (Set.encard_mono sub).trans (Set.encard_pair hab).le
  · exact (le_of_not_gt h).trans (by decide)
