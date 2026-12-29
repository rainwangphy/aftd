import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrTwoSizesCrossingBound
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_one_high_level_delay

Topic: social_choice   Node: d70dce62835c

Provenance: original. Related work: OP-22, IN-3380, experiment 91929. Adapts the star construction and weighted inequalities behind ejr_linear_pooled_delay to a varying number of voters, with the single high level one above the integer ratio of committee sizes. Compare ejr_high_reserve_completion and arXiv:2302.01989, Propositions 7–8. This is a limitation of pooling with the indicated lower reserves. The EJR committees are feasible.

For every integer t ≥ 11, some approval profile on 60t voters admits nested EJR committees at sizes 6 and 6t and has no cohesive group at size 6t above level t+1. Suppose a candidate set W contains a set U of at most six satisfying all JR requirements for size six. Write h for each voter’s hits in W. Give the voters nonnegative rational credits totaling at most 6t minus the size of W, retaining at least (t−h)/(10t) for each voter with h<t. Suppose that in every (t+1)-cohesive group at size 6t where all h<t+1, the sum of each voter’s credit divided by t+1−h is at least one. Then twice the size of W exceeds t+1.
-/

namespace EJRStar
open Finset
noncomputable section


private abbrev Pt := Fin 11
private abbrev V (t : ℕ) := Fin (60*t)

private lemma edgeFamily : ∃ F : Finset (Finset Pt), F = powersetCard 2 univ := ⟨_,rfl⟩
private def geoEdges : Finset (Finset Pt) := edgeFamily.choose
private lemma edges_eq : geoEdges = powersetCard 2 (univ : Finset Pt) := edgeFamily.choose_spec

private def geoCopies (t : ℕ) (F : Finset (Finset Pt)) :=
  F ×ˢ (univ : Finset (Fin (t+1)))

private lemma geoCopies_card (t : ℕ) (F : Finset (Finset Pt)) :
    (geoCopies t F).card = F.card * (t+1) := by
  rw [geoCopies,card_product,card_univ,Fintype.card_fin]

private lemma geoLift {X Y : Type} [Fintype Y] (B : Finset X) (y : Y)
    (sz : B.card ≤ Fintype.card Y) : ∃ f : X → Y, Set.InjOn f ↑B := by
  classical
  obtain ⟨e⟩ : Nonempty (↥B ↪ Y) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe]; exact sz)
  refine ⟨fun x => if hx : x ∈ B then e ⟨x,hx⟩ else y,?_⟩
  intro x hx z hz eq
  change x ∈ B at hx
  change z ∈ B at hz
  simp only [dif_pos hx,dif_pos hz] at eq
  exact congrArg Subtype.val (e.injective eq)

private lemma geoExists {t : ℕ} (ht : 11 ≤ t) :
    ∃ f : Finset Pt × Fin (t+1) → V t, Set.InjOn f ↑(geoCopies t geoEdges) := by
  apply geoLift _ (⟨0,by omega⟩ : V t)
  have count : geoEdges.card = 55 := by
    rw [edges_eq,card_powersetCard,card_univ,Fintype.card_fin,Nat.choose_two_right]
  rw [geoCopies_card,count,Fintype.card_fin]
  omega

private def geoCode {t : ℕ} (ht : 11 ≤ t) : Finset Pt × Fin (t+1) → V t :=
  (geoExists ht).choose

private lemma geoInj {t : ℕ} (ht : 11 ≤ t) {F : Finset (Finset Pt)} (sub : F ⊆ geoEdges) :
    Set.InjOn (geoCode ht) ↑(geoCopies t F) := by
  have inc : geoCopies t F ⊆ geoCopies t geoEdges := product_subset_product_left sub
  exact (geoExists ht).choose_spec.mono (coe_subset.mpr inc)

private def active (t : ℕ) : Finset (V t) :=
  if ht : 11 ≤ t then (geoCopies t geoEdges).image (geoCode ht) else ∅

private def star {t : ℕ} (i : Pt) : Finset (V t) :=
  if ht : 11 ≤ t then
    (geoCopies t (geoEdges.filter fun e => i ∈ e)).image (geoCode ht)
  else ∅

private lemma star_size {t : ℕ} (ht : 11 ≤ t) (i : Pt) :
    (star (t:=t) i).card = 10*(t+1) := by
  have sub : (geoEdges.filter fun e => i ∈ e) ⊆ geoEdges := filter_subset _ _
  have count : (geoEdges.filter fun e => i ∈ e).card = 10 := by
    have eq : (geoEdges.filter fun e => i ∈ e) =
        (geoEdges.filter fun e => ({i} : Finset Pt) ⊆ e) := by
      ext e
      simp only [mem_filter,singleton_subset_iff]
    rw [eq,edges_eq,card_filter_powersetCard_subset ({i} : Finset Pt) univ 2 (subset_univ _)
      (by rw [card_singleton]; decide),card_univ,Fintype.card_fin,card_singleton]
    decide
  rw [star,dif_pos ht,card_image_of_injOn (geoInj ht sub),geoCopies_card,count]

private lemma star_sub {t : ℕ} (ht : 11 ≤ t) (i : Pt) : star i ⊆ active t := by
  rw [star,dif_pos ht,active,dif_pos ht]
  exact image_subset_image (product_subset_product_left (filter_subset _ _))

private lemma geoMem {t : ℕ} (ht : 11 ≤ t) {z : Finset Pt × Fin (t+1)}
    (hz : z ∈ geoCopies t geoEdges) (i : Pt) : geoCode ht z ∈ star i ↔ i ∈ z.1 := by
  rw [star,dif_pos ht]
  have sub : (geoEdges.filter fun e => i ∈ e) ⊆ geoEdges := filter_subset _ _
  have inc : geoCopies t (geoEdges.filter fun e => i ∈ e) ⊆ geoCopies t geoEdges :=
    product_subset_product_left sub
  constructor
  · intro h
    obtain ⟨x,hx,eq⟩ := mem_image.mp h
    have same : x = z := geoInj ht (show geoEdges ⊆ geoEdges from Subset.rfl) (inc hx) hz eq
    rw [← same]
    exact (mem_filter.mp (mem_product.mp hx).1).2
  · intro h
    exact mem_image_of_mem _ (mem_product.mpr
      ⟨mem_filter.mpr ⟨(mem_product.mp hz).1,h⟩,mem_univ _⟩)

private lemma degree {t : ℕ} (ht : 11 ≤ t) (v : V t) (hv : v ∈ active t) :
    (univ.filter (fun i => v ∈ star i)).card = 2 := by
  rw [active,dif_pos ht] at hv
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
  have eq : (univ.filter fun i => geoCode ht z ∈ star i) = z.1 := by
    ext i
    simp only [mem_filter,mem_univ,true_and,geoMem ht hz]
  rw [eq]
  have ze : z.1 ∈ geoEdges := (mem_product.mp hz).1
  rw [edges_eq] at ze
  exact (mem_powersetCard.mp ze).2

private lemma avoid {t : ℕ} (ht : 11 ≤ t) (S : Finset Pt) (hs : S.card ≤ 6) :
    ∃ G ⊆ active t, G.card = 10*t ∧ ∀ v ∈ G, ∀ i ∈ S, v ∉ star i := by
  have enough : 5 ≤ (Sᶜ).card := by rw [card_compl,Fintype.card_fin]; omega
  obtain ⟨T,sub,ct⟩ := exists_subset_card_eq enough
  let F := T.powersetCard 2
  have inc : F ⊆ geoEdges := by rw [edges_eq]; exact powersetCard_mono (subset_univ T)
  have size : F.card = 10 := by
    change (T.powersetCard 2).card = 10
    rw [card_powersetCard,ct,Nat.choose_two_right]
  have many : 10*t ≤ ((geoCopies t F).image (geoCode ht)).card := by
    rw [card_image_of_injOn (geoInj ht inc),geoCopies_card,size]
    omega
  obtain ⟨G,hG,cG⟩ := exists_subset_card_eq many
  have into : geoCopies t F ⊆ geoCopies t geoEdges := product_subset_product_left inc
  refine ⟨G,?_,cG,?_⟩
  · rw [active,dif_pos ht]
    exact hG.trans (image_subset_image into)
  intro v hv i hi h
  obtain ⟨z,hz,rfl⟩ := mem_image.mp (hG hv)
  have iz := (geoMem ht (into hz) i).mp h
  have it : i ∈ T := (mem_powersetCard.mp (mem_product.mp hz).1).1 iz
  exact (mem_compl.mp (sub it)) hi


private def M (t : ℕ) := Fintype.card ((Pt × Fin (t+1)) ⊕ Finset (V t))
private abbrev Seat (t : ℕ) := Fin (M t)

private def sbCode (t : ℕ) : ((Pt × Fin (t+1)) ⊕ Finset (V t)) ≃ Seat t :=
  Fintype.equivFin _

variable {t : ℕ}

private def roots (i : Pt) : Finset (Seat t) :=
  univ.image fun j : Fin (t+1) => sbCode t (.inl (i,j))

private def extras (t : ℕ) : Finset (Seat t) :=
  univ.image fun G : Finset (V t) => sbCode t (.inr G)

private def supp (c : Seat t) : Finset (V t) :=
  match (sbCode t).symm c with
  | .inl (i,_) => star i
  | .inr G => if G.card = 10*t ∧ G ⊆ active t then G else ∅

private def A (t : ℕ) (v : V t) : Finset (Seat t) :=
  univ.filter fun c : Seat t => v ∈ supp c

private def hits (W : Finset (Seat t)) (v : V t) := (A t v ∩ W).card

private def sbOwner (c : Seat t) : Pt :=
  match (sbCode t).symm c with
  | .inl (i,_) => i
  | .inr _ => 0

private lemma sbExtra (c : Seat t) (hc : c ∈ extras t) :
    (supp c).card ≤ 10*t ∧ supp c ⊆ active t := by
  rw [extras, mem_image] at hc
  obtain ⟨G,_,rfl⟩ := hc
  simp only [supp, Equiv.symm_apply_apply]
  split
  · rename_i h
    exact ⟨h.1.le,h.2⟩
  · simp

private lemma extra_size (c : Seat t) (hc : c ∈ extras t) : (supp c).card ≤ 10*t :=
  (sbExtra c hc).1

private lemma tag (c : Seat t) : c ∈ extras t ∨ ∃ i : Pt, c ∈ roots i := by
  obtain ⟨z,rfl⟩ := (sbCode t).surjective c
  rcases z with ⟨i,j⟩ | G
  · right
    refine ⟨i, ?_⟩
    rw [roots, mem_image]
    exact ⟨j,mem_univ _,rfl⟩
  · left
    rw [extras, mem_image]
    exact ⟨G,mem_univ _,rfl⟩

private lemma root_supp {c : Seat t} {i : Pt} (h : c ∈ roots i) : supp c = star i := by
  rw [roots, mem_image] at h
  obtain ⟨j,_,rfl⟩ := h
  simp only [supp, Equiv.symm_apply_apply]

private lemma root_extra {c : Seat t} {i : Pt} (h : c ∈ roots i) : c ∉ extras t := by
  intro hx
  rw [roots, mem_image] at h
  rw [extras, mem_image] at hx
  obtain ⟨j,_,hj⟩ := h
  obtain ⟨G,_,hg⟩ := hx
  have eq := (sbCode t).injective (hj.trans hg.symm)
  cases eq

private lemma sbOwner_root {c : Seat t} {i : Pt} (h : c ∈ roots i) : sbOwner c = i := by
  rw [roots, mem_image] at h
  obtain ⟨j,_,rfl⟩ := h
  simp only [sbOwner, Equiv.symm_apply_apply]

private lemma root_unique {c : Seat t} {i j : Pt} (h : c ∈ roots i) (k : c ∈ roots j) :
    i = j := (sbOwner_root h).symm.trans (sbOwner_root k)

private lemma outside (v : V t) (nv : v ∉ active t) (ht : 11 ≤ t) (W : Finset (Seat t)) :
    hits W v = 0 := by
  unfold hits
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro c hc
  have hv : v ∈ supp c := (mem_filter.mp (mem_inter.mp hc).1).2
  apply nv
  rcases tag c with hx | ⟨i,hi⟩
  · exact (sbExtra c hx).2 hv
  · rw [root_supp hi] at hv
    exact star_sub ht i hv

private lemma star_co (ht : 11 ≤ t) (i : Pt) :
    is_ejr_cohesive_group (A t) (6*t) (t+1) (star i) := by
  constructor
  · rw [star_size ht]
    exact le_of_eq (by ring)
  have inj : Function.Injective (fun j : Fin (t+1) => sbCode t (.inl (i,j))) := by
    intro j k e
    simpa using (sbCode t).injective e
  have size : (roots (t := t) i).card = t+1 := by
    rw [roots, card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  refine size.ge.trans (card_le_card ?_)
  intro c hc
  refine mem_filter.mpr ⟨mem_univ _, fun v hv => ?_⟩
  rw [A, mem_filter, root_supp hc]
  exact ⟨mem_univ _,hv⟩

private lemma force (ht : 11 ≤ t) (U : Finset (Seat t)) (sz : U.card ≤ 6)
    (jr : ∀ G, is_ejr_cohesive_group (A t) 6 1 G → ∃ v ∈ G, 1 ≤ (A t v ∩ U).card) :
    0 < (extras t ∩ U).card := by
  let S : Finset Pt := U.image sbOwner
  have hs : S.card ≤ 6 := card_image_le.trans sz
  obtain ⟨G,hg,ng,miss⟩ := avoid ht S hs
  let a : Seat t := sbCode t (.inr G)
  have ha : supp a = G := by
    simp only [a, supp, Equiv.symm_apply_apply, if_pos (And.intro ng hg)]
  have co : is_ejr_cohesive_group (A t) 6 1 G := by
    constructor
    · rw [ng]
      exact le_of_eq (by ring)
    · apply card_pos.mpr
      refine ⟨a,mem_filter.mpr ⟨mem_univ _, fun v hv => ?_⟩⟩
      rw [A, mem_filter, ha]
      exact ⟨mem_univ _,hv⟩
  obtain ⟨v,hv,hit⟩ := jr G co
  obtain ⟨c,hc⟩ := card_pos.mp hit
  obtain ⟨av,cu⟩ := mem_inter.mp hc
  have hv' : v ∈ supp c := (mem_filter.mp av).2
  rcases tag c with hx | ⟨i,hi⟩
  · exact card_pos.mpr ⟨c,mem_inter.mpr ⟨hx,cu⟩⟩
  have ho : sbOwner c ∈ S := mem_image_of_mem sbOwner cu
  rw [sbOwner_root hi] at ho
  rw [root_supp hi] at hv'
  exact (miss v hv i ho hv').elim


private lemma sb_inter (T W : Finset (Seat t)) :
    (T ∩ W).card = ∑ c ∈ W, if c ∈ T then 1 else (0 : ℕ) := by
  rw [← card_filter, filter_mem_eq_inter, inter_comm]

private lemma sb_hits (W : Finset (Seat t)) (v : V t) :
    hits W v = ∑ c ∈ W, if v ∈ supp c then 1 else (0 : ℕ) := by
  rw [hits, sb_inter]
  simp only [A, mem_filter, mem_univ, true_and]

private lemma total_hits (ht : 11 ≤ t) (W : Finset (Seat t)) :
    (∑ v, hits W v) + 10*(extras t ∩ W).card ≤ 10*(t+1)*W.card := by
  have col (c : Seat t) :
      (∑ v : V t, if v ∈ supp c then 1 else (0 : ℕ)) +
        10 * (if c ∈ extras t then 1 else 0) ≤ 10*(t+1) := by
    rw [← card_filter, filter_mem_eq_inter, univ_inter]
    rcases tag c with hc | ⟨i,hi⟩
    · rw [if_pos hc]
      have sz := extra_size c hc
      omega
    · rw [if_neg (root_extra hi), root_supp hi, star_size ht i, mul_zero, add_zero]
  simp_rw [sb_hits W]
  rw [sum_comm, sb_inter, mul_sum, ← sum_add_distrib]
  calc
    _ ≤ ∑ _c ∈ W, 10*(t+1) := sum_le_sum fun c _ => col c
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma local_hits (W : Finset (Seat t)) (v : V t) :
    (∑ i ∈ univ.filter (fun j => v ∈ star (t:=t) j), (roots i ∩ W).card) ≤ hits W v ∧
    hits W v ≤ (∑ i ∈ univ.filter (fun j => v ∈ star (t:=t) j), (roots i ∩ W).card) +
      (extras t ∩ W).card := by
  let L := univ.filter (fun j => v ∈ star (t:=t) j)
  let f (c : Seat t) := ∑ i ∈ L, if c ∈ roots (t:=t) i then 1 else (0 : ℕ)
  have eq : (∑ i ∈ L, (roots i ∩ W).card) = ∑ c ∈ W, f c := by
    unfold f
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sb_inter _ _
  have single (c : Seat t) :
      f c ≤ (if v ∈ supp c then 1 else 0) ∧
      (if v ∈ supp c then 1 else 0) ≤ f c + (if c ∈ extras t then 1 else 0) := by
    rcases tag c with hc | ⟨i,hi⟩
    · have z : f c = 0 :=
        sum_eq_zero fun j _ => if_neg (fun h => root_extra h hc)
      rw [z,if_pos hc]
      by_cases hv : v ∈ supp c <;> simp [hv]
    have iff' (j : Pt) : c ∈ roots (t:=t) j ↔ j = i :=
      ⟨fun h => root_unique h hi, fun h => h.symm ▸ hi⟩
    have fi : f c = if i ∈ L then 1 else 0 := by
      simp only [f, iff', sum_ite_eq']
    rw [fi,root_supp hi,if_neg (root_extra hi)]
    simp [L]
  rw [eq, sb_hits, sb_inter, ← sum_add_distrib]
  exact ⟨sum_le_sum fun c _ => (single c).1, sum_le_sum fun c _ => (single c).2⟩


private lemma price (T J R H D Y : ℚ) (pt : 0 < T) (pr : 0 ≤ R) (ph : 0 ≤ H)
    (hd : 0 ≤ D) (small : 2*J ≤ T+1) (h : H ≤ J)
    (lo : T+1-H ≤ Y) (hi : Y ≤ T+1-H+R) :
    Y * (((T+1)*D - H)/(T+1-H)) ≤ (T+1+2*R)*D - H := by
  have pos : 0 < T+1-H := by linarith
  have lhs : (T+1)*Y ≤ (T+1+2*R)*(T+1-H) := by
    linarith only [mul_le_mul_of_nonneg_left hi (by linarith : 0 ≤ T+1),
      mul_le_mul_of_nonneg_left (show 2*H ≤ T+1 by linarith) pr]
  rw [← mul_div_assoc,div_le_iff₀ pos]
  linarith only [mul_le_mul_of_nonneg_right lhs hd, mul_le_mul_of_nonneg_right lo ph]

private lemma finish (T J R H D : ℚ) (pt : 0 < T) (pr : 1 ≤ R) (small : 2*J ≤ T+1)
    (upper : H + 10*R ≤ 10*(T+1)*J)
    (budget : D ≤ H - 10*T*J) (cert : 0 ≤ (T+1+2*R)*D - H) : False := by
  have pos : 0 < T + 2*R := by linarith
  have neg : 2*J-T-2*R < 0 := by linarith
  linarith only [cert,mul_le_mul_of_nonneg_left upper pos.le,
    mul_le_mul_of_nonneg_left budget (show 0 ≤ T+1+2*R by linarith),
    mul_neg_of_pos_of_neg (by linarith : 0 < R) neg]

private def surplus (W : Finset (Seat t)) (q : V t → ℚ) (v : V t) : ℚ :=
  10*t*q v - (t - (hits W v:ℚ))

private def delta (W : Finset (Seat t)) (q : V t → ℚ) (v : V t) : ℚ :=
  (((t:ℚ)+1)*surplus W q v - hits W v)/(t+1 - (hits W v : ℚ))

private def dual (W : Finset (Seat t)) (i : Pt) : ℚ :=
  ((t:ℚ)+1)/2 - (roots i ∩ W).card

private lemma dual_val (ht : 11 ≤ t) (W : Finset (Seat t)) (v : V t)
    (hv : v ∈ active t) :
    (t:ℚ)+1 - hits W v ≤ ∑ i ∈ univ.filter (fun j => v ∈ star j), dual W i ∧
    (∑ i ∈ univ.filter (fun j => v ∈ star j), dual W i) ≤
      (t:ℚ)+1 - hits W v + (extras t ∩ W).card := by
  unfold dual
  rw [sum_sub_distrib,sum_const,degree ht v hv,nsmul_eq_mul,← Nat.cast_sum]
  norm_num only [Nat.cast_ofNat]
  obtain ⟨h,k⟩ := local_hits W v
  have h' := (Nat.cast_le (α:=ℚ)).mpr h
  have k' := (Nat.cast_le (α:=ℚ)).mpr k
  rw [Nat.cast_add] at k'
  constructor <;> linarith only [h',k']

private lemma star_delta (ht : 11 ≤ t) (W : Finset (Seat t)) (small : 2*W.card ≤ t+1)
    (q : V t → ℚ) (i : Pt)
    (paid : 1 ≤ ∑ v ∈ star i, q v / (((t+1 - hits W v : ℕ)) : ℚ)) :
    0 ≤ ∑ v ∈ star i, delta W q v := by
  have tpos : (0:ℚ) < t := by exact_mod_cast (show 0 < t by omega)
  have row (v : V t) : delta W q v =
      10*t*((t:ℚ)+1)*(q v / (((t+1 - hits W v : ℕ)) : ℚ)) - t := by
    have h : hits W v ≤ W.card := card_le_card inter_subset_right
    have hn : hits W v < t+1 := by omega
    have pos : (0:ℚ) < t+1-(hits W v:ℚ) := sub_pos.mpr (by exact_mod_cast hn)
    unfold delta surplus
    rw [Nat.cast_sub hn.le,Nat.cast_add,Nat.cast_one]
    field_simp
    <;> ring
  simp_rw [row]
  rw [sum_sub_distrib,← mul_sum,sum_const,star_size ht i,nsmul_eq_mul]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left paid (show 0 ≤ 10*t*((t:ℚ)+1) by positivity)]

private lemma dual_sum (ht : 11 ≤ t) (W : Finset (Seat t)) (small : 2*W.card ≤ t+1)
    (q : V t → ℚ)
    (paid : ∀ i : Pt, 1 ≤ ∑ v ∈ star i, q v / (((t+1 - hits W v : ℕ)) : ℚ)) :
    0 ≤ ∑ v : V t, (∑ i ∈ univ.filter (fun j => v ∈ star j), dual W i)*delta W q v := by
  have pay : 0 ≤ ∑ i, dual W i * ∑ v ∈ star i, delta W q v := by
    apply sum_nonneg
    intro i _
    refine mul_nonneg ?_ (star_delta ht W small q i (paid i))
    have c : (roots i ∩ W).card ≤ W.card := card_le_card inter_subset_right
    have cc : 2*((roots i ∩ W).card:ℚ) ≤ t+1 := by
      exact_mod_cast (show 2*(roots i ∩ W).card ≤ t+1 by omega)
    unfold dual
    linarith
  have eq (i : Pt) : (∑ v ∈ star i, delta W q v) =
      ∑ v, if v ∈ star i then delta W q v else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [eq, mul_sum, mul_ite, mul_zero] at pay
  rw [sum_comm] at pay
  simp only [sum_filter,sum_mul,ite_mul,zero_mul]
  exact pay


private lemma obstruction (ht : 11 ≤ t) (W : Finset (Seat t)) (small : 2*W.card ≤ t+1)
    (pos : 0 < (extras t ∩ W).card) (q : V t → ℚ)
    (budget : (∑ v, q v) + W.card ≤ 6*(t : ℚ))
    (nn : ∀ v, 0 ≤ surplus W q v)
    (paid : ∀ i : Pt, 1 ≤ ∑ v ∈ star i, q v / (((t+1 - hits W v : ℕ)) : ℚ)) : False := by
  have tpos : (0:ℚ) < t := by exact_mod_cast (show 0 < t by omega)
  have size : 2*(W.card:ℚ) ≤ t+1 := by exact_mod_cast small
  let R : ℚ := (extras t ∩ W).card
  let H : ℚ := ∑ v, (hits W v:ℚ)
  have rp : 1 ≤ R := by unfold R; exact_mod_cast (show 1 ≤ (extras t ∩ W).card from pos)
  apply finish t W.card R H (∑ v, surplus W q v) tpos rp size
  · unfold H R
    exact_mod_cast total_hits ht W
  · unfold H surplus
    rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left budget (show (0:ℚ) ≤ 10*t by positivity)]
  unfold H
  rw [mul_sum,← sum_sub_distrib]
  refine (dual_sum ht W small q paid).trans (sum_le_sum ?_)
  intro v _
  by_cases hv : v ∈ active t
  · have e := dual_val ht W v hv
    exact price t W.card R (hits W v) (surplus W q v) _ tpos (by linarith only [rp])
      (Nat.cast_nonneg _) (nn v) size
      (by exact_mod_cast (show hits W v ≤ W.card from card_le_card inter_subset_right)) e.1 e.2
  have off : (univ.filter fun j => v ∈ star j) = ∅ :=
    eq_empty_of_forall_notMem fun j hj => hv (star_sub ht j (mem_filter.mp hj).2)
  rw [off,sum_empty,zero_mul,outside v hv ht W,Nat.cast_zero,sub_zero]
  exact mul_nonneg (by linarith only [tpos,rp]) (nn v)

private lemma group_size (ht : 11 ≤ t) {k r : ℕ} {G : Finset (V t)} (hr : 1 ≤ r)
    (co : is_ejr_cohesive_group (A t) k r G) :
    G.card ≤ 10*(t+1) := by
  obtain ⟨c,hc⟩ := card_pos.mp (hr.trans co.2)
  have sub : G ⊆ supp c := fun v hv => (mem_filter.mp ((mem_filter.mp hc).2 v hv)).2
  apply (card_le_card sub).trans
  rcases tag c with h|⟨i,h⟩
  · exact (extra_size c h).trans (by omega)
  rw [root_supp h,star_size ht i]

private lemma nested (ht : 11 ≤ t) :
    ∃ U L, is_ejr_committee (A t) 6 U ∧ U ⊆ L ∧ is_ejr_committee (A t) (6*t) L := by
  have hm : 6*t ≤ M t := by
    unfold M
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨U,L,us,sub,good,early⟩ :=
    ejr_two_sizes_crossing_bound (a:=6) (A t) (by omega) (by omega) hm
  refine ⟨U,L,⟨us,?_⟩,sub,good⟩
  intro r hr G co
  have sz := group_size ht hr co
  have z := co.1
  have one : r = 1 := by
    by_contra ne
    have hh := Nat.mul_le_mul_right (60*t) (show 2 ≤ r by omega)
    omega
  exact early r hr G co (.inl one)

end
end EJRStar

open Finset EJRStar

theorem ejr_one_high_level_delay (t : ℕ) (ht : 11 ≤ t) :
    ∃ (m : ℕ) (B : Fin (60*t) → Finset (Fin m)),
      (∃ U L, is_ejr_committee B 6 U ∧ U ⊆ L ∧ is_ejr_committee B (6*t) L) ∧
      (∀ r, 1 ≤ r → ∀ G, is_ejr_cohesive_group B (6*t) r G → r ≤ t+1) ∧
      ∀ U W : Finset (Fin m), U.card ≤ 6 → U ⊆ W →
        (∀ G, is_ejr_cohesive_group B 6 1 G → ∃ v ∈ G, 1 ≤ (B v ∩ U).card) →
        ∀ q : Fin (60*t) → ℚ, (∀ v, 0 ≤ q v) →
          (∑ v, q v) + W.card ≤ 6*(t : ℚ) →
          (∀ v, (B v ∩ W).card < t →
            (t:ℚ) - (B v ∩ W).card ≤ 10*t*q v) →
          (∀ G, is_ejr_cohesive_group B (6*t) (t+1) G →
            (∀ v ∈ G, (B v ∩ W).card < t+1) →
            1 ≤ ∑ v ∈ G, q v / ((t+1 - (B v ∩ W).card : ℕ) : ℚ)) →
          t+1 < 2*W.card := by
  refine ⟨M t,A t,nested ht,?_,?_⟩
  · intro r hr G co
    have z : r * (60*t) ≤ 10*(t+1)*(6*t) :=
      co.1.trans (Nat.mul_le_mul_right _ (group_size ht hr co))
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 60*t by omega)
    exact z.trans (le_of_eq (by ring))
  intro U W sz sub jr q _nn budget res pay
  by_contra! small
  have r := (force ht U sz jr).trans_le (card_le_card (inter_subset_inter (Subset.refl _) sub))
  apply obstruction ht W small r q budget
  · intro v
    have h : (A t v ∩ W).card ≤ W.card := card_le_card inter_subset_right
    exact sub_nonneg.mpr (res v (by omega))
  intro i
  apply pay _ (star_co ht i)
  intro v _
  have h : (A t v ∩ W).card ≤ W.card := card_le_card inter_subset_right
  omega
