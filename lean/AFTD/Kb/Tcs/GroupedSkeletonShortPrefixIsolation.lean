import AFTD.Prelude
import AFTD.Kb.Tcs.GroupedSkeletonSingleExtraLayerSums
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# grouped_skeleton_short_prefix_isolation

Topic: graphs   Node: 07adc1dc8a0c

Provenance: helper lemma. OP-2803, arXiv:2612.02091v1, Conjecture 4.4. Internal lemma for two_scale_grouped_core_single_extra_orbit_rank.

For a connected skeleton with fixed-length terminal arms, suppose a weight annihilates the single-extra records and is zero on the arms. Fix a hub with a set L of attached arms and a skeleton site whose interval to that hub has at most d+1 vertices. If every site of nonzero weight within d of the hubs of some |L| distinct arms has the same weight as the fixed site, the fixed site has weight zero.
-/

open Finset SimpleGraph
namespace GroupedPrefix
open Classical GroupedSkeletonCore GroupedSkeletonGlue
noncomputable section
set_option maxHeartbeats 1500000
variable {b q A : ℕ} {K : SimpleGraph (Fin b)} {g : Fin q → Fin b}

abbrev Perm (q : ℕ) := Equiv.Perm (Fin (q+1))

def hit (p : Perm q) (k : Fin (q+1)) : Prop := ∃ u, u ≤ k ∧ p u = Fin.last q

lemma count_prefix (p : Perm q) (k : Fin (q+1)) (hp : hit p k) : (Ls p k).card = k.val := by
  have e : (Ls p k).image Fin.castSucc = ((Finset.Iic k).image p).erase (Fin.last q) := by
    ext y
    simp only [mem_image, mem_Ls, mem_erase, Finset.mem_Iic]
    constructor
    · rintro ⟨l, ⟨i, hi, hpi⟩, rfl⟩
      exact ⟨Fin.castSucc_ne_last l, i, hi, hpi⟩
    · rintro ⟨hy, i, hi, rfl⟩
      rcases Fin.eq_castSucc_or_eq_last (p i) with ⟨l, hl⟩ | hl
      · exact ⟨l, ⟨i, hi, hl⟩, hl.symm⟩
      · exact absurd hl hy
  have hmem : Fin.last q ∈ (Finset.Iic k).image p := by simpa [hit] using hp
  have := congrArg Finset.card e
  rw [card_image_of_injective _ (Fin.castSucc_injective _), card_erase_of_mem hmem,
    card_image_of_injective _ p.injective, Fin.card_Iic] at this
  omega

lemma pick_prefix (L : Finset (Fin q)) (k : Fin (q+1)) (hk : k.val = L.card) :
    ∃ p : Perm q, hit p k ∧ Ls p k = L := by
  let T := insert (Fin.last q) (L.image Fin.castSucc)
  have h : Fin.last q ∉ L.image Fin.castSucc := by simp
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_map_finset_eq (Finset.Iic k) T
    (by rw [Fin.card_Iic, hk]; unfold T; rw [card_insert_of_notMem h,
      card_image_of_injective _ (Fin.castSucc_injective _)])
  have eq (z : Fin (q+1)) : (∃ i, i ≤ k ∧ p i = z) ↔ z ∈ T := by
    rw [← hp]
    simp only [mem_map, mem_Iic, Equiv.coe_toEmbedding]
  refine ⟨p,(eq _).mpr (mem_insert_self ..),?_⟩
  ext j
  rw [mem_Ls,eq]
  simp [T]

def test (ha : 0<A) (K : SimpleGraph (Fin b)) (g : Fin q → Fin b)
    (x : Vertex b q A) (P : (Fin (q+1) → ℕ) → Prop) : Finset (Perm q) :=
  univ.filter fun p => P (fun j => (H ha K g x p j).card)


lemma test_sum (ha : 0<A) (a : Vertex b q A → ℚ)
    (hw : ∀ w, ∑ x, a x * (record ha K g x w : ℚ) = 0) (Qw : (Fin (q+1) → ℕ) → Prop) :
    ∑ x, a x * ((test ha K g x Qw).card : ℚ) = 0 := by
  let prof : Vertex b q A → Equiv.Perm (Fin (q+1)) → Fin (q+1) → ℕ :=
    fun x p j => (H ha K g x p j).card
  let W : Finset (Fin (q+1) → ℕ) :=
    ((univ : Finset (Vertex b q A × Equiv.Perm (Fin (q+1)))).image
      (fun xp => prof xp.1 xp.2)).filter Qw
  have hcard : ∀ x, (test ha K g x Qw).card = ∑ w ∈ W, record ha K g x w := by
    intro x
    have hmaps : Set.MapsTo (prof x) ↑(test ha K g x Qw) ↑W := by
      intro p hp
      have hp' : Qw (prof x p) := (mem_filter.1 (Finset.mem_coe.1 hp)).2
      exact Finset.mem_coe.2 (mem_filter.2 ⟨mem_image.2 ⟨(x,p), mem_univ _, rfl⟩, hp'⟩)
    rw [card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro w hw'
    have hQ : Qw w := (mem_filter.1 hw').2
    rw [record_eq]
    apply congrArg Finset.card
    ext p
    simp only [test, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨_, h⟩ j; exact congrFun h j
    · intro h
      have e : prof x p = w := funext h
      subst e
      exact ⟨hQ, rfl⟩
  calc ∑ x, a x * ((test ha K g x Qw).card : ℚ)
      = ∑ x, ∑ w ∈ W, a x * (record ha K g x w : ℚ) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [hcard x]; push_cast; rw [Finset.mul_sum]
    _ = ∑ w ∈ W, ∑ x, a x * (record ha K g x w : ℚ) := Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero (fun w _ => hw w)

def zone (K : SimpleGraph (Fin b)) (i h : Fin b) (L : Finset (Fin q)) :
    Finset (Vertex b q A) := armsOf L ∪ (Iv K i h).image Sum.inl

lemma zone_card (i h : Fin b) (L : Finset (Fin q)) :
    (zone (A:=A) K i h L).card = L.card*A + (Iv K i h).card := by
  unfold zone
  rw [card_union_of_disjoint,armsOf_card,card_image_of_injective _ Sum.inl_injective]
  rw [Finset.disjoint_left]
  intro z hz hz'
  obtain ⟨_,_,_,rfl⟩ := (mem_armsOf _ _).mp hz
  simp at hz'

lemma lower (hK : K.Connected) (ha : 0<A) (i : Fin b) (p : Perm q) (k : Fin (q+1))
    (hp : hit p k) (j : Fin q) (hj : j ∈ Ls p k) :
    zone K i (g j) (Ls p k) ⊆ H ha K g (.inl i) p k := by
  obtain ⟨u,hu,hpu⟩ := hp
  intro z hz
  simp only [H, mem_filter, mem_univ, true_and]
  rcases mem_union.mp hz with hz|hz
  · obtain ⟨l,hl,m,rfl⟩ := (mem_armsOf _ _).mp hz
    obtain ⟨v,hv,hpv⟩ := (mem_Ls _ _ _).mp hl
    refine ⟨u,v,hu,hv,?_⟩
    rw [hpu,hpv,tok_last,tok_cs]
    simp only [dist_eq hK,T,dl,↓reduceIte]
    have := m.isLt
    omega
  · obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
    obtain ⟨v,hv,hpv⟩ := (mem_Ls _ _ _).mp hj
    refine ⟨u,v,hu,hv,?_⟩
    rw [hpu,hpv,tok_last,tok_cs]
    simp only [dist_eq hK,T,dl]
    rw [mem_Iv] at hl
    omega

lemma upper (hK : K.Connected) (ha : 0<A) (i h : Fin b) (p : Perm q) (k : Fin (q+1))
    (hl : ∀ l ∈ Ls p k, g l = h) :
    H ha K g (.inl i) p k ⊆ zone K i h (Ls p k) := by
  let L := Ls p k
  have hi : 0 < b := Fin.pos i
  have base {z : Vertex b q A} (hz : U L h z) : z ∈ zone K i h L := by
    rcases hz with rfl|hz
    · exact mem_union_right _ (mem_image.mpr ⟨h, by simp [mem_Iv],rfl⟩)
    · exact mem_union_left _ ((mem_armsOf _ _).mpr hz)
  have one (j : Fin q) (hj : j ∈ L) (z : Vertex b q A)
      (eq : (Gr A K g).dist (.inl i) z + (Gr A K g).dist z (T ha j) =
        (Gr A K g).dist (.inl i) (T ha j)) : z ∈ zone K i h L := by
    rcases z with l|⟨l,m⟩
    · refine mem_union_right _ (mem_image.mpr ⟨l,?_,rfl⟩)
      simp only [dist_eq hK,T,dl,hl j hj] at eq
      rw [mem_Iv]
      omega
    · by_cases he : l=j
      · subst l; exact base (Or.inr ⟨j,hj,m,rfl⟩)
      simp only [dist_eq hK,T,dl,if_neg he] at eq
      have tri := hK.dist_triangle (u:=i) (v:=g l) (w:=g j)
      omega
  intro z hz
  simp only [H, mem_filter, mem_univ, true_and] at hz
  obtain ⟨u,v,hu,hv,eq⟩ := hz
  rcases Fin.eq_castSucc_or_eq_last (p u) with ⟨l,hl'⟩|hl' <;>
    rcases Fin.eq_castSucc_or_eq_last (p v) with ⟨j,hj'⟩|hj' <;>
    rw [hl',hj'] at eq
  · rw [tok_cs,tok_cs] at eq
    exact base (convex hK hi L h hl _ _ _ (.inr ⟨l,(mem_Ls ..).mpr ⟨u,hu,hl'⟩,_,rfl⟩)
      (.inr ⟨j,(mem_Ls ..).mpr ⟨v,hv,hj'⟩,_,rfl⟩) eq)
  · rw [tok_cs,tok_last] at eq
    apply one l ((mem_Ls ..).mpr ⟨u,hu,hl'⟩)
    rwa [dist_comm (u:=Sum.inl i) (v:=z),dist_comm (u:=z) (v:=T ha l),
      dist_comm (u:=Sum.inl i) (v:=T ha l),add_comm]
  · rw [tok_last,tok_cs] at eq
    exact one j ((mem_Ls ..).mpr ⟨v,hv,hj'⟩) z eq
  · rw [tok_last,dist_self] at eq
    have hz : (Sum.inl i : Vertex b q A) = z :=
      (Gr_conn (A:=A) (g:=g) hK hi).dist_eq_zero_iff.mp (Nat.eq_zero_of_add_eq_zero_right eq)
    subst z
    exact mem_union_right _ (mem_image.mpr ⟨i,by simp [mem_Iv],rfl⟩)

lemma total_zero (ha : 0<A) (a : Vertex b q A → ℚ)
    (hw : ∀ w, ∑ x, a x * (record ha K g x w : ℚ) = 0) :
    ∑ x, a x = 0 := by
  have h := test_sum ha a hw (fun _ => True)
  simp only [test,filter_true_of_mem (fun _ _ => trivial),← Finset.sum_mul] at h
  exact (mul_eq_zero.mp h).resolve_right (by positivity)

def active (ha : 0<A) (K : SimpleGraph (Fin b)) (g : Fin q → Fin b)
    (x : Vertex b q A) (k : Fin (q+1)) (d : ℕ) : Finset (Perm q) :=
  univ.filter fun p => hit p k ∧ (H ha K g x p k).card ≤ k.val*A+d+1

lemma active_zero (ha : 0<A) (a : Vertex b q A → ℚ)
    (hw : ∀ w, ∑ x, a x * (record ha K g x w : ℚ) = 0)
    (k : Fin (q+1)) (d : ℕ) (ref : Vertex b q A) :
    ∑ x, a x * ((active ha K g x k d).card : ℚ) = 0 := by
  let Q := fun w : Fin (q+1) → ℕ => w k ≤ k.val*A+d+1
  let B := (test ha K g ref Q).filter fun p => ¬hit p k
  have eq (x : Vertex b q A) :
      (test ha K g x Q).card = (active ha K g x k d).card + B.card := by
    have e : (test ha K g x Q).filter (fun p => hit p k) = active ha K g x k d := by
      ext p; simp [test,Q,active,and_comm]
    have b : (test ha K g x Q).filter (fun p => ¬hit p k) = B := by
      ext p
      by_cases hp : hit p k
      · simp [B,hp]
      have same (u) (hu : u ≤ k) : tok ha x (p u) = tok ha ref (p u) := by
        rcases Fin.eq_castSucc_or_eq_last (p u) with ⟨l,h⟩|h
        · rw [h,tok_cs,tok_cs]
        · exact (hp ⟨u,hu,h⟩).elim
      have he : H ha K g x p k = H ha K g ref p k := by
        ext z
        simp only [H,mem_filter,mem_univ,true_and]
        constructor
        · rintro ⟨u,v,hu,hv,h⟩; exact ⟨u,v,hu,hv,by rwa [← same u hu,← same v hv]⟩
        · rintro ⟨u,v,hu,hv,h⟩; exact ⟨u,v,hu,hv,by rwa [same u hu,same v hv]⟩
      simp [test,Q,B,he]
    rw [← e,← b,card_filter_add_card_filter_not]
  have h := test_sum ha a hw Q
  simp only [eq,Nat.cast_add,mul_add,Finset.sum_add_distrib] at h
  rw [← Finset.sum_mul,total_zero ha a hw,zero_mul,add_zero] at h
  exact h

end
end GroupedPrefix

open GroupedSkeletonCore GroupedSkeletonGlue GroupedPrefix Classical in
theorem grouped_skeleton_short_prefix_isolation
    {b q A : ℕ} {K : SimpleGraph (Fin b)} {g : Fin q → Fin b}
    (hK : K.Connected) (ha : 0<A) (a : Vertex b q A → ℚ)
    (hw : ∀ w, ∑ x, a x * (record ha K g x w : ℚ) = 0)
    (arms : ∀ j m, a (.inr (j,m)) = 0)
    (i h : Fin b) (d : ℕ) (L : Finset (Fin q)) (atHub : ∀ j ∈ L, g j = h)
    (small : (Iv K i h).card ≤ d+1)
    (only : ∀ u : Fin b, a (.inl u) ≠ 0 → ∀ S : Finset (Fin q), S.card = L.card →
      (∀ j ∈ S, K.dist u (g j) ≤ d) → a (.inl u) = a (.inl i)) :
    a (.inl i) = 0 := by
  have hl : L.card ≤ q := by simpa using L.card_le_univ
  let k : Fin (q+1) := ⟨L.card,by omega⟩
  obtain ⟨p,hp,he⟩ := pick_prefix L k rfl
  let B := active ha K g (k:=k) (d:=d)
  have hi : p ∈ B (.inl i) := by
    refine mem_filter.mpr ⟨mem_univ _,hp,?_⟩
    have inc := upper (g:=g) hK ha i h p k (by rw [he]; exact atHub)
    have bnd := card_le_card inc
    rw [zone_card, count_prefix p k hp] at bnd
    omega
  by_contra bad
  let c := fun x : Vertex b q A => if a x ≠ 0 then (B x).card else 0
  have eq (x : Vertex b q A) :
      a x * ((B x).card : ℚ) = a (.inl i) * (c x : ℚ) := by
    by_cases hx : a x = 0
    · simp [c,hx]
    by_cases hp' : (B x).card = 0
    · simp [c,hp']
    obtain ⟨p',hp'⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hp')
    obtain ⟨hp1,hp2⟩ := (mem_filter.mp hp').2
    rcases x with u|⟨j,m⟩
    · have equal := only u hx (Ls p' k) (count_prefix _ _ hp1) (by
        intro j hj
        have bnd := card_le_card (lower (g:=g) hK ha u p' k hp1 j hj)
        rw [zone_card,count_prefix _ _ hp1] at bnd
        have := Iv_card_ge hK u (g j)
        omega)
      simp only [c, if_pos hx, equal]
    · exact (hx (arms j m)).elim
  have zero : ∑ x, a x * ((B x).card : ℚ) = 0 := active_zero ha a hw k d (.inl i)
  simp_rw [eq] at zero
  rw [← Finset.mul_sum] at zero
  have nz : 0 < ∑ x, (c x : ℚ) := by
    apply Finset.sum_pos' (fun _ _ => Nat.cast_nonneg _)
    refine ⟨.inl i,mem_univ _,?_⟩
    simp only [c, if_pos bad]
    exact_mod_cast Finset.card_pos.mpr ⟨p,hi⟩
  exact nz.ne' ((mul_eq_zero.mp zero).resolve_left bad)
