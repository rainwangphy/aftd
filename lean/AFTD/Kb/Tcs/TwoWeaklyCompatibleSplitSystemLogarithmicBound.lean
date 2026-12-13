import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSingleExtensionTripleBound
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Wt

/-!
# two_weakly_compatible_split_system_logarithmic_bound

Topic: combinatorics   Node: 28134308d309

Provenance: original. Related work: OP-2807, arXiv:2612.01710 Theorem 1 and §6, and arXiv:2608.23275 §5. A logarithmic factor would improve the subpolynomial loss in the former and obtain the size consequence proposed in the latter without assuming its conjectured edge bound.

There exists a positive real constant C such that for every natural number n at least one and every 2-weakly compatible finite family S of subsets of Fin n, the number of members of S is at most C times n squared times (one plus the natural logarithm of n). Both orientations of the same split may occur in S and count separately.
-/

namespace OP2807.Log
open Finset OP2807.Bridge
variable {n : ℕ} {S T : Finset (Finset (Fin n))} {A B C D P Q U V : Finset (Fin n)}
  {a b c d p q x : Fin n}

def Closed (S : Finset (Finset (Fin n))) : Prop := ∀ C ∈ S, Cᶜ ∈ S
def Tr (S : Finset (Finset (Fin n))) (A : Finset (Fin n)) :=
  S.image (fun C => C ∩ A)

lemma closed_hull (h : split_sides_two_weakly_compatible S) :
    ∃ T, S ⊆ T ∧ Closed T ∧ split_sides_two_weakly_compatible T := by
  refine ⟨S ∪ S.image (·ᶜ),subset_union_left,?_,?_⟩
  · intro C hc
    rcases mem_union.mp hc with e|e
    · exact mem_union_right _ (mem_image_of_mem _ e)
    · obtain ⟨D,hd,rfl⟩ := mem_image.mp e
      rw [compl_compl]
      exact mem_union_left _ hd
  · rintro ⟨p,q,A,pq,pa,qa,ca,hw⟩
    apply h
    refine ⟨p,q,A,pq,pa,qa,ca,?_⟩
    intro a ha
    obtain ⟨B,hb,e,f⟩ := hw a ha
    rcases mem_union.mp hb with s|s
    · exact ⟨B,s,e,f⟩
    · obtain ⟨D,hd,rfl⟩ := mem_image.mp s
      exact ⟨D,hd,by simpa only [mem_compl,not_iff_not] using e,fun b hb => by simpa only [mem_compl,not_iff_not] using f b hb⟩

lemma relabel (h : split_sides_two_weakly_compatible S) (A : Finset (Fin n)) :
    ∃ T : Finset (Finset (Fin A.card)), split_sides_two_weakly_compatible T ∧
      (Tr S A).card ≤ T.card := by
  classical
  let e := A.equivFin.symm
  let g : Fin A.card ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  let F := fun B : Finset (Fin n) => univ.filter fun i => g i ∈ B
  have mem : ∀ (B : Finset (Fin n)) i, i ∈ F B ↔ g i ∈ B := by simp [F]
  refine ⟨S.image F,?_,?_⟩
  · rintro ⟨p,q,W,pq,pw,qw,cw,hw⟩
    apply h
    refine ⟨g p,g q,W.map g,g.injective.ne pq,by simpa using pw,by simpa using qw,by simpa using cw,?_⟩
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    obtain ⟨B,hb,eb,fb⟩ := hw i hi
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hb
    refine ⟨C,hc,by simpa only [mem] using eb,?_⟩
    intro b hb
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
    simpa only [mem,g.injective.eq_iff] using fb j hj
  · let G := fun B : Finset (Fin A.card) => B.map g
    have hs : Tr S A ⊆ (S.image F).image G := by
      intro C hc
      obtain ⟨B,hb,rfl⟩ := mem_image.mp hc
      refine mem_image.mpr ⟨F B,mem_image_of_mem _ hb,?_⟩
      ext x
      change x ∈ (F B).map g ↔ x ∈ B ∩ A
      constructor
      · intro he
        obtain ⟨i,hi,rfl⟩ := mem_map.mp he
        exact mem_inter.mpr ⟨(mem _ _).mp hi,(e i).property⟩
      · intro he
        obtain ⟨hx,hxA⟩ := mem_inter.mp he
        obtain ⟨i,hi⟩ := e.surjective ⟨x,hxA⟩
        have eq : g i = x := congrArg Subtype.val hi
        exact mem_map.mpr ⟨i,(mem _ _).mpr (by rwa [eq]),eq⟩
    exact (card_le_card hs).trans card_image_le

def edges (S : Finset (Finset (Fin n))) :=
  ((univ : Finset (Fin n)) ×ˢ S).filter fun e => e.1 ∈ e.2 ∧ e.2.erase e.1 ∈ S

lemma edge_iff (z : Fin n × Finset (Fin n)) :
    z ∈ edges S ↔ z.2 ∈ S ∧ z.1 ∈ z.2 ∧ z.2.erase z.1 ∈ S := by
  simp [edges]

lemma puncture (S : Finset (Finset (Fin n))) (x : Fin n) :
    S.card ≤ (Tr S (univ.erase x)).card +
      ((edges S).filter fun e => e.1 = x).card := by
  let L := S.filter fun C => x ∈ C ∧ C.erase x ∈ S
  have hL : L.card ≤ ((edges S).filter fun e => e.1 = x).card := by
    apply card_le_card_of_injOn (fun C => (x,C))
    · intro C hc
      exact mem_filter.mpr ⟨(edge_iff _).mpr (mem_filter.mp hc),rfl⟩
    · exact fun _ _ _ _ e => (Prod.mk.inj e).2
  have key : ∀ C ∈ S \ L, ∀ D ∈ S \ L, C ∩ univ.erase x = D ∩ univ.erase x →
      x ∈ C → x ∉ D → False := by
    intro C hc D hd e hx hn
    have eq : C.erase x = D := by
      have e1 : C ∩ univ.erase x = C.erase x := by ext; simp [and_comm]
      have e2 : D ∩ univ.erase x = D.erase x := by ext; simp [and_comm]
      rwa [e1,e2,erase_eq_of_notMem hn] at e
    exact (mem_sdiff.mp hc).2 (mem_filter.mpr
      ⟨(mem_sdiff.mp hc).1,hx,eq.symm ▸ (mem_sdiff.mp hd).1⟩)
  have hR : (S \ L).card ≤ (Tr S (univ.erase x)).card := by
    apply card_le_card_of_injOn (fun C => C ∩ univ.erase x)
    · exact fun _ hc => mem_image_of_mem _ (mem_sdiff.mp hc).1
    · intro C hc D hd e
      change C ∩ univ.erase x = D ∩ univ.erase x at e
      ext y
      by_cases hy : y = x
      · subst y
        exact ⟨fun hx => Classical.byContradiction (key C hc D hd e hx),
          fun hx => Classical.byContradiction (key D hd C hc e.symm hx)⟩
      · have u : y ∈ C ∩ univ.erase x ↔ y ∈ D ∩ univ.erase x := by rw [e]
        simpa [hy] using u
  exact (card_sdiff_add_card_eq_card (show L ⊆ S from filter_subset _ _)).ge.trans
    (Nat.add_le_add hR hL)

lemma doubled (hs : Closed S) (hp : P.card = 3)
    (hk : P ⊆ A) (ht : T ⊆ Tr S A) (hm : ∀ C ∈ T, 1 < (P \ C).card) :
    2 * T.card ≤ (Tr S A).card := by
  let comp := fun C : Finset (Fin n) => A \ C
  have sub : ∀ C ∈ T, C ⊆ A := by
    intro C hc
    obtain ⟨D,_,rfl⟩ := mem_image.mp (ht hc)
    exact inter_subset_right
  have hj : Set.InjOn comp (↑T) := by
    intro C hc D hd e
    have ec : A \ comp C = C := by simp [comp,inter_eq_right.mpr (sub C hc)]
    have ed : A \ comp D = D := by simp [comp,inter_eq_right.mpr (sub D hd)]
    exact ec.symm.trans ((congrArg (fun V => A \ V) e).trans ed)
  have hct : T.image comp ⊆ Tr S A := by
    intro C hc
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hc
    obtain ⟨B,hb,rfl⟩ := mem_image.mp (ht hd)
    refine mem_image.mpr ⟨Bᶜ,hs _ hb,?_⟩
    ext
    simp only [comp,mem_sdiff,mem_inter,mem_compl]
    tauto
  have hd : Disjoint T (T.image comp) := by
    rw [disjoint_left]
    intro C hc e
    obtain ⟨D,hD,rfl⟩ := mem_image.mp e
    have eq : P \ comp D = P ∩ D := by
      ext z
      by_cases hz : z ∈ P
      · simp [comp,hz,hk hz]
      · simp [hz]
    have h1 := hm _ hc
    rw [eq] at h1
    have h2 := hm _ hD
    have h3 := card_sdiff_add_card_inter P D
    omega
  have u := card_le_card (union_subset ht hct)
  rwa [card_union_of_disjoint hd,card_image_of_injOn hj,← two_mul] at u

lemma cut (h : split_sides_two_weakly_compatible S) (hs : Closed S)
    (f : Fan S A P) :
    S.card ≤ (Tr S (A ∪ P)).card + 2 * (Tr S Aᶜ).card + 8 * A.card * Aᶜ.card := by
  let T := S.filter fun C => 1 < (P \ C).card
  have all : S.card ≤ 2 * T.card := by
    have e : S ⊆ T ∪ T.image (·ᶜ) := by
      intro C hc
      rcases missing f.1 C with e|e
      · exact mem_union_left _ (mem_filter.mpr ⟨hc,e⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨Cᶜ,mem_filter.mpr ⟨hs _ hc,e⟩,compl_compl C⟩)
    rw [two_mul]
    exact (card_le_card e).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))
  have ht : ∀ C ∈ T, (C ∈ S ∨ Cᶜ ∈ S) ∧ 1 < (P \ C).card := by
    intro C hc
    obtain ⟨s,e⟩ := mem_filter.mp hc
    exact ⟨Or.inl s,e⟩
  have e := two_weakly_compatible_single_extension_triple_bound S T A P h f.1 f.2.1 f.2.2 ht
  have u : 2 * (T.filter fun C => C ⊆ A ∪ P).card ≤ (Tr S (A ∪ P)).card := by
    apply doubled hs f.1 subset_union_right
    · intro C hc
      obtain ⟨hcT,hsub⟩ := mem_filter.mp hc
      exact mem_image.mpr ⟨C,(mem_filter.mp hcT).1,inter_eq_left.mpr hsub⟩
    · exact fun C hc => (ht C (mem_filter.mp hc).1).2
  have v : 2 * (T.image fun C => C ∩ Aᶜ).card ≤ (Tr S Aᶜ).card := by
    have sub : P ⊆ Aᶜ := fun _ hp => mem_compl.mpr (disjoint_left.mp f.2.1.symm hp)
    refine doubled hs f.1 sub (image_mono _ (show T ⊆ S from filter_subset _ _)) ?_
    intro C hc
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hc
    have eq : P \ (D ∩ Aᶜ) = P \ D := by
      ext x
      by_cases hx : x ∈ P
      · simp [hx,sub hx]
      · simp [hx]
    rw [eq]
    exact (ht D hd).2
  nlinarith only [e,u,v,all]

lemma triples (h : split_sides_two_weakly_compatible S) :
    (S.filter fun C => C.card = 3).card ≤ 3 * n^2 := by
  classical
  let R := fun z : Fin n × Fin n =>
    (univ : Finset (Fin n)).filter fun a => z.1 ≠ z.2 ∧ a ≠ z.1 ∧ a ≠ z.2 ∧ {z.1,z.2,a} ∈ S
  have limit : ∀ z, (R z).card ≤ 3 := by
    rintro ⟨p,q⟩
    by_contra! bad
    obtain ⟨W,hw,card⟩ := exists_subset_card_eq (show 4 ≤ (R (p,q)).card by omega)
    have mem : ∀ a ∈ W, p ≠ q ∧ a ≠ p ∧ a ≠ q ∧ {p,q,a} ∈ S :=
      fun a ha => (mem_filter.mp (hw ha)).2
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < W.card by omega)
    apply h
    refine ⟨p,q,W,(mem _ hx).1,fun hp => (mem p hp).2.1 rfl,
      fun hq => (mem q hq).2.2.1 rfl,card,?_⟩
    intro a ha
    refine ⟨{p,q,a},(mem a ha).2.2.2,by simp,?_⟩
    intro b hb
    simp [(mem b hb).2.1,(mem b hb).2.2.1]
  let K := fun z : Fin n × Fin n => (R z).image (fun a => ({z.1,z.2,a} : Finset (Fin n)))
  have cover : (S.filter fun C => C.card = 3) ⊆ univ.biUnion K := by
    intro C hc
    obtain ⟨hs,hc⟩ := mem_filter.mp hc
    obtain ⟨p,q,r,e,a,b,rfl⟩ := card_eq_three.mp hc
    exact mem_biUnion.mpr ⟨(p,q),mem_univ _,mem_image.mpr
      ⟨r,mem_filter.mpr ⟨mem_univ _,e,a.symm,b.symm,hs⟩,rfl⟩⟩
  calc
    _ ≤ (univ.biUnion K).card := card_le_card cover
    _ ≤ ∑ _z : Fin n × Fin n, 3 :=
      card_biUnion_le.trans (sum_le_sum fun z _ => card_image_le.trans (limit z))
    _ = _ := by simp [pow_two,mul_comm]

def Free (S : Finset (Finset (Fin n))) : Prop :=
  ¬ ∃ A P, Fan S A P ∧ 4 ≤ Aᶜ.card ∧ 5 * Aᶜ.card ≤ 3*n

def low (S : Finset (Finset (Fin n))) (k : ℕ) :=
  (edges S).filter fun z => z.2.card ≤ k

lemma degree (_hs : Closed S) (hf : Free S) {k : ℕ} (hk : 5*k ≤ 3*n)
    (C : Finset (Fin n)) :
    ((low S k).filter fun z => z.2 = C).card ≤ 2 + if C.card = 3 then 1 else 0 := by
  let R := C.filter fun x => C.erase x ∈ S
  have sub : R ⊆ C := filter_subset _ _
  have inj : ((low S k).filter fun z => z.2 = C).card ≤ R.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro z hz
      obtain ⟨hz,hzC⟩ := mem_filter.mp hz
      obtain ⟨_,hm,he⟩ := (edge_iff _).mp (mem_filter.mp hz).1
      change z.1 ∈ R
      unfold R
      rw [← hzC]
      exact mem_filter.mpr ⟨hm,he⟩
    · intro y hy z hz e
      exact Prod.ext e ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)
  by_cases hC : C.card ≤ 3
  · have v := card_le_card sub
    split <;> omega
  by_contra! bad
  have lim : C.card ≤ k := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((low S k).filter fun z => z.2 = C).card by omega)
    obtain ⟨hz,e⟩ := mem_filter.mp hz
    rw [← e]
    exact (mem_filter.mp hz).2
  obtain ⟨P,hp,hp3⟩ := exists_subset_card_eq (show 3 ≤ R.card by omega)
  apply hf
  refine ⟨Cᶜ,P,⟨hp3,?_,?_⟩,by rw [compl_compl]; omega,by rw [compl_compl]; omega⟩
  · exact disjoint_left.mpr fun x hx he => mem_compl.mp hx (sub (hp he))
  · intro x hx
    right
    rw [compl_insert,compl_compl]
    exact (mem_filter.mp (hp hx)).2

lemma low_bound (h : split_sides_two_weakly_compatible S) (hs : Closed S)
    (hf : Free S) {k : ℕ} (hk : 5*k ≤ 3*n) :
    (low S k).card ≤ 2 * (S.filter fun C => C.card ≤ k).card + 3 * n^2 := by
  let R := S.filter fun C => C.card ≤ k
  have maps : Set.MapsTo (fun z : Fin n × Finset (Fin n) => z.2) (↑(low S k)) (↑R) := by
    intro z hz
    obtain ⟨hz,hc⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨((edge_iff _).mp hz).1,hc⟩
  rw [card_eq_sum_card_fiberwise maps]
  calc
    _ ≤ ∑ C ∈ R, (2 + if C.card = 3 then 1 else 0) :=
      sum_le_sum (fun C _ => degree hs hf hk C)
    _ = 2 * R.card + (R.filter fun C => C.card = 3).card := by
      rw [sum_add_distrib,← sum_filter]
      simp [mul_comm]
    _ ≤ _ := by
      have sub : (R.filter fun C => C.card = 3) ⊆ (S.filter fun C => C.card = 3) := by
        intro C hc
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hc).1).1,(mem_filter.mp hc).2⟩
      exact Nat.add_le_add le_rfl ((card_le_card sub).trans (triples h))

lemma flip_bound (S : Finset (Finset (Fin n))) (hs : Closed S) (k : ℕ) :
    (edges S).card ≤ (low S k).card + (low S (n-k)).card := by
  let R := (edges S).filter fun z => ¬ z.2.card ≤ k
  let F := fun z : Fin n × Finset (Fin n) => (z.1,(z.2.erase z.1)ᶜ)
  have inv : ∀ z ∈ R, F (F z) = z := by
    rintro ⟨a,C⟩ hz
    have hm : a ∈ C := ((edge_iff _).mp (mem_filter.mp hz).1).2.1
    have hn : a ∉ Cᶜ := by simp [hm]
    simp [F,compl_erase,hm]
  have hinj : R.card ≤ (low S (n-k)).card := by
    apply card_le_card_of_injOn F
    · rintro ⟨a,C⟩ hz
      obtain ⟨hz,gt⟩ := mem_filter.mp hz
      obtain ⟨hc,ha,he⟩ := (edge_iff _).mp hz
      change ¬ C.card ≤ k at gt
      change a ∈ C at ha
      have hn : a ∉ Cᶜ := by simp [ha]
      refine mem_filter.mpr ⟨(edge_iff _).mpr ⟨hs _ he,?_,?_⟩,?_⟩
      · exact mem_compl.mpr (notMem_erase _ _)
      · change ((C.erase a)ᶜ).erase a ∈ S
        rw [compl_erase,erase_insert hn]
        exact hs C hc
      · change (C.erase a)ᶜ.card ≤ n-k
        rw [card_compl,Fintype.card_fin,card_erase_of_mem ha]
        omega
    · exact fun y hy z hz eq => (inv y hy).symm.trans ((congrArg F eq).trans (inv z hz))
  have eq : (low S k).card + R.card = (edges S).card := card_filter_add_card_filter_not _
  omega

lemma sum_at (S : Finset (Finset (Fin n))) (hs : Closed S) {k : ℕ} (hk : k ≤ n) :
    (S.filter fun C => C.card ≤ k).card + (S.filter fun C => C.card ≤ n-k).card ≤
    S.card + (S.filter fun C => C.card = k).card := by
  let I := S.filter fun C => C.card ≤ k
  let J := S.filter fun C => k ≤ C.card
  have flipped : (S.filter fun C => C.card ≤ n-k).card ≤ J.card := by
    apply card_le_card_of_injOn (fun C => Cᶜ)
    · intro C hc
      obtain ⟨hc,le⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨hs _ hc,by rw [card_compl,Fintype.card_fin]; omega⟩
    · exact fun C _ D _ eq => compl_injective eq
  have hu : I ∪ J ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have hi : I ∩ J ⊆ S.filter fun C => C.card = k := by
    intro C hc
    obtain ⟨u,v⟩ := mem_inter.mp hc
    exact mem_filter.mpr ⟨(mem_filter.mp u).1,le_antisymm (mem_filter.mp u).2 (mem_filter.mp v).2⟩
  exact (Nat.add_le_add le_rfl flipped).trans
    ((card_union_add_card_inter I J).ge.trans (Nat.add_le_add (card_le_card hu) (card_le_card hi)))

lemma sparse_rank (S : Finset (Finset (Fin n))) (hn : 100 ≤ n) :
    ∃ k, 5*k ≤ 3*n ∧ 5*(n-k) ≤ 3*n ∧
      n * (S.filter fun C => C.card = k).card ≤ 6*S.card := by
  let R := Icc ((2*n+4)/5) (3*n/5)
  have hR : n ≤ 6 * R.card := by dsimp [R]; rw [Nat.card_Icc]; omega
  have hpos : 0 < R.card := by omega
  have hlt := Nat.lt_mul_div_succ S.card hpos
  obtain ⟨k,hk,hf⟩ := exists_card_fiber_lt_of_card_lt_mul (f := Finset.card) hlt
  have u := mem_Icc.mp hk
  refine ⟨k,by omega,by omega,?_⟩
  calc
    _ ≤ 6 * R.card * (S.card / R.card) :=
      Nat.mul_le_mul hR (Nat.le_of_lt_succ hf)
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

lemma edge_bound (h : split_sides_two_weakly_compatible S)
    (hs : Closed S) (hf : Free S) (hn : 100 ≤ n) :
    n * (edges S).card ≤ (2*n+12)*S.card + 6*n^3 := by
  obtain ⟨k,hk,hk',le⟩ := sparse_rank S hn
  have m := flip_bound S hs k
  have e := m.trans (Nat.add_le_add (low_bound h hs hf hk) (low_bound h hs hf hk'))
  have z : (edges S).card ≤ 2 * (S.card + (S.filter fun C => C.card = k).card) + 6*n^2 := by
    have t := sum_at S hs (k:=k) (by omega)
    omega
  nlinarith only [Nat.mul_le_mul_left n z,le]

lemma all_drops (S : Finset (Finset (Fin n))) :
    n*S.card ≤ (∑ x : Fin n, (Tr S (univ.erase x)).card) + (edges S).card := by
  have maps : Set.MapsTo (fun z : Fin n × Finset (Fin n) => z.1) (↑(edges S)) (↑(univ : Finset (Fin n))) :=
    fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise maps,← sum_add_distrib]
  have u := sum_le_sum (s := (univ : Finset (Fin n))) (fun x _ => puncture S x)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using u

noncomputable def wt (n : ℕ) : ℝ := (n:ℝ)^2 - 64*n + 4096
noncomputable def mass (n : ℕ) : ℝ := 1 + (harmonic n : ℝ)
noncomputable def budget (K : ℝ) (n : ℕ) := K * wt n * mass n

lemma wt_pos (n : ℕ) : 1 ≤ wt n := by
  unfold wt
  nlinarith [sq_nonneg ((n:ℝ)-32)]

lemma mass_succ (n : ℕ) : mass (n+1) = mass n + ((n:ℝ)+1)⁻¹ := by
  simp only [mass,harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,Nat.cast_add,
    Nat.cast_one,Rat.cast_one,add_assoc]

lemma mass_mono : Monotone mass := by
  apply monotone_nat_of_le_succ
  intro n
  rw [mass_succ]
  exact le_add_of_nonneg_right (by positivity)

lemma mass_pos (n : ℕ) : 1 ≤ mass n := by
  simpa [mass] using mass_mono (Nat.zero_le n)

lemma cut_arith (K : ℝ) (hk : 128 ≤ K) (d a : ℕ) (ha : 4 ≤ a)
    (ha' : 5*a ≤ 3*(d+a)) (hn : 20000 ≤ d+a) :
    budget K (d+3) + 2 * budget K a + 8 * (d:ℝ) * a ≤ budget K (d+a) := by
  have hn' : (20000:ℝ) ≤ d + (a:ℝ) := by exact_mod_cast hn
  have ha₁ : (4:ℝ) ≤ a := by exact_mod_cast ha
  have ha₂ : 5*(a:ℝ) ≤ 3*(d+(a:ℝ)) := by exact_mod_cast ha'
  have hd : (7900:ℝ) ≤ d := by linarith
  have had : (0:ℝ) ≤ d*(a:ℝ) := by positivity
  have gap : wt (d+3) + 2*wt a + (d:ℝ)*a / 16 ≤ wt (d+a) := by
    unfold wt
    push_cast
    by_cases lo : (a:ℝ) ≤ 32
    · nlinarith only [lo,ha₁,hd,mul_nonneg (sub_nonneg.mpr ha₁)
        (show (0:ℝ) ≤ d by positivity),sq_nonneg ((a:ℝ)-4),
        mul_nonneg (sub_nonneg.mpr ha₁) (sub_nonneg.mpr lo)]
    · have hlo : (32:ℝ) ≤ a := le_of_not_ge lo
      nlinarith only [ha₂,hlo,hd,mul_nonneg (sub_nonneg.mpr hlo)
        (show (0:ℝ) ≤ d by positivity),mul_le_mul_of_nonneg_left ha₂ (show (0:ℝ) ≤ a by positivity)]
  have h0 : 0 ≤ K := by linarith
  have w1 : 0 ≤ wt (d+3) := by linarith [wt_pos (d+3)]
  have w2 : 0 ≤ wt a := by linarith [wt_pos a]
  have b1 := mul_le_mul_of_nonneg_left (mass_mono (show d+3 ≤ d+a by omega))
    (mul_nonneg h0 w1)
  have b2 := mul_le_mul_of_nonneg_left (mass_mono (show a ≤ d+a by omega))
    (mul_nonneg h0 w2)
  have hm := mass_pos (d+a)
  have l := mul_le_mul_of_nonneg_left gap
    (mul_nonneg h0 (show 0 ≤ mass (d+a) by linarith))
  have savings := mul_le_mul_of_nonneg_right
    (show (128:ℝ) ≤ K * mass (d+a) by nlinarith only [hk,hm]) had
  unfold budget
  nlinarith only [b1,b2,l,savings]

lemma step_arith (K : ℝ) (hk : 128 ≤ K) (hn : 20000 ≤ n) (M : ℝ)
    (he : ((n:ℝ)^2-2*n-12)*M ≤ (n:ℝ)^2 * budget K (n-1) + 6*(n:ℝ)^3) :
    M ≤ budget K n := by
  have hn' : (20000:ℝ) ≤ n := by exact_mod_cast hn
  let L := (n:ℝ)^2 - 2*n - 12
  have hn0 : (0:ℝ) < n := by linarith
  have hl : (n:ℝ)^2 / 2 ≤ L := by unfold L; nlinarith
  have hw : (n:ℝ)^2 / 2 ≤ wt n := by unfold wt; nlinarith
  have hgap : (n:ℝ)^2 * wt (n-1) ≤ L * wt n := by
    unfold wt L
    rw [Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one]
    nlinarith
  have me : mass n = mass (n-1) + (n:ℝ)⁻¹ := by
    have e := mass_succ (n-1)
    rw [Nat.sub_add_cancel (by omega),Nat.cast_sub (by omega),Nat.cast_one,sub_add_cancel] at e
    exact e
  have w0 : 0 ≤ L := by nlinarith
  have l : 6*(n:ℝ)^3 ≤ L * (K * wt n) * (n:ℝ)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ hn0]
    have h1 := mul_le_mul hl hw (by positivity) w0
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ K by linarith)
    have h3 := mul_le_mul_of_nonneg_right hk (show 0 ≤ (n:ℝ)^4 by positivity)
    nlinarith only [h2,h3,show 0 ≤ (n:ℝ)^4 by positivity]
  have g := mul_le_mul_of_nonneg_left hgap (show 0 ≤ K * mass (n-1) by
    have := mass_pos (n-1)
    exact mul_nonneg (by linarith) (by linarith))
  apply le_of_mul_le_mul_left _ (show 0 < L by nlinarith)
  change L*M ≤ _ at he
  unfold budget at he ⊢
  rw [me]
  nlinarith only [g,he,l]

lemma free_step (K : ℝ) (hk : 128 ≤ K) (hn : 20000 ≤ n)
    (h : split_sides_two_weakly_compatible S) (hs : Closed S) (hf : Free S)
    (ih : ∀ A : Finset (Fin n), A.card < n → ((Tr S A).card : ℝ) ≤ budget K A.card) :
    (S.card : ℝ) ≤ budget K n := by
  have hp : (n:ℝ)*S.card ≤ (n:ℝ)*budget K (n-1) + (edges S).card := by
    have hnat := all_drops S
    have ne : (n:ℝ)*S.card ≤
        (∑ x : Fin n, ((Tr S (univ.erase x)).card:ℝ)) + (edges S).card := by exact_mod_cast hnat
    apply ne.trans
    apply add_le_add_left
    calc
      _ ≤ ∑ _x : Fin n, budget K (n-1) := by
        apply sum_le_sum
        intro x _
        have e : ((univ : Finset (Fin n)).erase x).card = n-1 := by
          rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
        simpa only [e] using ih (univ.erase x) (by omega)
      _ = _ := by simp
  have he : (n:ℝ)*(edges S).card ≤ (2*(n:ℝ)+12)*S.card + 6*(n:ℝ)^3 := by
    exact_mod_cast edge_bound h hs hf (by omega)
  apply step_arith K hk hn
  nlinarith only [he,mul_le_mul_of_nonneg_left hp (show (0:ℝ) ≤ n by positivity)]

lemma branch (K : ℝ) (hk : 128 ≤ K) (hn : 20000 ≤ n)
    (h : split_sides_two_weakly_compatible S) (hs : Closed S)
    (ih : ∀ A : Finset (Fin n), A.card < n → ((Tr S A).card : ℝ) ≤ budget K A.card) :
    (S.card : ℝ) ≤ budget K n := by
  by_cases hf : Free S
  · exact free_step K hk hn h hs hf ih
  unfold Free at hf
  obtain ⟨A,P,f,ha,ha'⟩ := not_not.mp hf
  have na := card_le_univ A
  rw [Fintype.card_fin] at na
  have nn : A.card + Aᶜ.card = n := by
    rw [card_compl,Fintype.card_fin]; omega
  have np : (A ∪ P).card = A.card+3 := by rw [card_union_of_disjoint f.2.1,f.1]
  have h1 := ih (A ∪ P) (by omega)
  have h2 := ih Aᶜ (by omega)
  rw [np] at h1
  have he : (S.card:ℝ) ≤ (Tr S (A ∪ P)).card + 2 * ((Tr S Aᶜ).card:ℝ) +
      8 * (A.card:ℝ) * Aᶜ.card := by exact_mod_cast cut h hs f
  have hb := cut_arith K hk A.card Aᶜ.card ha (by omega) (by omega)
  rw [nn] at hb
  linarith only [h1,h2,he,hb]

lemma bound (K : ℝ) (hk : 128 ≤ K) (hk' : (2:ℝ)^20000 ≤ K)
    (n : ℕ) (S : Finset (Finset (Fin n))) (h : split_sides_two_weakly_compatible S) :
    (S.card:ℝ) ≤ budget K n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 20000 ≤ n
    · obtain ⟨T,st,hs,hT⟩ := closed_hull h
      apply le_trans (Nat.cast_le.mpr (card_le_card st))
      apply branch K hk hn hT hs
      intro A lt
      obtain ⟨Z,hz,le⟩ := relabel hT A
      exact le_trans (Nat.cast_le.mpr le) (ih A.card lt Z hz)
    · have he : S.card ≤ 2^n := by
        simpa only [Fintype.card_finset,Fintype.card_fin] using card_le_univ S
      have hk0 : (0:ℝ) ≤ K := le_trans (by norm_num : (0:ℝ) ≤ 128) hk
      have hw := wt_pos n
      have hm := mass_pos n
      calc
        _ ≤ (2:ℝ)^n := by exact_mod_cast he
        _ ≤ (2:ℝ)^20000 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ K := hk'
        _ ≤ budget K n := by
          unfold budget
          exact (le_mul_of_one_le_right hk0 hw).trans
            (le_mul_of_one_le_right (mul_nonneg hk0 (zero_le_one.trans hw)) hm)

lemma final_bound : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (S : Finset (Finset (Fin n))), 1 ≤ n →
    split_sides_two_weakly_compatible S →
    (S.card:ℝ) ≤ C * (n:ℝ)^2 * (1 + Real.log n) := by
  let K : ℝ := max 128 (2^20000)
  have hk : 128 ≤ K := le_max_left _ _
  have hk' : (2:ℝ)^20000 ≤ K := le_max_right _ _
  have hk0 : (0:ℝ) < K := lt_of_lt_of_le (by norm_num : (0:ℝ) < 128) hk
  refine ⟨K*4097*2,by positivity,?_⟩
  intro n S hn h
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hw : wt n ≤ 4097 * (n:ℝ)^2 := by unfold wt; nlinarith
  have hm : mass n ≤ 2 * (1 + Real.log n) := by
    unfold mass
    linarith [harmonic_le_one_add_log n,Real.log_nonneg hn']
  have h0 : 0 ≤ mass n := by linarith [mass_pos n]
  apply (bound K hk hk' n S h).trans
  calc
    budget K n ≤ K * (4097 * (n:ℝ)^2) * (2 * (1 + Real.log n)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hw hk0.le) hm h0 (by positivity)
    _ = _ := by ring

end OP2807.Log

theorem two_weakly_compatible_split_system_logarithmic_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (S : Finset (Finset (Fin n))), 1 ≤ n →
      split_sides_two_weakly_compatible S →
      (S.card:ℝ) ≤ C * (n:ℝ)^2 * (1 + Real.log n) := by
  exact OP2807.Log.final_bound
