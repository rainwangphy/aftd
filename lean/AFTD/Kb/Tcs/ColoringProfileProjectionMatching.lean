import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionKernel
import AFTD.Kb.Tcs.ColoringProfileProjectionDifferences
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileRunningToNested

/-!
# coloring_profile_projection_matching

Topic: information   Node: 4f760cc8d948

Provenance: original. Related work: OP-4256, IN-3473, toward coloring_profile_nested_shared_optimum and the ordered block test. The growth formula in arXiv:2612.27023 and the bounded-size regime of arXiv:2612.29650, Theorem 11. Extends the earlier three-row projection by squarefree subset convolution. See state/campaigns/color3473/Projection.md.

Fix natural n,m and a finite family F of subsets of Fin n. At real 0 < z < 1 with real budget E assume ColoringProjection.Rec F z W, the signed deletion recurrence with activity z, and ColoringProjection.Safe F z E. Append any indexed list J of m subsets of Fin n. Assume ColoringProjection.Rec (F ∪ rows J) z V with the same z. Take subsets G,D of Fin n with Disjoint G D such that for each x in G and every i, x is outside J i, and touchAll J D holds. There exists h on all subsets of Fin n that is everywhere nonnegative. For every x in Fin n, including x in G, h({x}) equals z times ColoringProjection.ratio F W G x, namely z W(G minus N(F,x))/W(G). For all subsets A,O satisfying Disjoint G A and Disjoint O (G ∪ A), the sum of h({x} ∪ t)/(1−z)^|t| over x in O and t contained in A is at most |O|z + E. Define the grouped weights q = lump J D (ok (rows J) h) and b = lump J D (ok (rows J) (fee z h)). The signed matching recurrence matching q P holds for P(T) = V(G ∪ act J D T)/W(G). For every support U, 0 ≤ q U. For every U, q U ≤ b U. For every i, through b i ≤ |D ∩ J i|z + E.
-/

namespace ColoringKernel
noncomputable section
open Finset ColoringDiff ColoringProjection ColoringScan
open scoped Classical
variable {n m : ℕ} {s t A B G R : Finset (Fin n)} {x : Fin n}
variable {F H : Finset (Finset (Fin n))} {z : ℝ} {W V h : SetFn n}

def zone (H : Finset (Finset (Fin n))) (t : Finset (Fin n)) :=
  t.biUnion (N H)

def ok (H : Finset (Finset (Fin n))) (h : SetFn n) (t : Finset (Fin n)) :=
  if clean H t then h t else 0

lemma joint (st : Disjoint s t) :
    clean H (s ∪ t) ↔ clean H s ∧ clean H t ∧ Disjoint t (zone H s) := by
  constructor
  · intro u
    refine ⟨fun i hi j hj => u _ (mem_union_left _ hi) _ (mem_union_left _ hj),
      fun i hi j hj => u _ (mem_union_right _ hi) _ (mem_union_right _ hj),?_⟩
    refine disjoint_left.mpr fun i hi hs => ?_
    obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hs
    exact u _ (mem_union_left _ hj) _ (mem_union_right _ hi)
      (fun e => disjoint_left.mp st (e ▸ hj) hi) hj'
  · rintro ⟨a,b,c⟩ i hi j hj ne
    rcases mem_union.mp hi with u|u <;> rcases mem_union.mp hj with v|v
    · exact a i u j v ne
    · exact fun p => disjoint_left.mp c v (mem_biUnion.mpr ⟨i,u,p⟩)
    · exact fun p => disjoint_left.mp c u (mem_biUnion.mpr ⟨j,v,covNeighbor p⟩)
    · exact b i u j v ne

lemma neigh_union (F H : Finset (Finset (Fin n))) (x : Fin n) :
    N (F ∪ H) x = N F x ∪ N H x := by
  ext i
  simp only [N,mem_biUnion,mem_filter,mem_union]
  grind

lemma stay (r : Rec F z W) (p : Rec (F ∪ H) z V)
    (off : ∀ x ∈ G, ∀ R ∈ H, x ∉ R) :
    V G = W G := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    cases G using Finset.induction_on with
    | empty => exact p.1.trans r.1.symm
    | @insert a G ha =>
      have sub (t : Finset (Fin n)) (st : t ⊆ G) : V t = W t :=
        ih t ⟨st.trans (subset_insert ..),fun e => ha (st (e (mem_insert_self ..)))⟩
          (fun x hx => off x (mem_insert_of_mem (st hx)))
      have e : N H a = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨R,hR,-⟩ := mem_biUnion.mp hx
        exact off a (mem_insert_self ..) R (mem_filter.mp hR).1 (mem_filter.mp hR).2
      rw [p.2 _ _ ha,r.2 _ _ ha,neigh_union,e,union_empty,sub _ (Subset.refl _),
        sub _ sdiff_subset]

lemma marked (r : Rec F z W) (p : Rec (F ∪ H) z V)
    (off : ∀ x ∈ G, ∀ R ∈ H, x ∉ R) (t : Finset (Fin n)) :
    moment (F ∪ H) z V G t = ok H (moment F z W G) t := by
  have c : clean (F ∪ H) t ↔ clean H t ∧ clean F t := by
    simp only [clean,neigh_union,mem_union,not_or]
    grind
  have e : G \ t.biUnion (N (F ∪ H)) = G \ t.biUnion (N F) := by
    ext i
    simp only [mem_sdiff,mem_biUnion,neigh_union,mem_union]
    constructor
    · exact fun a => ⟨a.1,fun ⟨x,hx,k⟩ => a.2 ⟨x,hx,.inl k⟩⟩
    rintro ⟨a,b⟩
    refine ⟨a,?_⟩
    rintro ⟨x,hx,k|k⟩
    · exact b ⟨x,hx,k⟩
    obtain ⟨R,hR,hi⟩ := mem_biUnion.mp k
    exact off i a R (mem_filter.mp hR).1 hi
  have eq := stay (G := G \ t.biUnion (N F)) r p (fun i hi => off i (mem_sdiff.mp hi).1)
  simp only [moment,ok,c,e,eq]
  split_ifs <;> first | rfl | tauto

lemma marked_sum (r : Rec F z W) (p : Rec (F ∪ H) z V)
    (off : ∀ x ∈ G, ∀ R ∈ H, x ∉ R) (d : Disjoint G A) :
    ∑ t ∈ A.powerset, ok H (moment F z W G) t = V (G ∪ A) := by
  simp_rw [← marked r p off]
  exact sum_moment p d

def markedRec (f h : SetFn n) : Prop :=
  ∀ t x, x ∉ t → f (insert x t) =
    -∑ u ∈ t.powerset, h (insert x u) * f (t \ u)

lemma split_mark {f : SetFn n} (recf : markedRec f h) (hx : x ∉ A) :
    ∑ b ∈ A.powerset, ok H f (insert x b) =
     -∑ t ∈ A.powerset, ok H h (insert x t) *
       ∑ u ∈ ((A \ t) \ zone H (insert x t)).powerset, ok H f u := by
  let p (t u : Finset (Fin n)) := ok H h (insert x t) *
      mask (zone H (insert x t)) (ok H f) u
  have e (b : Finset (Fin n)) (hb : b ∈ A.powerset) :
      ok H f (insert x b) = -∑ t ∈ b.powerset, p t (b \ t) := by
    have xb := notMem_mono (mem_powerset.mp hb) hx
    have mov (t : Finset (Fin n)) (ht : t ∈ b.powerset) :
        p t (b \ t) =
          if clean H (insert x b) then h (insert x t) * f (b \ t) else 0 := by
      have d : Disjoint (insert x t) (b \ t) := by
        rw [disjoint_insert_left]
        exact ⟨fun m => xb (mem_sdiff.mp m).1,disjoint_left.mpr fun _ h y => (mem_sdiff.mp y).2 h⟩
      have eq : (insert x t) ∪ (b \ t) = insert x b := by
        ext i
        have a : i ∈ t → i ∈ b := fun h => mem_powerset.mp ht h
        simp only [mem_insert,mem_union,mem_sdiff]
        tauto
      have c := joint (H := H) d
      rw [eq] at c
      simp only [p,mask,ok,c]
      split_ifs <;> first | ring1 | tauto
    rw [sum_congr rfl mov]
    simp only [ok,recf b x xb]
    by_cases c : clean H (insert x b) <;> simp [c]
  rw [sum_congr rfl e,sum_neg_distrib,flip A p]
  simp only [p,← mul_sum,mask_sum]

lemma one_mark (x : Fin n) (hx : x ∈ A) (f : SetFn n) :
    ∑ u ∈ A.powerset, (if x ∈ u then f u else 0) =
      ∑ b ∈ (A.erase x).powerset, f (insert x b) := by
  have eq := sum_powerset_insert (notMem_erase x A) (fun u => if x ∈ u then f u else (0:ℝ))
  rw [insert_erase hx] at eq
  have e : ∑ u ∈ (A.erase x).powerset, (if x ∈ u then f u else 0) = 0 :=
    sum_eq_zero fun u hu => if_neg (notMem_mono (mem_powerset.mp hu) (notMem_erase x A))
  rw [eq,e,zero_add]
  simp

lemma one_row_sum (H : Finset (Finset (Fin n))) (h : SetFn n) (R A : Finset (Fin n))
    (hr : R ∈ H) :
    ∑ u ∈ A.powerset, (if ¬Disjoint u R then ok H h u else 0) =
      ∑ x ∈ A ∩ R, ∑ b ∈ (A.erase x).powerset, ok H h (insert x b) := by
  calc
    _ = ∑ u ∈ A.powerset, ∑ x ∈ A ∩ R, if x ∈ u then ok H h u else 0 := by
      apply sum_congr rfl
      intro u hu
      by_cases c : clean H u
      · by_cases off : Disjoint u R
        · rw [if_neg (not_not.mpr off)]
          symm
          exact sum_eq_zero fun i hi => if_neg fun m => disjoint_left.mp off m (mem_inter.mp hi).2
        obtain ⟨x,hx,rx⟩ := not_disjoint_iff.mp off
        rw [if_pos off,sum_eq_single_of_mem x (mem_inter.mpr ⟨mem_powerset.mp hu hx,rx⟩),if_pos hx]
        intro y hy ne
        exact if_neg fun p => c x hx y p ne.symm
          (mem_biUnion.mpr ⟨R,mem_filter.mpr ⟨hr,rx⟩,(mem_inter.mp hy).2⟩)
      simp [ok,c]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun i hi => one_mark i (mem_inter.mp hi).1 _

lemma project_row (r : Rec F z W) (p : Rec (F ∪ H) z V)
    (off : ∀ x ∈ G, ∀ R ∈ H, x ∉ R) (d : Disjoint G A) (hr : R ∈ H)
    (touch : ∀ x ∈ A, ∃ R ∈ H, x ∈ R) (recf : markedRec (moment F z W G) h) :
    V (G ∪ A) = V (G ∪ (A \ R)) -
      ∑ u ∈ A.powerset, if ¬ Disjoint u R then ok H h u * V (G ∪ (A \ zone H u)) else 0 := by
  let f := moment F z W G
  have eq (x : Fin n) (hx : x ∈ A ∩ R) :
      ∑ b ∈ (A.erase x).powerset, ok H f (insert x b) =
        -∑ t ∈ (A.erase x).powerset, ok H
          (fun u => h u * V (G ∪ (A \ zone H u))) (insert x t) := by
    rw [split_mark recf (notMem_erase x A)]
    congr 1
    apply sum_congr rfl
    intro t ht
    have sub (u : Finset (Fin n)) (hu : u ⊆ A) : u ⊆ zone H u := by
      intro a ha
      obtain ⟨Q,hQ,q⟩ := touch a (hu ha)
      exact mem_biUnion.mpr ⟨a,ha,mem_biUnion.mpr ⟨Q,mem_filter.mpr ⟨hQ,q⟩,q⟩⟩
    have inc := sub (insert x t) (insert_subset (mem_inter.mp hx).1
      ((mem_powerset.mp ht).trans (erase_subset ..)))
    have e : ((A.erase x) \ t) \ zone H (insert x t) = A \ zone H (insert x t) := by
      ext a
      have lt : a ∈ insert x t → a ∈ zone H (insert x t) := fun h => inc h
      simp only [mem_sdiff,mem_erase,mem_insert] at lt ⊢
      tauto
    rw [e,marked_sum r p off (d.mono_right sdiff_subset)]
    simp only [ok,ite_mul,zero_mul]
  have e := sum_congr rfl eq
  rw [sum_neg_distrib,← one_row_sum H f _ _ hr,← one_row_sum _ _ _ _ hr] at e
  have parts : V (G ∪ A) = V (G ∪ (A \ R)) +
      ∑ u ∈ A.powerset, if ¬ Disjoint u R then ok H f u else 0 := by
    rw [← marked_sum r p off d,← marked_sum r p off (d.mono_right sdiff_subset),
      ← mask_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro u hu
    dsimp [f,mask]
    by_cases m : Disjoint u R <;> simp [m]
  rw [parts,e,sub_eq_add_neg]
  simp only [ok,ite_mul,zero_mul]

variable {D : Finset (Fin n)} {J : Fin m → Finset (Fin n)} {T : Finset (Fin m)} {i : Fin m}
def rows (J : Fin m → Finset (Fin n)) := (univ.image J)
def hits (J : Fin m → Finset (Fin n)) (u : Finset (Fin n)) :=
  univ.filter fun i => ¬ Disjoint u (J i)
def act (J : Fin m → Finset (Fin n)) (D : Finset (Fin n)) (T : Finset (Fin m)) :=
  D.filter fun x => hits J {x} ⊆ T

lemma hit (J : Fin m → Finset (Fin n)) (u : Finset (Fin n)) (i : Fin m) :
    i ∈ hits J u ↔ ¬ Disjoint u (J i) := by simp [hits]

lemma hit1 (J : Fin m → Finset (Fin n)) (x : Fin n) (i : Fin m) :
    i ∈ hits J {x} ↔ x ∈ J i := by simp [hit]

lemma subset_act : s ⊆ act J D T ↔ s ⊆ D ∧ hits J s ⊆ T := by
  simp only [act,subset_iff,mem_filter,hit,not_disjoint_iff,mem_singleton]
  grind

lemma act_erase (J : Fin m → Finset (Fin n)) (D : Finset (Fin n)) (T : Finset (Fin m))
    (i : Fin m) : act J D (T.erase i) = act J D T \ J i := by
  ext x
  simp only [act,mem_filter,mem_sdiff,subset_iff,mem_erase,hit1]
  grind

lemma zone_hit (J : Fin m → Finset (Fin n)) (u : Finset (Fin n)) (x : Fin n) :
    x ∈ zone (rows J) u ↔ ∃ i ∈ hits J u, x ∈ J i := by
  simp only [zone,mem_biUnion,N,rows,mem_filter,mem_image,mem_univ,true_and,hit,
    not_disjoint_iff]
  grind

lemma act_sub (J : Fin m → Finset (Fin n)) (D : Finset (Fin n)) (T : Finset (Fin m))
    (u : Finset (Fin n)) : act J D (T \ hits J u) = act J D T \ zone (rows J) u := by
  ext x
  simp only [act,mem_filter,mem_sdiff,zone_hit,subset_iff,hit1]
  grind

def lump (J : Fin m → Finset (Fin n)) (D : Finset (Fin n))
    (w : SetFn n) (T : Finset (Fin m)) : ℝ :=
  ∑ u ∈ D.powerset, if hits J u = T then w u else 0

lemma lump_sum (J : Fin m → Finset (Fin n)) (D : Finset (Fin n)) (w : SetFn n)
    (g : SetFn m) (T : Finset (Fin m)) :
    ∑ U ∈ T.powerset, lump J D w U * g U =
      ∑ u ∈ (act J D T).powerset, w u * g (hits J u) := by
  simp only [lump,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  have eq : (act J D T).powerset = (D.powerset.filter fun u => hits J u ⊆ T) := by
    ext u
    simp [subset_act]
  rw [eq,sum_filter]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : hits J u ⊆ T
  · rw [if_pos h,sum_eq_single_of_mem (hits J u) (mem_powerset.mpr h)]
    · simp
    · exact fun U _ ne => if_neg ne.symm
  rw [if_neg h]
  apply sum_eq_zero
  exact fun U hu => if_neg fun (e : hits J u = U) => h (e.symm ▸ mem_powerset.mp hu)

def matching (q P : SetFn m) : Prop :=
  P ∅ = 1 ∧ ∀ T : Finset (Fin m), ∀ i ∈ T,
    P T = P (T.erase i) -
      ∑ U ∈ T.powerset, if i ∈ U then q U * P (T \ U) else 0

def touchAll (J : Fin m → Finset (Fin n)) (D : Finset (Fin n)) :=
  ∀ x ∈ D, ∃ i, x ∈ J i

lemma tag_all (touch : touchAll J D) : act J D ∅ = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x h => ?_
  obtain ⟨i,hx⟩ := touch x (mem_filter.mp h).1
  exact notMem_empty _ ((mem_filter.mp h).2 ((hit1 ..).mpr hx))

lemma projecting (r : Rec F z W) (pos : ∀ G, 0 < W G) (p : Rec (F ∪ rows J) z V)
    (off : ∀ x ∈ G, ∀ i, x ∉ J i) (d : Disjoint G D) (touch : touchAll J D)
    (recf : markedRec (moment F z W G) h) :
    matching (lump J D (ok (rows J) h)) (fun T => V (G ∪ act J D T) / W G) := by
  have off' : ∀ x ∈ G, ∀ R ∈ rows J, x ∉ R := by
    intro x hx R hR
    obtain ⟨i,-,rfl⟩ := mem_image.mp hR
    exact off _ hx _
  unfold matching
  dsimp only
  constructor
  · rw [tag_all touch,union_empty,stay r p off',div_self (pos G).ne']
  intro T i _
  have ta : ∀ x ∈ act J D T, ∃ R ∈ rows J, x ∈ R := by
    intro x hx
    obtain ⟨j,hj⟩ := touch x (mem_filter.mp hx).1
    exact ⟨_,mem_image_of_mem J (mem_univ j),hj⟩
  have e := project_row (A := act J D T) r p off' (d.mono_right (filter_subset _ _))
    (mem_image_of_mem J (mem_univ i) : J i ∈ rows J) ta recf
  have l := lump_sum J D (ok (rows J) h)
    (fun U => if i ∈ U then V (G ∪ act J D (T \ U)) / W G else 0) T
  simp only [mul_ite,mul_zero,hit,act_sub] at l
  rw [act_erase, l,e,sub_div,sum_div]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  simp only [ite_div,zero_div,mul_div_assoc]

def through (q : SetFn m) (i : Fin m) :=
  ∑ U : Finset (Fin m), if i ∈ U then q U else 0

lemma through_eq (J : Fin m → Finset (Fin n)) (D : Finset (Fin n))
    (h : SetFn n) (i : Fin m) :
    through (lump J D (ok (rows J) h)) i =
    ∑ x ∈ D ∩ J i, ∑ t ∈ (D.erase x).powerset, ok (rows J) h (insert x t) := by
  have l := lump_sum J D (ok (rows J) h)
    (fun U => if i ∈ U then 1 else 0) univ
  have top : act J D univ = D := by ext x; simp [act]
  simp only [mul_ite,mul_one,mul_zero,hit,top,powerset_univ] at l
  exact l.trans (one_row_sum (rows J) h _ _ (mem_image_of_mem J (mem_univ i)))

lemma no_double {x : Fin n} (hx : x ∈ J i) (ht : x ∉ t)
    (clean' : clean (rows J) (insert x t)) : Disjoint t (J i) := by
  refine disjoint_left.mpr fun y hy hj => clean' _ (mem_insert_self ..) _
    (mem_insert_of_mem hy) (ne_of_mem_of_not_mem hy ht).symm ?_
  exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_image_of_mem J (mem_univ i),hx⟩,hj⟩

def fee (z : ℝ) (h : SetFn n) : SetFn n :=
  fun s => h s / (1-z)^(s.card-1)

lemma fee_bound {E : ℝ} (zz : z < 1) (pos : ∀ t, 0 ≤ h t)
    (bound : ∀ A O, Disjoint G A → Disjoint O (G ∪ A) →
        ∑ x ∈ O, ∑ t ∈ A.powerset, h (insert x t) / (1-z)^t.card ≤ (O.card:ℝ)*z + E)
    (d : Disjoint G D) (i : Fin m) :
    through (lump J D (ok (rows J) (fee z h))) i ≤ ((D ∩ J i).card:ℝ)*z + E := by
  have dd : Disjoint (D ∩ J i) (G ∪ D \ J i) := by
    simp only [disjoint_left,mem_inter,mem_union,mem_sdiff]
    have := disjoint_left.mp d
    grind
  rw [through_eq]
  apply le_trans _ (bound (D \ J i) _ (d.mono_right sdiff_subset) dd)
  apply sum_le_sum
  intro x hx
  have e := (mem_inter.mp hx).2
  have eq : ((D.erase x).powerset.filter (fun t => Disjoint t (J i))) = (D \ J i).powerset := by
    ext t
    simp only [mem_filter,mem_powerset,subset_iff,mem_erase,disjoint_left,mem_sdiff]
    grind
  rw [← eq,sum_filter]
  apply sum_le_sum
  intro t ht
  have xt := notMem_mono (mem_powerset.mp ht) (notMem_erase x D)
  by_cases c : clean (rows J) (insert x t)
  · simp [ok,c,no_double e xt c,fee,card_insert_of_notMem xt]
  simp only [ok,if_neg c]
  split
  · exact div_nonneg (pos _) (by positivity)
  · exact le_rfl

lemma weigh (J : Fin m → Finset (Fin n)) (D : Finset (Fin n)) (z : ℝ) (h : SetFn n)
    (zp : 0 < z) (zz : z < 1) (pos : ∀ t, 0 ≤ h t) :
    (∀ U, 0 ≤ lump J D (ok (rows J) h) U) ∧
      ∀ U, lump J D (ok (rows J) h) U ≤ lump J D (ok (rows J) (fee z h)) U := by
  constructor
  · intro U
    refine sum_nonneg fun u _ => ?_
    simp only [ok]
    split_ifs <;> first | exact pos _ | exact le_rfl
  · intro U
    refine sum_le_sum fun u _ => ?_
    have h1 : (1-z)^(u.card-1) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr zz.le) (sub_le_self (1:ℝ) zp.le)
    have hl : h u ≤ fee z h u := (le_div_iff₀ (by positivity : 0 < (1-z)^(u.card-1))).mpr
      (mul_le_of_le_one_right (pos _) h1)
    simp only [ok]
    split_ifs <;> first | exact hl | exact le_rfl

end
end ColoringKernel

open Finset ColoringKernel ColoringProjection ColoringDiff in
theorem coloring_profile_projection_matching
    {n m : ℕ} {F : Finset (Finset (Fin n))} {z E : ℝ} {W V : Finset (Fin n) → ℝ}
    (zp : 0 < z) (zz : z < 1) (r : Rec F z W) (safe : Safe F z E)
    (J : Fin m → Finset (Fin n)) (p : Rec (F ∪ rows J) z V) (G D : Finset (Fin n))
    (off : ∀ x ∈ G, ∀ i, x ∉ J i) (d : Disjoint G D) (touch : touchAll J D) :
    ∃ h : Finset (Fin n) → ℝ,
      (∀ t, 0 ≤ h t) ∧ (∀ x, h {x} = z * ratio F W G x) ∧
      (∀ A O, Disjoint G A → Disjoint O (G ∪ A) →
        ∑ x ∈ O, ∑ t ∈ A.powerset, h (insert x t) / (1-z)^t.card ≤ (O.card:ℝ)*z + E) ∧
      let q := lump J D (ok (rows J) h)
      let b := lump J D (ok (rows J) (fee z h))
      matching q (fun T => V (G ∪ act J D T) / W G) ∧
      (∀ U, 0 ≤ q U) ∧ (∀ U, q U ≤ b U) ∧
      ∀ i, through b i ≤ ((D ∩ J i).card:ℝ)*z + E := by
  obtain ⟨h,_,totalh,base,marked,bound⟩ := coloring_profile_projection_kernel zp zz r safe
  have pos (t) : 0 ≤ h G t := totalh t 0 G
  have w := weigh J D z (h G) zp zz pos
  exact ⟨h G,pos,base G,bound G,projecting r (fun U => (safe _ r U).1) p off d touch
    (marked G), w.1,w.2,fee_bound zz pos (bound G) d⟩
