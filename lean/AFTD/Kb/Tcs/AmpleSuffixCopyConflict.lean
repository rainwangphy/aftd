import AFTD.Prelude
import AFTD.Kb.Tcs.AmpleSuffixProjectionCertificate
import AFTD.Kb.Tcs.AmpleSaturatedQueryLocality
import AFTD.Kb.Tcs.NotAmpleClassRepresentationFourAndUp
import AFTD.Kb.Tcs.ConceptClassShatters
import AFTD.Kb.Tcs.IsAmpleClass
import AFTD.Kb.Tcs.Code

/-!
# ample_suffix_copy_conflict

Topic: learning   Node: 03aad6158d57

Provenance: helper lemma. OP-4774, IN-3821. AFTD construction for the compression alternative of arXiv:2612.41877 Question 5.2. Negative side of the dependency bound. Uses the two implication paths from not_ample_class_representation_four_and_up. Only the missing five-coordinate patterns and swaps of two bits are used. Experiments 99936, 99997 and 100019.

Let f send coordinate subsets of SuffixMatrix.K to arbitrary Boolean words. Assume it covers every realized trace of SuffixMatrix.exampleC by some subset of the query of size at most four whenever the number of traces equals the number of such subsets. It cannot copy predictions across the specified switch x. That is, for some three-element set S missing x and some position i outside S and different from x, the predictions at i on S and on S with x adjoined differ.
-/

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

set_option maxHeartbeats 650000
namespace TightFace
open AmpleBlock Finset SatTrace
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] {Y Q A B : Finset X}
variable {f : Finset X → W X} {p : W X} {C : Finset (W X)} {d : ℕ}

def Onto (f : Finset X → W X) (Y : Finset X) :=
  ∀ Q ⊆ Y, ∀ v : W X, ∃ S : Finset X, S ⊆ Q ∧ matchAt Q (f S) v

lemma inj (h : Onto f Y) (qy : Q ⊆ Y)
    (a : A ⊆ Q) (b : B ⊆ Q) (e : matchAt Q (f A) (f B)) : A = B := by
  let F : ↥Q.powerset → Q → Bool := fun S i => f S.val i.val
  have bij : Function.Bijective F := by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨?_,by rw [Fintype.card_coe,card_powerset]; simp⟩
    intro w
    obtain ⟨S,sub,m⟩ := h Q qy (fun i => if h : i ∈ Q then w ⟨i,h⟩ else false)
    refine ⟨⟨S,mem_powerset.mpr sub⟩,?_⟩
    funext i
    exact (m i i.property).trans (dif_pos i.property)
  exact congrArg Subtype.val (bij.1 (a₁ := ⟨A,mem_powerset.mpr a⟩)
    (a₂ := ⟨B,mem_powerset.mpr b⟩) (funext fun i => e i i.property))

lemma next (h : Onto f Y) (i : X) (hi : i ∈ Y) :
    Onto (fun S => f (insert i S)) (Y.erase i) := by
  intro Q qs v
  obtain ⟨qy,iq⟩ := subset_erase.mp qs
  obtain ⟨A,aq,ma⟩ := h Q qy v
  let w := fun j => if j = i then !(f A i) else v j
  obtain ⟨B,bq,mb⟩ := h (insert i Q) (insert_subset_iff.mpr ⟨hi,qy⟩) w
  have bi : i ∈ B := by
    by_contra no
    have b : B ⊆ Q := by
      intro j hj
      rcases mem_insert.mp (bq hj) with rfl|h'
      · contradiction
      exact h'
    have e : A = B := inj h qy aq b (by
      intro j hj
      exact (ma j hj).trans ((mb j (mem_insert_of_mem hj)).trans
        (if_neg (fun e : j = i => iq (e ▸ hj)))).symm)
    subst B
    have p := mb i (mem_insert_self _ _)
    simp [w] at p
  refine ⟨B.erase i,?_,?_⟩
  · intro j hj
    exact (mem_insert.mp (bq (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
  change matchAt Q (f (insert i (B.erase i))) v
  rw [insert_erase bi]
  intro j hj
  exact (mb j (mem_insert_of_mem hj)).trans (if_neg (fun e : j = i => iq (e ▸ hj)))

lemma sep (h : Onto f Y) (a : A ⊆ Y) (b : B ⊆ Y)
    (e : ∀ i ∈ A ∪ B, i ∉ A ∩ B → f A i = f B i) : A = B := by
  suffices aux : ∀ n : ℕ, ∀ (Y A B : Finset X) (f : Finset X → W X),
      (A ∩ B).card ≤ n → Onto f Y → A ⊆ Y → B ⊆ Y →
      (∀ i ∈ A ∪ B, i ∉ A ∩ B → f A i = f B i) → A = B from
    aux _ Y A B f le_rfl h a b e
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Z S T g le hz sz tz agree
    by_cases ne : (S ∩ T).Nonempty
    · obtain ⟨i,hi⟩ := ne
      obtain ⟨si,ti⟩ := mem_inter.mp hi
      have lt : (S.erase i ∩ T.erase i).card < n := by
        apply lt_of_le_of_lt _ ((card_erase_lt_of_mem hi).trans_le le)
        apply card_le_card
        intro j hj
        simp only [mem_inter,mem_erase] at *
        tauto
      have eq := ih _ lt (Z.erase i) _ _ _ le_rfl (next hz i (sz si))
        (erase_subset_erase _ sz) (erase_subset_erase _ tz)
      rw [insert_erase si,insert_erase ti] at eq
      rw [← insert_erase si,← insert_erase ti,eq]
      intro j hj out
      simp only [mem_inter,mem_erase,mem_union] at hj out
      apply agree j <;> simp only [mem_union,mem_inter] <;> tauto
    exact inj hz (union_subset sz tz) subset_union_left subset_union_right
      (fun i hi => agree i hi (fun he => ne ⟨i,he⟩))

def AllBut (C : Finset (W X)) (Y : Finset X) (p : W X) :=
  ∀ v : W X, ¬matchAt Y v p → ∃ w ∈ C, matchAt Y w v

def Code (C : Finset (W X)) (d : ℕ) (f : Finset X → W X) :=
  ∀ Y : Finset X, sat C d Y → works C d f Y

def up (f : Finset X → W X) (Y : Finset X) (p : W X) (S : Finset X) :=
  if S = Y then p else f S

lemma sat_of (ha : is_ample_class C) (bd : ∀ S, concept_class_shatters C S → S.card ≤ d)
    (n : Y.card = d+1) (hp : AllBut C Y p) : sat C d Y := by
  unfold sat
  rw [SatTrace.card ha]
  congr 1
  ext S
  simp only [msg,mem_filter,mem_powerset,mem_lab]
  constructor
  · exact fun h => ⟨h.2,bd S h.1⟩
  rintro ⟨s,k⟩
  refine ⟨?_,s⟩
  obtain ⟨i,hi,out⟩ := not_subset.mp (show ¬Y ⊆ S from fun h => by
    have := card_le_card h
    omega)
  intro w
  let v := fun j => if h : j ∈ S then w ⟨j,h⟩ else !(p j)
  have e : ¬matchAt Y v p := by
    intro a
    have := a i hi
    simp [v,out] at this
  obtain ⟨u,hu,m⟩ := hp v e
  exact ⟨u,hu,fun j => (m j (s j.property)).trans (dif_pos j.property)⟩

lemma lift (ha : is_ample_class C) (bd : ∀ S, concept_class_shatters C S → S.card ≤ d)
    (hc : Code C d f) (n : Y.card = d+1) (hp : AllBut C Y p) : Onto (up f Y p) Y := by
  have hy := sat_of ha bd n hp
  intro Q qy v
  by_cases eq : Q = Y ∧ matchAt Q v p
  · refine ⟨Q,Subset.refl _,?_⟩
    intro i hi
    simpa only [up,if_pos eq.1] using (eq.2 i hi).symm
  have realized : ∃ w ∈ C, matchAt Q w v := by
    by_cases same : Q = Y
    · subst Q
      exact hp _ (fun h => eq ⟨rfl,h⟩)
    obtain ⟨i,hi,iq⟩ := not_subset.mp (show ¬Y ⊆ Q from fun e => same (Subset.antisymm qy e))
    let u := fun j => if j ∈ Q then v j else !(p j)
    have e : ¬matchAt Y u p := by
      intro a
      have := a i hi
      simp [u,iq] at this
    obtain ⟨w,hw,m⟩ := hp u e
    exact ⟨w,hw,fun j hj => (m j (qy hj)).trans (if_pos hj)⟩
  obtain ⟨w,hw,m⟩ := realized
  obtain ⟨S,sub,k,g⟩ := hc Q (hereditary ha bd hy qy) w hw
  have ne : S ≠ Y := by rintro rfl; omega
  refine ⟨S,sub,?_⟩
  unfold up
  rw [if_neg ne]
  exact fun j hj => (g j hj).trans (m j hj)

end
end TightFace

namespace SuffixMatrix
open Finset AmpleBlock AmpleTen TightFace
open scoped Classical
noncomputable section

lemma plus {n y p q : ℕ} (h : reach n y || (n == p && y == q)) :
    bits n y ∈ insert (bits p q) exampleC := by
  rcases Bool.or_eq_true_iff.mp h with h|h
  · exact mem_insert_of_mem (reaches h)
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  rw [h.1,h.2]
  exact mem_insert_self _ _

def cells (s y p q z : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (n,u)::us =>
    (if (reach n u || (n == p && u == q)) && (u < 1024) && (cyl y z 10).testBit u then
      cyl s n 10 else 0) ||| cells s y p q z us

def grid (s y p q : ℕ) : List Group → ℕ
  | [] => 0
  | (z,us)::gs =>
    (if cells s y p q z us == ones then cyl y z 10 else 0) ||| grid s y p q gs

lemma hit {s y p q z m : ℕ} {us : List (ℕ × ℕ)} (hm : m < 1024)
    (h : (cells s y p q z us).testBit m = true) :
    ∃ n u, bits n u ∈ insert (bits p q) exampleC ∧
      matchAt (supp s) (word m) (word n) ∧ matchAt (supp y) (word u) (word z) := by
  induction us with
  | nil => simp [cells] at h
  | cons a us ih =>
    obtain ⟨n,u⟩ := a
    rw [cells,Nat.testBit_or,Bool.or_eq_true_iff] at h
    rcases h with h|h
    · split at h
      · rename_i h'
        simp only [Bool.and_eq_true,decide_eq_true_eq] at h'
        exact ⟨n,u,plus h'.1.1,(cyl_spec s n hm).mp h,(cyl_spec y z h'.1.2).mp h'.2⟩
      simp at h
    exact ih h

lemma codes (w : W I) : ∃ m < 1024, word m = w := by
  obtain ⟨m,hm,eq⟩ := supp_surj (univ.filter fun i => w i = true)
  refine ⟨m,hm,?_⟩
  funext i
  have h : word m i = true ↔ w i = true := by
    rw [← mem_supp,eq,mem_filter]
    simp
  simpa using h

structure Hole (s y p q : ℕ) : Prop where
  card : (tile s y).card = 5
  all : AllBut exampleC (tile s y) (bits p q)


lemma hole {s y p q : ℕ} (gs : List Group)
    (c : weight s 10 + weight y 10 = 5) (h : grid s y p q gs = ones) : Hole s y p q := by
  refine ⟨by rw [tile_card,wt,wt,c],?_⟩
  intro w bad
  obtain ⟨m,hm,em⟩ := codes (fun i => w (Sum.inl i))
  obtain ⟨u,hu,eu⟩ := codes (fun i => w (Sum.inr i))
  have e : (grid s y p q gs).testBit u = true := h.symm ▸ ones_spec hu
  have aux : ∃ z us, cells s y p q z us = ones ∧ matchAt (supp y) (word u) (word z) := by
    clear h
    induction gs with
    | nil => simp [grid] at e
    | cons a gs ih =>
      obtain ⟨z,us⟩ := a
      rw [grid,Nat.testBit_or,Bool.or_eq_true_iff] at e
      rcases e with e|e
      · split at e
        · rename_i hz
          exact ⟨z,us,beq_iff_eq.mp hz,(cyl_spec y z hu).mp e⟩
        simp at e
      exact ih e
  obtain ⟨z,us,hc,matchz⟩ := aux
  obtain ⟨n,v,hv,mn,vz⟩ := hit (s := s) (y := y) (p := p) (q := q) (z := z)
    (us := us) hm (by rw [hc]; exact ones_spec hm)
  have right : matchAt (tile s y) w (bits n v) := by
    intro i hi
    cases i with
    | inl i => exact (congrFun em i).symm.trans (mn i (tilel.mp hi))
    | inr i => exact (congrFun eu i).symm.trans ((matchz i (tiler.mp hi)).trans
        (vz i (tiler.mp hi)).symm)
  exact ⟨_,(mem_insert.mp hv).resolve_left (fun e => bad (e ▸ right)),
    fun i hi => (right i hi).symm⟩

lemma oriented {f : MapK} (hf : Code exampleC 4 f)
    {s y p q : ℕ} (h : Hole s y p q) : Onto (up f (tile s y) (bits p q)) (tile s y) :=
  lift valid_example.1 valid_example.2 hf h.card h.all
end
end SuffixMatrix

namespace SuffixMatrix
open Finset AmpleBlock AmpleTen TightFace
open scoped Classical
noncomputable section
variable {s y p q : ℕ} {f : MapK} {A B S T : Finset K} {i j a b c d : K} {u v : Bool}

def x : K := Sum.inr 8

def Copy (f : MapK) : Prop := ∀ S : Finset K, S.card = 3 → x ∉ S →
  ∀ i : K, i ≠ x → i ∉ S → f (insert x S) i = f S i

def swap (f : MapK) (A B : Finset K) (i j : K) :=
  f A i ≠ f B i ∨ f A j ≠ f B j

def row (f : MapK) (A : Finset K) (i j : K) (u v : Bool) :=
  f A i ≠ u ∨ f A j ≠ v

lemma cols (hf : Code exampleC 4 f) (h : Hole s y p q) (A B : Finset K) (i j : K)
    (m : A ⊂ tile s y ∧ B ⊂ tile s y ∧ A ≠ B ∧
      ∀ k ∈ A ∪ B, k ∉ A ∩ B → k = i ∨ k = j) : swap f A B i j := by
  obtain ⟨ma,mb,ne,e⟩ := m
  unfold swap
  by_contra! same
  apply ne
  apply sep (oriented hf h) ma.1 mb.1
  intro k hk nk
  simp only [up,if_neg (ne_of_ssubset ma),if_neg (ne_of_ssubset mb)]
  rcases e k hk nk with rfl|rfl
  · exact same.1
  exact same.2

lemma rows (hf : Code exampleC 4 f) (h : Hole s y p q) (A : Finset K) (i j : K) (u v : Bool)
    (m : A ⊂ tile s y ∧ bits p q i = u ∧ bits p q j = v ∧
      ∀ k ∈ tile s y, k ∉ A → k = i ∨ k = j) : row f A i j u v := by
  obtain ⟨ma,rfl,rfl,e⟩ := m
  unfold row
  by_contra! same
  apply ne_of_ssubset ma
  apply sep (oriented hf h) ma.1 (Subset.refl _)
  intro k hk nk
  have kt := union_subset ma.1 (Subset.refl _) hk
  simp only [up,if_neg (ne_of_ssubset ma),if_pos rfl]
  rcases e k kt (fun a => nk (mem_inter.mpr ⟨a,kt⟩)) with rfl|rfl
  · exact same.1
  exact same.2

lemma zero (hf : Code exampleC 4 f) (hc : Copy f) (h : Hole s y p q)
    (A : Finset K) (i : K)
    (m : A.card = 3 ∧ x ∉ A ∧ i ≠ x ∧ i ∉ A ∧ insert x A ⊂ tile s y ∧
      bits p q i = true ∧ ∀ k ∈ tile s y, k ∉ insert x A → k = i) :
    f A i = false := by
  obtain ⟨k,n,r,a,t,b,e⟩ := m
  have w := rows hf h (insert x A) i i true true ⟨t,b,b,
    fun j hj nj => Or.inl (e j hj nj)⟩
  rw [← hc A k n i r a]
  exact Bool.eq_false_iff.mpr (or_self_iff.mp w)

def ZeroPair (f : MapK) (S : Finset K) (a b : K) : Prop :=
  f (insert a S) b = false ∧ f (insert b S) a = false ∧
    swap f (insert a S) (insert b S) a b

lemma pairhit (rk : row f T a b false false)
    (ra : row f (insert a S) i b u false)
    (rb : row f (insert b S) i a u false)
    (ca : swap f T (insert a S) i a) (cb : swap f T (insert b S) i b)
    (z : ZeroPair f S a b) (no : f T i ≠ u) :
    f (insert a S) a = false ∨ f (insert b S) b = false := by
  have hit (j : K) (h : f T j ≠ false) (hc : swap f T (insert j S) i j)
      (r : f (insert j S) i ≠ u) : f (insert j S) j = false := by
    have eq : f T i = f (insert j S) i :=
      (by decide : ∀ p q r : Bool, p ≠ r → q ≠ r → p = q) _ _ _ no r
    exact (by decide : ∀ p q : Bool, p ≠ false → p ≠ q → q = false)
      _ _ h (Or.resolve_left hc (not_not.mpr eq))
  exact Or.imp (fun e => hit a e ca (Or.resolve_right ra (not_not.mpr z.1)))
    (fun e => hit b e cb (Or.resolve_right rb (not_not.mpr z.2.1))) rk

lemma exclude (z : ZeroPair f S a b)
    (ea : f (insert a S) a = false) (eb : f (insert b S) b = false) : False := by
  exact Or.elim z.2.2 (fun h => h (ea.trans z.2.1.symm)) (fun h => h (z.1.trans eb.symm))

lemma inside (ab : f T i ≠ u → f (insert a S) a = false ∨ f (insert b S) b = false)
    (cd : f T i ≠ u → f (insert c S) c = false ∨ f (insert d S) d = false)
    (ac : ZeroPair f S a c) (ad : ZeroPair f S a d)
    (bc : ZeroPair f S b c) (bd : ZeroPair f S b d) : f T i = u := by
  by_contra no
  exact (ab no).elim (fun ha => (cd no).elim (exclude ac ha) (exclude ad ha))
    (fun hb => (cd no).elim (exclude bc hb) (exclude bd hb))

lemma row_step (r : row f T i j u v) (e : f T i = u) : f T j = !v :=
  (by decide : ∀ p q : Bool, p ≠ q → p = !q) _ _ (Or.resolve_left r (not_not.mpr e))

lemma col_step (r : swap f T S i j) (h : f T i = f S i) (z : f T j = v) : f S j = !v := by
  have n := Or.resolve_left r (not_not.mpr h)
  rw [z] at n
  exact (by decide : ∀ p q : Bool, p ≠ q → q = !p) _ _ n

end
end SuffixMatrix
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace SuffixMatrix
open TightFace Finset AmpleBlock AmpleTen
open scoped Classical
noncomputable section
lemma h31 : Hole 31 0 29 0 :=
  hole [(0,[(0,3),(1,3),(2,3),(3,3),(228,51),(133,3),(774,51),(103,51),(8,51),(9,51),(10,3),(43,51),(236,51),(109,51),(110,51),(111,51),(16,3),(17,3),(18,3),(19,51),(148,3),(149,3),(790,51),(791,51),(24,3),(25,3),(26,3),(795,51),(156,3),(29,0),(126,3),(799,51)])] (by decide +kernel) (by decide +kernel)
lemma h55 : Hole 55 0 4 0 :=
  hole [(0,[(0,3),(1,3),(2,3),(3,3),(4,0),(133,3),(774,51),(775,51),(16,3),(17,3),(18,3),(19,51),(148,3),(149,3),(158,3),(791,51),(32,51),(33,51),(106,3),(35,51),(228,51),(37,51),(110,51),(103,51),(112,51),(177,51),(122,3),(819,51),(244,3),(245,3),(126,3),(823,51)])] (by decide +kernel) (by decide +kernel)
lemma h118 : Hole 118 0 68 0 :=
  hole [(0,[(0,3),(2,3),(133,3),(774,51),(16,3),(18,3),(148,3),(158,3),(32,51),(34,51),(37,51),(806,51),(177,51),(819,51),(181,51),(958,48),(64,51),(74,3),(68,0),(838,51),(80,51),(90,3),(212,3),(222,3),(96,51),(106,3),(101,51),(103,51),(112,51),(122,3),(244,3),(126,3)])] (by decide +kernel) (by decide +kernel)
lemma h117 : Hole 117 0 48 0 :=
  hole [(0,[(0,3),(1,3),(774,51),(133,3),(16,3),(17,3),(148,3),(149,3),(32,51),(33,51),(806,51),(37,51),(48,0),(177,51),(958,48),(181,51),(74,3),(65,51),(838,51),(839,51),(90,3),(209,51),(212,3),(213,3),(106,3),(97,51),(110,51),(101,51),(122,3),(241,51),(126,3),(245,3)])] (by decide +kernel) (by decide +kernel)
lemma h121 : Hole 121 0 48 0 :=
  hole [(0,[(0,3),(1,3),(10,3),(9,51),(16,3),(17,3),(24,3),(25,3),(32,51),(33,51),(40,51),(41,51),(48,0),(177,51),(958,48),(831,51),(64,51),(65,51),(74,3),(847,51),(212,3),(213,3),(90,3),(863,51),(96,51),(97,51),(106,3),(105,51),(244,3),(245,3),(122,3),(895,51)])] (by decide +kernel) (by decide +kernel)
lemma h109 : Hole 109 0 73 0 :=
  hole [(0,[(0,3),(1,3),(148,3),(133,3),(10,3),(25,3),(156,3),(783,51),(32,51),(33,51),(806,51),(37,51),(40,51),(41,51),(958,48),(815,51),(64,51),(65,51),(212,3),(213,3),(74,3),(73,0),(220,3),(847,51),(96,51),(97,51),(244,3),(245,3),(106,3),(105,51),(126,3),(109,51)])] (by decide +kernel) (by decide +kernel)
lemma h47 : Hole 47 0 13 0 :=
  hole [(0,[(0,3),(1,3),(2,3),(3,3),(148,3),(133,3),(774,51),(775,51),(24,3),(25,3),(10,3),(779,51),(156,3),(13,0),(158,3),(783,51),(32,51),(33,51),(34,51),(35,51),(244,3),(245,3),(806,51),(103,51),(40,51),(41,51),(106,3),(43,51),(252,3),(109,51),(126,3),(111,51)])] (by decide +kernel) (by decide +kernel)
lemma h143 : Hole 143 0 130 0 :=
  hole [(0,[(0,3),(1,3),(2,3),(3,3),(788,51),(5,51),(774,51),(103,51),(24,3),(25,3),(10,3),(43,51),(796,51),(109,51),(126,3),(111,51),(144,3),(129,3),(130,0),(227,51),(148,3),(133,3),(918,51),(231,51),(152,3),(233,51),(154,3),(235,51),(156,3),(237,51),(158,3),(239,51)])] (by decide +kernel) (by decide +kernel)
lemma h391 : Hole 391 0 4 0 :=
  hole [(0,[(0,3),(1,3),(2,3),(3,3),(4,0),(5,51),(126,3),(103,51),(144,3),(129,3),(154,3),(227,51),(148,3),(133,3),(158,3),(231,51),(256,51),(257,51),(794,3),(259,51),(788,51),(261,51),(366,51),(359,51),(896,51),(897,51),(922,3),(491,51),(916,3),(389,3),(926,3),(487,51)])] (by decide +kernel) (by decide +kernel)
lemma h901 : Hole 901 0 516 0 :=
  hole [(0,[(0,3),(1,3),(126,3),(5,51),(144,3),(129,3),(148,3),(133,3),(256,51),(257,51),(366,51),(261,51),(490,51),(491,51),(494,51),(389,3),(538,3),(513,51),(516,0),(517,51),(666,3),(641,51),(660,3),(645,3),(794,3),(769,51),(774,51),(773,51),(922,3),(897,51),(916,3),(901,3)])] (by decide +kernel) (by decide +kernel)
lemma h902 : Hole 902 0 384 0 :=
  hole [(0,[(0,3),(2,3),(5,51),(126,3),(129,3),(154,3),(133,3),(158,3),(256,51),(258,51),(261,51),(359,51),(384,0),(490,51),(389,3),(487,51),(512,51),(538,3),(517,51),(615,51),(640,51),(666,3),(645,3),(670,3),(768,51),(794,3),(773,51),(774,51),(896,51),(922,3),(901,3),(926,3)])] (by decide +kernel) (by decide +kernel)
lemma h906 : Hole 906 0 392 0 :=
  hole [(0,[(0,3),(2,3),(24,3),(10,3),(129,3),(227,51),(152,3),(154,3),(256,51),(258,51),(264,51),(266,51),(389,3),(487,51),(392,0),(490,51),(512,51),(615,51),(520,51),(538,3),(645,3),(743,51),(668,3),(666,3),(768,51),(770,51),(776,51),(794,3),(901,3),(903,51),(924,3),(922,3)])] (by decide +kernel) (by decide +kernel)
lemma h782 : Hole 782 0 514 0 :=
  hole [(0,[(0,3),(2,3),(133,3),(103,51),(24,3),(10,3),(156,3),(126,3),(256,51),(258,51),(389,3),(359,51),(264,51),(266,51),(365,51),(366,51),(512,51),(514,0),(645,3),(615,51),(520,51),(538,3),(668,3),(670,3),(768,51),(770,51),(901,3),(774,51),(776,51),(794,3),(924,3),(926,3)])] (by decide +kernel) (by decide +kernel)
lemma h271 : Hole 271 0 6 0 :=
  hole [(0,[(0,3),(1,3),(2,3),(3,3),(148,3),(133,3),(6,0),(103,51),(24,3),(25,3),(10,3),(43,51),(156,3),(109,51),(126,3),(111,51),(256,51),(257,51),(258,51),(259,51),(916,3),(389,3),(774,51),(359,51),(264,51),(265,51),(794,3),(299,51),(924,3),(365,51),(926,3),(367,51)])] (by decide +kernel) (by decide +kernel)
lemma h271408 : Hole 48 265 32 265 :=
  hole [(0,[(0,48),(16,48),(106,48),(122,48)]),(1,[(0,3),(16,3),(106,3),(122,3)]),(8,[(0,56),(16,56),(106,56),(122,56)]),(9,[(0,59),(16,59),(32,59),(112,59)]),(256,[(10,304),(26,304),(106,304),(122,304)]),(257,[(0,259),(16,259),(106,305),(1022,259)]),(264,[(10,312),(26,312),(106,312),(122,312)]),(265,[(10,315),(26,315),(32,265),(1022,315)])] (by decide +kernel) (by decide +kernel)
lemma h265264 : Hole 48 259 32 259 :=
  hole [(0,[(0,48),(16,48),(106,48),(122,48)]),(1,[(0,49),(16,49),(106,49),(122,49)]),(2,[(0,50),(16,50),(106,50),(122,50)]),(3,[(0,3),(16,3),(106,3),(122,3)]),(256,[(10,304),(26,304),(106,304),(122,304)]),(257,[(10,305),(26,305),(106,305),(122,305)]),(258,[(10,306),(26,306),(106,306),(122,306)]),(259,[(0,259),(16,259),(32,259),(1022,259)])] (by decide +kernel) (by decide +kernel)
lemma h267312 : Hole 48 261 32 261 :=
  hole [(0,[(0,48),(16,48),(106,48),(122,48)]),(1,[(0,3),(16,3),(106,3),(122,3)]),(4,[(0,52),(16,52),(106,52),(122,52)]),(5,[(0,53),(16,53),(32,53),(112,53)]),(256,[(10,304),(26,304),(106,304),(122,304)]),(257,[(0,259),(16,259),(106,305),(1022,259)]),(260,[(10,308),(26,308),(106,308),(122,308)]),(261,[(10,309),(26,309),(32,261),(1022,309)])] (by decide +kernel) (by decide +kernel)
lemma h272432 : Hole 48 266 32 266 :=
  hole [(0,[(0,48),(16,48),(106,48),(122,48)]),(2,[(0,3),(16,3),(106,3),(122,3)]),(8,[(0,56),(16,56),(106,56),(122,56)]),(10,[(0,58),(16,58),(32,58),(112,58)]),(256,[(10,304),(26,304),(106,304),(122,304)]),(258,[(0,259),(16,259),(106,306),(1022,259)]),(264,[(10,312),(26,312),(106,312),(122,312)]),(266,[(10,314),(26,314),(32,266),(1022,314)])] (by decide +kernel) (by decide +kernel)
lemma h274480 : Hole 48 268 32 268 :=
  hole [(0,[(0,3),(16,3),(106,3),(122,3)]),(4,[(0,52),(16,52),(106,52),(122,52)]),(8,[(0,56),(16,56),(106,56),(122,56)]),(12,[(0,60),(16,60),(106,60),(122,60)]),(256,[(0,259),(16,259),(106,304),(1022,259)]),(260,[(10,308),(26,308),(106,308),(122,308)]),(264,[(10,312),(26,312),(106,312),(122,312)]),(268,[(10,316),(26,316),(32,268),(1022,316)])] (by decide +kernel) (by decide +kernel)
lemma h268336 : Hole 48 262 32 262 :=
  hole [(0,[(0,48),(16,48),(106,48),(122,48)]),(2,[(0,3),(16,3),(106,3),(122,3)]),(4,[(0,52),(16,52),(106,52),(122,52)]),(6,[(0,55),(16,55),(32,55),(112,55)]),(256,[(10,304),(26,304),(106,304),(122,304)]),(258,[(0,259),(16,259),(106,306),(1022,259)]),(260,[(10,308),(26,308),(106,308),(122,308)]),(262,[(10,311),(26,311),(32,262),(1022,311)])] (by decide +kernel) (by decide +kernel)
lemma h9268 : Hole 52 9 36 0 :=
  hole [(0,[(0,48),(133,48),(16,48),(148,48),(106,48),(36,0),(122,48),(126,48)]),(1,[(0,3),(133,3),(16,3),(148,3),(106,3),(37,51),(122,3),(126,3)]),(8,[(0,56),(133,56),(16,56),(148,56),(106,56),(814,58),(122,56),(126,56)]),(9,[(0,59),(133,59),(16,59),(148,59),(32,59),(814,59),(112,59),(126,59)])] (by decide +kernel) (by decide +kernel)
lemma h6196 : Hole 52 6 36 0 :=
  hole [(0,[(0,48),(133,48),(16,48),(148,48),(106,48),(36,0),(122,48),(126,48)]),(2,[(0,3),(133,3),(16,3),(148,3),(106,3),(37,51),(122,3),(126,3)]),(4,[(0,52),(133,52),(16,52),(148,52),(106,52),(814,53),(122,52),(126,52)]),(6,[(0,55),(133,55),(16,55),(148,55),(32,55),(814,55),(112,55),(126,55)])] (by decide +kernel) (by decide +kernel)
lemma h9328 : Hole 112 9 32 0 :=
  hole [(0,[(0,48),(16,48),(32,0),(958,48),(74,48),(90,48),(106,48),(122,48)]),(1,[(0,3),(16,3),(32,51),(958,49),(74,3),(90,3),(106,3),(122,3)]),(8,[(0,56),(16,56),(32,58),(958,56),(74,56),(90,56),(106,56),(122,56)]),(9,[(0,59),(16,59),(32,59),(830,59),(64,59),(80,59),(96,59),(112,59)])] (by decide +kernel) (by decide +kernel)
lemma h6256 : Hole 112 6 32 0 :=
  hole [(0,[(0,48),(16,48),(32,0),(958,48),(74,48),(90,48),(106,48),(122,48)]),(2,[(0,3),(16,3),(32,51),(958,50),(74,3),(90,3),(106,3),(122,3)]),(4,[(0,52),(16,52),(32,53),(958,52),(74,52),(90,52),(106,52),(122,52)]),(6,[(0,55),(16,55),(32,55),(830,55),(64,55),(80,55),(96,55),(112,55)])] (by decide +kernel) (by decide +kernel)
lemma h271393 : Hole 33 265 33 265 :=
  hole [(0,[(0,48),(1,48),(106,48),(245,48)]),(1,[(0,3),(1,3),(106,3),(245,3)]),(8,[(0,56),(1,56),(106,56),(245,56)]),(9,[(0,59),(1,59),(32,59),(33,59)]),(256,[(10,304),(149,304),(106,304),(245,304)]),(257,[(0,259),(1,259),(1022,259),(245,305)]),(264,[(10,312),(149,312),(106,312),(245,312)]),(265,[(10,315),(149,315),(1022,315),(33,265)])] (by decide +kernel) (by decide +kernel)
lemma h265249 : Hole 33 259 33 259 :=
  hole [(0,[(0,48),(1,48),(106,48),(245,48)]),(1,[(0,49),(1,49),(106,49),(245,49)]),(2,[(0,50),(1,50),(106,50),(245,50)]),(3,[(0,3),(1,3),(106,3),(245,3)]),(256,[(10,304),(149,304),(106,304),(245,304)]),(257,[(10,305),(149,305),(106,305),(245,305)]),(258,[(10,306),(149,306),(106,306),(245,306)]),(259,[(0,259),(1,259),(1022,259),(33,259)])] (by decide +kernel) (by decide +kernel)
lemma h267297 : Hole 33 261 33 261 :=
  hole [(0,[(0,48),(1,48),(106,48),(245,48)]),(1,[(0,3),(1,3),(106,3),(245,3)]),(4,[(0,52),(1,52),(106,52),(245,52)]),(5,[(0,53),(1,53),(32,53),(33,53)]),(256,[(10,304),(149,304),(106,304),(245,304)]),(257,[(0,259),(1,259),(1022,259),(245,305)]),(260,[(10,308),(149,308),(106,308),(245,308)]),(261,[(10,309),(149,309),(1022,309),(33,261)])] (by decide +kernel) (by decide +kernel)
lemma h272417 : Hole 33 266 33 266 :=
  hole [(0,[(0,48),(1,48),(106,48),(245,48)]),(2,[(0,3),(1,3),(106,3),(245,3)]),(8,[(0,56),(1,56),(106,56),(245,56)]),(10,[(0,58),(1,58),(32,58),(33,58)]),(256,[(10,304),(149,304),(106,304),(245,304)]),(258,[(0,259),(1,259),(1022,259),(245,306)]),(264,[(10,312),(149,312),(106,312),(245,312)]),(266,[(10,314),(149,314),(1022,314),(33,266)])] (by decide +kernel) (by decide +kernel)
lemma h274465 : Hole 33 268 33 268 :=
  hole [(0,[(0,3),(1,3),(106,3),(245,3)]),(4,[(0,52),(1,52),(106,52),(245,52)]),(8,[(0,56),(1,56),(106,56),(245,56)]),(12,[(0,60),(1,60),(106,60),(245,60)]),(256,[(0,259),(1,259),(1022,259),(245,304)]),(260,[(10,308),(149,308),(106,308),(245,308)]),(264,[(10,312),(149,312),(106,312),(245,312)]),(268,[(10,316),(149,316),(1022,316),(33,268)])] (by decide +kernel) (by decide +kernel)
lemma h268321 : Hole 33 262 33 262 :=
  hole [(0,[(0,48),(1,48),(106,48),(245,48)]),(2,[(0,3),(1,3),(106,3),(245,3)]),(4,[(0,52),(1,52),(106,52),(245,52)]),(6,[(0,55),(1,55),(32,55),(33,55)]),(256,[(10,304),(149,304),(106,304),(245,304)]),(258,[(0,259),(1,259),(1022,259),(245,306)]),(260,[(10,308),(149,308),(106,308),(245,308)]),(262,[(10,311),(149,311),(1022,311),(33,262)])] (by decide +kernel) (by decide +kernel)
lemma h9313 : Hole 97 9 33 0 :=
  hole [(0,[(0,48),(1,48),(958,48),(33,0),(74,48),(213,48),(106,48),(245,48)]),(1,[(0,3),(1,3),(958,49),(33,51),(74,3),(213,3),(106,3),(245,3)]),(8,[(0,56),(1,56),(958,56),(33,58),(74,56),(213,56),(106,56),(245,56)]),(9,[(0,59),(1,59),(32,59),(33,59),(64,59),(65,59),(96,59),(97,59)])] (by decide +kernel) (by decide +kernel)
lemma h6241 : Hole 97 6 33 0 :=
  hole [(0,[(0,48),(1,48),(958,48),(33,0),(74,48),(213,48),(106,48),(245,48)]),(2,[(0,3),(1,3),(958,50),(33,51),(74,3),(213,3),(106,3),(245,3)]),(4,[(0,52),(1,52),(958,52),(33,53),(74,52),(213,52),(106,52),(245,52)]),(6,[(0,55),(1,55),(32,55),(33,55),(64,55),(65,55),(96,55),(97,55)])] (by decide +kernel) (by decide +kernel)
lemma h9257 : Hole 41 9 41 0 :=
  hole [(0,[(0,48),(1,48),(10,48),(25,48),(244,48),(245,48),(106,48),(41,0)]),(1,[(0,3),(1,3),(10,3),(25,3),(244,3),(245,3),(106,3),(41,51)]),(8,[(0,56),(1,56),(10,56),(25,56),(244,56),(245,56),(106,56),(41,58)]),(9,[(0,59),(1,59),(8,59),(9,59),(32,59),(33,59),(40,59),(41,59)])] (by decide +kernel) (by decide +kernel)
lemma h6185 : Hole 41 6 41 0 :=
  hole [(0,[(0,48),(1,48),(10,48),(25,48),(244,48),(245,48),(106,48),(41,0)]),(2,[(0,3),(1,3),(10,3),(25,3),(244,3),(245,3),(106,3),(41,51)]),(4,[(0,52),(1,52),(10,52),(25,52),(244,52),(245,52),(106,52),(41,53)]),(6,[(0,55),(1,55),(8,55),(9,55),(32,55),(33,55),(40,55),(41,55)])] (by decide +kernel) (by decide +kernel)
lemma h271492 : Hole 132 265 4 265 :=
  hole [(0,[(0,48),(126,48),(129,48),(133,48)]),(1,[(0,3),(126,3),(129,3),(133,3)]),(8,[(0,56),(126,56),(129,56),(133,56)]),(9,[(0,59),(126,59),(128,59),(133,59)]),(256,[(10,304),(126,304),(154,304),(148,304)]),(257,[(0,259),(126,305),(129,259),(133,259)]),(264,[(10,312),(126,312),(154,312),(148,312)]),(265,[(10,315),(4,265),(154,315),(148,315)])] (by decide +kernel) (by decide +kernel)
lemma h265348 : Hole 132 259 4 259 :=
  hole [(0,[(0,48),(126,48),(129,48),(133,48)]),(1,[(0,49),(126,49),(129,49),(133,49)]),(2,[(0,50),(126,50),(129,50),(133,50)]),(3,[(0,3),(126,3),(129,3),(133,3)]),(256,[(10,304),(126,304),(154,304),(148,304)]),(257,[(10,305),(126,305),(154,305),(148,305)]),(258,[(10,306),(126,306),(154,306),(148,306)]),(259,[(0,259),(4,259),(129,259),(133,259)])] (by decide +kernel) (by decide +kernel)
lemma h267396 : Hole 132 261 4 261 :=
  hole [(0,[(0,48),(126,48),(129,48),(133,48)]),(1,[(0,3),(126,3),(129,3),(133,3)]),(4,[(0,52),(126,52),(129,52),(133,52)]),(5,[(0,53),(126,53),(128,53),(133,53)]),(256,[(10,304),(126,304),(154,304),(148,304)]),(257,[(0,259),(126,305),(129,259),(133,259)]),(260,[(10,308),(126,308),(154,308),(148,308)]),(261,[(10,309),(4,261),(154,309),(148,309)])] (by decide +kernel) (by decide +kernel)
lemma h272516 : Hole 132 266 4 266 :=
  hole [(0,[(0,48),(126,48),(129,48),(133,48)]),(2,[(0,3),(126,3),(129,3),(133,3)]),(8,[(0,56),(126,56),(129,56),(133,56)]),(10,[(0,58),(126,58),(128,58),(133,58)]),(256,[(10,304),(126,304),(154,304),(148,304)]),(258,[(0,259),(126,306),(129,259),(133,259)]),(264,[(10,312),(126,312),(154,312),(148,312)]),(266,[(10,314),(4,266),(154,314),(148,314)])] (by decide +kernel) (by decide +kernel)
lemma h274564 : Hole 132 268 4 268 :=
  hole [(0,[(0,3),(126,3),(129,3),(133,3)]),(4,[(0,52),(126,52),(129,52),(133,52)]),(8,[(0,56),(126,56),(129,56),(133,56)]),(12,[(0,60),(126,60),(129,60),(133,60)]),(256,[(0,259),(126,304),(129,259),(133,259)]),(260,[(10,308),(126,308),(154,308),(148,308)]),(264,[(10,312),(126,312),(154,312),(148,312)]),(268,[(10,316),(4,268),(154,316),(148,316)])] (by decide +kernel) (by decide +kernel)
lemma h268420 : Hole 132 262 4 262 :=
  hole [(0,[(0,48),(126,48),(129,48),(133,48)]),(2,[(0,3),(126,3),(129,3),(133,3)]),(4,[(0,52),(126,52),(129,52),(133,52)]),(6,[(0,55),(126,55),(128,55),(133,55)]),(256,[(10,304),(126,304),(154,304),(148,304)]),(258,[(0,259),(126,306),(129,259),(133,259)]),(260,[(10,308),(126,308),(154,308),(148,308)]),(262,[(10,311),(4,262),(154,311),(148,311)])] (by decide +kernel) (by decide +kernel)
lemma h9349 : Hole 133 9 5 0 :=
  hole [(0,[(0,48),(1,48),(126,48),(5,0),(144,48),(129,48),(148,48),(133,48)]),(1,[(0,3),(1,3),(126,3),(5,51),(144,3),(129,3),(148,3),(133,3)]),(8,[(0,56),(1,56),(126,56),(773,58),(144,56),(129,56),(148,56),(133,56)]),(9,[(0,59),(1,59),(126,59),(773,59),(128,59),(129,59),(148,59),(133,59)])] (by decide +kernel) (by decide +kernel)
lemma h6277 : Hole 133 6 5 0 :=
  hole [(0,[(0,48),(1,48),(126,48),(5,0),(144,48),(129,48),(148,48),(133,48)]),(2,[(0,3),(1,3),(126,3),(5,51),(144,3),(129,3),(148,3),(133,3)]),(4,[(0,52),(1,52),(126,52),(773,53),(144,52),(129,52),(148,52),(133,52)]),(6,[(0,55),(1,55),(126,55),(773,55),(128,55),(129,55),(148,55),(133,55)])] (by decide +kernel) (by decide +kernel)
lemma h9604 : Hole 388 9 260 0 :=
  hole [(0,[(0,48),(126,48),(129,48),(133,48),(794,48),(260,0),(922,48),(926,48)]),(1,[(0,3),(126,3),(129,3),(133,3),(794,3),(261,51),(922,3),(389,3)]),(8,[(0,56),(126,56),(129,56),(133,56),(794,56),(382,58),(922,56),(926,56)]),(9,[(0,59),(126,59),(128,59),(133,59),(256,59),(382,59),(506,59),(510,59)])] (by decide +kernel) (by decide +kernel)
lemma h6532 : Hole 388 6 260 0 :=
  hole [(0,[(0,48),(126,48),(129,48),(133,48),(794,48),(260,0),(922,48),(926,48)]),(2,[(0,3),(126,3),(129,3),(133,3),(794,3),(261,51),(922,3),(389,3)]),(4,[(0,52),(126,52),(129,52),(133,52),(794,52),(382,53),(922,52),(926,52)]),(6,[(0,55),(126,55),(128,55),(133,55),(256,55),(382,55),(506,55),(510,55)])] (by decide +kernel) (by decide +kernel)
lemma h271456 : Hole 96 265 32 265 :=
  hole [(0,[(0,48),(958,48),(74,48),(106,48)]),(1,[(0,3),(958,49),(74,3),(106,3)]),(8,[(0,56),(958,56),(74,56),(106,56)]),(9,[(0,59),(32,59),(64,59),(96,59)]),(256,[(10,304),(958,304),(74,304),(106,304)]),(257,[(0,259),(958,305),(990,259),(1022,259)]),(264,[(10,312),(958,312),(74,312),(106,312)]),(265,[(10,315),(32,265),(990,315),(1022,315)])] (by decide +kernel) (by decide +kernel)
lemma h265312 : Hole 96 259 32 259 :=
  hole [(0,[(0,48),(958,48),(74,48),(106,48)]),(1,[(0,49),(958,49),(74,49),(106,49)]),(2,[(0,50),(958,50),(74,50),(106,50)]),(3,[(0,3),(32,51),(74,3),(106,3)]),(256,[(10,304),(958,304),(74,304),(106,304)]),(257,[(10,305),(958,305),(74,305),(106,305)]),(258,[(10,306),(958,306),(74,306),(106,306)]),(259,[(0,259),(32,259),(990,259),(1022,259)])] (by decide +kernel) (by decide +kernel)
lemma h267360 : Hole 96 261 32 261 :=
  hole [(0,[(0,48),(958,48),(74,48),(106,48)]),(1,[(0,3),(958,49),(74,3),(106,3)]),(4,[(0,52),(958,52),(74,52),(106,52)]),(5,[(0,53),(32,53),(64,53),(96,53)]),(256,[(10,304),(958,304),(74,304),(106,304)]),(257,[(0,259),(958,305),(990,259),(1022,259)]),(260,[(10,308),(958,308),(74,308),(106,308)]),(261,[(10,309),(32,261),(990,309),(1022,309)])] (by decide +kernel) (by decide +kernel)
lemma h272480 : Hole 96 266 32 266 :=
  hole [(0,[(0,48),(958,48),(74,48),(106,48)]),(2,[(0,3),(958,50),(74,3),(106,3)]),(8,[(0,56),(958,56),(74,56),(106,56)]),(10,[(0,58),(32,58),(64,58),(96,58)]),(256,[(10,304),(958,304),(74,304),(106,304)]),(258,[(0,259),(958,306),(990,259),(1022,259)]),(264,[(10,312),(958,312),(74,312),(106,312)]),(266,[(10,314),(32,266),(990,314),(1022,314)])] (by decide +kernel) (by decide +kernel)
lemma h274528 : Hole 96 268 32 268 :=
  hole [(0,[(0,3),(958,48),(74,3),(106,3)]),(4,[(0,52),(958,52),(74,52),(106,52)]),(8,[(0,56),(958,56),(74,56),(106,56)]),(12,[(0,60),(958,60),(74,60),(106,60)]),(256,[(0,259),(958,304),(990,259),(1022,259)]),(260,[(10,308),(958,308),(74,308),(106,308)]),(264,[(10,312),(958,312),(74,312),(106,312)]),(268,[(10,316),(32,268),(990,316),(1022,316)])] (by decide +kernel) (by decide +kernel)
lemma h268384 : Hole 96 262 32 262 :=
  hole [(0,[(0,48),(958,48),(74,48),(106,48)]),(2,[(0,3),(958,50),(74,3),(106,3)]),(4,[(0,52),(958,52),(74,52),(106,52)]),(6,[(0,55),(32,55),(64,55),(96,55)]),(256,[(10,304),(958,304),(74,304),(106,304)]),(258,[(0,259),(958,306),(990,259),(1022,259)]),(260,[(10,308),(958,308),(74,308),(106,308)]),(262,[(10,311),(32,262),(990,311),(1022,311)])] (by decide +kernel) (by decide +kernel)
lemma h410368 : Hole 768 400 256 400 :=
  hole [(0,[(0,3),(389,3),(538,3),(794,3)]),(16,[(0,19),(389,19),(538,19),(794,19)]),(128,[(0,131),(389,131),(538,131),(794,131)]),(144,[(0,179),(357,179),(513,179),(769,179)]),(256,[(0,259),(389,259),(538,259),(794,259)]),(272,[(0,275),(389,275),(538,275),(794,275)]),(384,[(0,387),(389,387),(538,387),(794,387)]),(400,[(10,435),(256,400),(670,435),(926,435)])] (by decide +kernel) (by decide +kernel)
lemma h312064 : Hole 768 304 256 304 :=
  hole [(0,[(0,3),(389,3),(538,3),(794,3)]),(16,[(0,19),(389,19),(538,19),(794,19)]),(32,[(0,35),(389,35),(538,35),(794,35)]),(48,[(0,48),(256,51),(538,48),(794,48)]),(256,[(0,259),(389,259),(538,259),(794,259)]),(272,[(0,275),(389,275),(538,275),(794,275)]),(288,[(0,291),(389,291),(538,291),(794,291)]),(304,[(10,304),(256,304),(670,304),(926,304)])] (by decide +kernel) (by decide +kernel)
lemma h344832 : Hole 768 336 256 336 :=
  hole [(0,[(0,3),(389,3),(538,3),(794,3)]),(16,[(0,19),(389,19),(538,19),(794,19)]),(64,[(0,67),(389,67),(538,67),(794,67)]),(80,[(0,83),(357,83),(513,83),(769,83)]),(256,[(0,259),(389,259),(538,259),(794,259)]),(272,[(0,275),(389,275),(538,275),(794,275)]),(320,[(0,323),(389,323),(538,323),(794,323)]),(336,[(10,339),(256,336),(670,339),(926,339)])] (by decide +kernel) (by decide +kernel)
lemma h426752 : Hole 768 416 256 416 :=
  hole [(0,[(0,3),(389,3),(538,3),(794,3)]),(32,[(0,35),(389,35),(538,35),(794,35)]),(128,[(0,131),(389,131),(538,131),(794,131)]),(160,[(0,163),(357,163),(513,163),(769,163)]),(256,[(0,259),(389,259),(538,259),(794,259)]),(288,[(0,291),(389,291),(538,291),(794,291)]),(384,[(0,387),(389,387),(538,387),(794,387)]),(416,[(10,419),(256,416),(670,419),(926,419)])] (by decide +kernel) (by decide +kernel)
lemma h459520 : Hole 768 448 256 448 :=
  hole [(0,[(0,3),(389,3),(538,3),(794,3)]),(64,[(0,67),(389,67),(538,67),(794,67)]),(128,[(0,131),(389,131),(538,131),(794,131)]),(192,[(0,195),(389,195),(538,195),(794,195)]),(256,[(0,259),(389,259),(538,259),(794,259)]),(320,[(0,323),(389,323),(538,323),(794,323)]),(384,[(0,387),(389,387),(538,387),(794,387)]),(448,[(10,451),(256,448),(670,451),(926,451)])] (by decide +kernel) (by decide +kernel)
lemma h361216 : Hole 768 352 256 352 :=
  hole [(0,[(0,3),(389,3),(538,3),(794,3)]),(32,[(0,35),(389,35),(538,35),(794,35)]),(64,[(0,67),(389,67),(538,67),(794,67)]),(96,[(0,115),(357,115),(513,115),(769,115)]),(256,[(0,259),(389,259),(538,259),(794,259)]),(288,[(0,291),(389,291),(538,291),(794,291)]),(320,[(0,323),(389,323),(538,323),(794,323)]),(352,[(10,371),(256,352),(670,371),(926,371)])] (by decide +kernel) (by decide +kernel)
lemma h148352 : Hole 896 144 256 0 :=
  hole [(0,[(0,3),(129,3),(256,0),(389,3),(538,3),(645,3),(794,3),(901,3)]),(16,[(0,19),(129,19),(256,51),(389,19),(538,19),(645,19),(794,19),(901,19)]),(128,[(0,131),(129,131),(357,163),(389,131),(538,131),(645,131),(794,131),(901,131)]),(144,[(0,179),(128,179),(357,179),(389,179),(513,179),(641,179),(769,179),(897,179)])] (by decide +kernel) (by decide +kernel)
lemma h99200 : Hole 896 96 256 0 :=
  hole [(0,[(0,3),(129,3),(256,0),(389,3),(538,3),(645,3),(794,3),(901,3)]),(32,[(0,35),(129,35),(256,51),(389,35),(538,35),(645,35),(794,35),(901,35)]),(64,[(0,67),(129,67),(357,83),(389,67),(538,67),(645,67),(794,67),(901,67)]),(96,[(0,115),(128,115),(357,115),(389,115),(513,115),(641,115),(769,115),(897,115)])] (by decide +kernel) (by decide +kernel)
lemma h148226 : Hole 770 144 258 0 :=
  hole [(0,[(0,3),(2,3),(389,3),(258,0),(645,3),(538,3),(901,3),(794,3)]),(16,[(0,19),(2,19),(389,19),(258,51),(645,19),(538,19),(901,19),(794,19)]),(128,[(0,131),(2,131),(389,131),(487,163),(645,131),(538,131),(901,131),(794,131)]),(144,[(0,179),(2,179),(357,179),(487,179),(513,179),(538,179),(769,179),(794,179)])] (by decide +kernel) (by decide +kernel)
lemma h99074 : Hole 770 96 258 0 :=
  hole [(0,[(0,3),(2,3),(389,3),(258,0),(645,3),(538,3),(901,3),(794,3)]),(32,[(0,35),(2,35),(389,35),(258,51),(645,35),(538,35),(901,35),(794,35)]),(64,[(0,67),(2,67),(389,67),(487,83),(645,67),(538,67),(901,67),(794,67)]),(96,[(0,115),(2,115),(357,115),(487,115),(513,115),(538,115),(769,115),(794,115)])] (by decide +kernel) (by decide +kernel)
lemma h409984 : Hole 384 400 256 400 :=
  hole [(0,[(0,3),(129,3),(794,3),(389,3)]),(16,[(0,19),(129,19),(794,19),(389,19)]),(128,[(0,131),(129,131),(794,131),(389,131)]),(144,[(0,179),(128,179),(357,179),(389,179)]),(256,[(0,259),(129,259),(794,259),(389,259)]),(272,[(0,275),(129,275),(794,275),(389,275)]),(384,[(0,387),(129,387),(794,387),(389,387)]),(400,[(10,435),(148,435),(256,400),(926,435)])] (by decide +kernel) (by decide +kernel)
lemma h311680 : Hole 384 304 256 304 :=
  hole [(0,[(0,3),(129,3),(794,3),(389,3)]),(16,[(0,19),(129,19),(794,19),(389,19)]),(32,[(0,35),(129,35),(794,35),(389,35)]),(48,[(0,48),(129,48),(794,48),(922,48)]),(256,[(0,259),(129,259),(794,259),(389,259)]),(272,[(0,275),(129,275),(794,275),(389,275)]),(288,[(0,291),(129,291),(794,291),(389,291)]),(304,[(10,304),(148,304),(256,304),(926,304)])] (by decide +kernel) (by decide +kernel)
lemma h344448 : Hole 384 336 256 336 :=
  hole [(0,[(0,3),(129,3),(794,3),(389,3)]),(16,[(0,19),(129,19),(794,19),(389,19)]),(64,[(0,67),(129,67),(794,67),(389,67)]),(80,[(0,83),(128,83),(357,83),(389,83)]),(256,[(0,259),(129,259),(794,259),(389,259)]),(272,[(0,275),(129,275),(794,275),(389,275)]),(320,[(0,323),(129,323),(794,323),(389,323)]),(336,[(10,339),(148,339),(256,336),(926,339)])] (by decide +kernel) (by decide +kernel)
lemma h426368 : Hole 384 416 256 416 :=
  hole [(0,[(0,3),(129,3),(794,3),(389,3)]),(32,[(0,35),(129,35),(794,35),(389,35)]),(128,[(0,131),(129,131),(794,131),(389,131)]),(160,[(0,163),(128,163),(357,163),(389,163)]),(256,[(0,259),(129,259),(794,259),(389,259)]),(288,[(0,291),(129,291),(794,291),(389,291)]),(384,[(0,387),(129,387),(794,387),(389,387)]),(416,[(10,419),(148,419),(256,416),(926,419)])] (by decide +kernel) (by decide +kernel)
lemma h459136 : Hole 384 448 256 448 :=
  hole [(0,[(0,3),(129,3),(794,3),(389,3)]),(64,[(0,67),(129,67),(794,67),(389,67)]),(128,[(0,131),(129,131),(794,131),(389,131)]),(192,[(0,195),(129,195),(794,195),(389,195)]),(256,[(0,259),(129,259),(794,259),(389,259)]),(320,[(0,323),(129,323),(794,323),(389,323)]),(384,[(0,387),(129,387),(794,387),(389,387)]),(448,[(10,451),(148,451),(256,448),(926,451)])] (by decide +kernel) (by decide +kernel)
lemma h360832 : Hole 384 352 256 352 :=
  hole [(0,[(0,3),(129,3),(794,3),(389,3)]),(32,[(0,35),(129,35),(794,35),(389,35)]),(64,[(0,67),(129,67),(794,67),(389,67)]),(96,[(0,115),(128,115),(357,115),(389,115)]),(256,[(0,259),(129,259),(794,259),(389,259)]),(288,[(0,291),(129,291),(794,291),(389,291)]),(320,[(0,323),(129,323),(794,323),(389,323)]),(352,[(10,371),(148,371),(256,352),(926,371)])] (by decide +kernel) (by decide +kernel)
lemma h147844 : Hole 388 144 260 0 :=
  hole [(0,[(0,3),(126,3),(129,3),(133,3),(794,3),(260,0),(922,3),(389,3)]),(16,[(0,19),(126,19),(129,19),(133,19),(794,19),(261,51),(922,19),(389,19)]),(128,[(0,131),(126,131),(129,131),(133,131),(794,131),(357,163),(922,131),(389,131)]),(144,[(0,179),(5,179),(128,179),(133,179),(769,179),(357,179),(897,179),(389,179)])] (by decide +kernel) (by decide +kernel)
lemma h98692 : Hole 388 96 260 0 :=
  hole [(0,[(0,3),(126,3),(129,3),(133,3),(794,3),(260,0),(922,3),(389,3)]),(32,[(0,35),(126,35),(129,35),(133,35),(794,35),(261,51),(922,35),(389,35)]),(64,[(0,67),(126,67),(129,67),(133,67),(794,67),(357,83),(922,67),(389,67)]),(96,[(0,115),(5,115),(128,115),(133,115),(769,115),(357,115),(897,115),(389,115)])] (by decide +kernel) (by decide +kernel)
lemma h409858 : Hole 258 400 256 400 :=
  hole [(0,[(0,3),(2,3),(389,3),(794,3)]),(16,[(0,19),(2,19),(389,19),(794,19)]),(128,[(0,131),(2,131),(389,131),(794,131)]),(144,[(0,179),(2,179),(357,179),(487,179)]),(256,[(0,259),(2,259),(389,259),(794,259)]),(272,[(0,275),(2,275),(389,275),(794,275)]),(384,[(0,387),(2,387),(389,387),(794,387)]),(400,[(148,435),(10,435),(256,400),(926,435)])] (by decide +kernel) (by decide +kernel)
lemma h311554 : Hole 258 304 256 304 :=
  hole [(0,[(0,3),(2,3),(389,3),(794,3)]),(16,[(0,19),(2,19),(389,19),(794,19)]),(32,[(0,35),(2,35),(389,35),(794,35)]),(48,[(0,48),(2,48),(256,51),(794,48)]),(256,[(0,259),(2,259),(389,259),(794,259)]),(272,[(0,275),(2,275),(389,275),(794,275)]),(288,[(0,291),(2,291),(389,291),(794,291)]),(304,[(148,304),(10,304),(256,304),(926,304)])] (by decide +kernel) (by decide +kernel)
lemma h344322 : Hole 258 336 256 336 :=
  hole [(0,[(0,3),(2,3),(389,3),(794,3)]),(16,[(0,19),(2,19),(389,19),(794,19)]),(64,[(0,67),(2,67),(389,67),(794,67)]),(80,[(0,83),(2,83),(357,83),(487,83)]),(256,[(0,259),(2,259),(389,259),(794,259)]),(272,[(0,275),(2,275),(389,275),(794,275)]),(320,[(0,323),(2,323),(389,323),(794,323)]),(336,[(148,339),(10,339),(256,336),(926,339)])] (by decide +kernel) (by decide +kernel)
lemma h426242 : Hole 258 416 256 416 :=
  hole [(0,[(0,3),(2,3),(389,3),(794,3)]),(32,[(0,35),(2,35),(389,35),(794,35)]),(128,[(0,131),(2,131),(389,131),(794,131)]),(160,[(0,163),(2,163),(357,163),(487,163)]),(256,[(0,259),(2,259),(389,259),(794,259)]),(288,[(0,291),(2,291),(389,291),(794,291)]),(384,[(0,387),(2,387),(389,387),(794,387)]),(416,[(148,419),(10,419),(256,416),(926,419)])] (by decide +kernel) (by decide +kernel)
lemma h459010 : Hole 258 448 256 448 :=
  hole [(0,[(0,3),(2,3),(389,3),(794,3)]),(64,[(0,67),(2,67),(389,67),(794,67)]),(128,[(0,131),(2,131),(389,131),(794,131)]),(192,[(0,195),(2,195),(389,195),(794,195)]),(256,[(0,259),(2,259),(389,259),(794,259)]),(320,[(0,323),(2,323),(389,323),(794,323)]),(384,[(0,387),(2,387),(389,387),(794,387)]),(448,[(148,451),(10,451),(256,448),(926,451)])] (by decide +kernel) (by decide +kernel)
lemma h360706 : Hole 258 352 256 352 :=
  hole [(0,[(0,3),(2,3),(389,3),(794,3)]),(32,[(0,35),(2,35),(389,35),(794,35)]),(64,[(0,67),(2,67),(389,67),(794,67)]),(96,[(0,115),(2,115),(357,115),(487,115)]),(256,[(0,259),(2,259),(389,259),(794,259)]),(288,[(0,291),(2,291),(389,291),(794,291)]),(320,[(0,323),(2,323),(389,323),(794,323)]),(352,[(148,371),(10,371),(256,352),(926,371)])] (by decide +kernel) (by decide +kernel)
lemma h147722 : Hole 266 144 258 0 :=
  hole [(0,[(0,3),(2,3),(24,3),(10,3),(389,3),(258,0),(924,3),(794,3)]),(16,[(0,19),(2,19),(24,19),(10,19),(389,19),(258,51),(924,19),(794,19)]),(128,[(0,131),(2,131),(24,131),(10,131),(389,131),(487,163),(924,131),(794,131)]),(144,[(0,179),(2,179),(8,179),(10,179),(357,179),(487,179),(792,179),(794,179)])] (by decide +kernel) (by decide +kernel)
lemma h98570 : Hole 266 96 258 0 :=
  hole [(0,[(0,3),(2,3),(24,3),(10,3),(389,3),(258,0),(924,3),(794,3)]),(32,[(0,35),(2,35),(24,35),(10,35),(389,35),(258,51),(924,35),(794,35)]),(64,[(0,67),(2,67),(24,67),(10,67),(389,67),(487,83),(924,67),(794,67)]),(96,[(0,115),(2,115),(8,115),(10,115),(357,115),(487,115),(792,115),(794,115)])] (by decide +kernel) (by decide +kernel)
lemma h409620 : Hole 20 400 4 400 :=
  hole [(0,[(0,3),(133,3),(16,3),(126,3)]),(16,[(0,19),(133,19),(16,19),(126,19)]),(128,[(0,131),(133,131),(16,131),(126,131)]),(144,[(0,179),(5,179),(16,179),(126,179)]),(256,[(0,259),(133,259),(16,259),(148,259)]),(272,[(0,275),(133,275),(16,275),(148,275)]),(384,[(0,387),(133,387),(16,387),(148,387)]),(400,[(10,435),(4,400),(26,435),(148,435)])] (by decide +kernel) (by decide +kernel)
lemma h311316 : Hole 20 304 4 304 :=
  hole [(0,[(0,3),(133,3),(16,3),(126,3)]),(16,[(0,19),(133,19),(16,19),(126,19)]),(32,[(0,35),(133,35),(16,35),(126,35)]),(48,[(0,48),(133,48),(16,48),(126,48)]),(256,[(0,259),(133,259),(16,259),(148,259)]),(272,[(0,275),(133,275),(16,275),(148,275)]),(288,[(0,291),(133,291),(16,291),(148,291)]),(304,[(10,304),(4,304),(26,304),(126,304)])] (by decide +kernel) (by decide +kernel)
lemma h344084 : Hole 20 336 4 336 :=
  hole [(0,[(0,3),(133,3),(16,3),(126,3)]),(16,[(0,19),(133,19),(16,19),(126,19)]),(64,[(0,67),(133,67),(16,67),(126,67)]),(80,[(0,83),(5,83),(16,83),(126,83)]),(256,[(0,259),(133,259),(16,259),(148,259)]),(272,[(0,275),(133,275),(16,275),(148,275)]),(320,[(0,323),(133,323),(16,323),(148,323)]),(336,[(10,339),(4,336),(26,339),(148,339)])] (by decide +kernel) (by decide +kernel)
lemma h426004 : Hole 20 416 4 416 :=
  hole [(0,[(0,3),(133,3),(16,3),(126,3)]),(32,[(0,35),(133,35),(16,35),(126,35)]),(128,[(0,131),(133,131),(16,131),(126,131)]),(160,[(0,163),(5,163),(16,163),(126,163)]),(256,[(0,259),(133,259),(16,259),(148,259)]),(288,[(0,291),(133,291),(16,291),(148,291)]),(384,[(0,387),(133,387),(16,387),(148,387)]),(416,[(10,419),(4,416),(26,419),(148,419)])] (by decide +kernel) (by decide +kernel)
lemma h458772 : Hole 20 448 4 448 :=
  hole [(0,[(0,3),(133,3),(16,3),(126,3)]),(64,[(0,67),(133,67),(16,67),(126,67)]),(128,[(0,131),(133,131),(16,131),(126,131)]),(192,[(0,195),(133,195),(16,195),(126,195)]),(256,[(0,259),(133,259),(16,259),(148,259)]),(320,[(0,323),(133,323),(16,323),(148,323)]),(384,[(0,387),(133,387),(16,387),(148,387)]),(448,[(10,451),(4,448),(26,451),(148,451)])] (by decide +kernel) (by decide +kernel)
lemma h360468 : Hole 20 352 4 352 :=
  hole [(0,[(0,3),(133,3),(16,3),(126,3)]),(32,[(0,35),(133,35),(16,35),(126,35)]),(64,[(0,67),(133,67),(16,67),(126,67)]),(96,[(0,115),(5,115),(16,115),(126,115)]),(256,[(0,259),(133,259),(16,259),(148,259)]),(288,[(0,291),(133,291),(16,291),(148,291)]),(320,[(0,323),(133,323),(16,323),(148,323)]),(352,[(10,371),(4,352),(26,371),(148,371)])] (by decide +kernel) (by decide +kernel)
lemma h147478 : Hole 22 144 6 0 :=
  hole [(0,[(0,3),(2,3),(133,3),(6,0),(16,3),(18,3),(148,3),(126,3)]),(16,[(0,19),(2,19),(133,19),(103,51),(16,19),(18,19),(148,19),(126,19)]),(128,[(0,131),(2,131),(133,131),(110,163),(16,131),(18,131),(148,131),(126,131)]),(144,[(0,179),(2,179),(5,179),(110,179),(16,179),(18,179),(148,179),(126,179)])] (by decide +kernel) (by decide +kernel)
lemma h98326 : Hole 22 96 6 0 :=
  hole [(0,[(0,3),(2,3),(133,3),(6,0),(16,3),(18,3),(148,3),(126,3)]),(32,[(0,35),(2,35),(133,35),(103,51),(16,35),(18,35),(148,35),(126,35)]),(64,[(0,67),(2,67),(133,67),(110,83),(16,67),(18,67),(148,67),(126,67)]),(96,[(0,115),(2,115),(5,115),(110,115),(16,115),(18,115),(148,115),(126,115)])] (by decide +kernel) (by decide +kernel)
lemma h147508 : Hole 52 144 36 0 :=
  hole [(0,[(0,3),(133,3),(16,3),(148,3),(106,3),(36,0),(122,3),(126,3)]),(16,[(0,19),(133,19),(16,19),(148,19),(106,19),(37,51),(122,19),(126,19)]),(128,[(0,131),(133,131),(16,131),(148,131),(106,131),(37,163),(122,131),(126,131)]),(144,[(0,179),(5,179),(16,179),(148,179),(32,179),(37,179),(120,179),(126,179)])] (by decide +kernel) (by decide +kernel)
lemma h98356 : Hole 52 96 36 0 :=
  hole [(0,[(0,3),(133,3),(16,3),(148,3),(106,3),(36,0),(122,3),(126,3)]),(32,[(0,35),(133,35),(16,35),(148,35),(106,35),(37,51),(122,35),(126,35)]),(64,[(0,67),(133,67),(16,67),(148,67),(106,67),(37,83),(122,67),(126,67)]),(96,[(0,115),(5,115),(16,115),(148,115),(32,115),(37,115),(120,115),(126,115)])] (by decide +kernel) (by decide +kernel)
lemma h409605 : Hole 5 400 1 400 :=
  hole [(0,[(0,3),(1,3),(126,3),(133,3)]),(16,[(0,19),(1,19),(126,19),(133,19)]),(128,[(0,131),(1,131),(126,131),(133,131)]),(144,[(0,179),(1,179),(110,179),(5,179)]),(256,[(0,259),(1,259),(148,259),(133,259)]),(272,[(0,275),(1,275),(148,275),(133,275)]),(384,[(0,387),(1,387),(148,387),(133,387)]),(400,[(10,435),(1,400),(148,435),(149,435)])] (by decide +kernel) (by decide +kernel)
lemma h311301 : Hole 5 304 1 304 :=
  hole [(0,[(0,3),(1,3),(126,3),(133,3)]),(16,[(0,19),(1,19),(126,19),(133,19)]),(32,[(0,35),(1,35),(126,35),(133,35)]),(48,[(0,48),(1,48),(126,48),(133,48)]),(256,[(0,259),(1,259),(148,259),(133,259)]),(272,[(0,275),(1,275),(148,275),(133,275)]),(288,[(0,291),(1,291),(148,291),(133,291)]),(304,[(10,304),(1,304),(126,304),(149,304)])] (by decide +kernel) (by decide +kernel)
lemma h344069 : Hole 5 336 1 336 :=
  hole [(0,[(0,3),(1,3),(126,3),(133,3)]),(16,[(0,19),(1,19),(126,19),(133,19)]),(64,[(0,67),(1,67),(126,67),(133,67)]),(80,[(0,83),(1,83),(110,83),(5,83)]),(256,[(0,259),(1,259),(148,259),(133,259)]),(272,[(0,275),(1,275),(148,275),(133,275)]),(320,[(0,323),(1,323),(148,323),(133,323)]),(336,[(10,339),(1,336),(148,339),(149,339)])] (by decide +kernel) (by decide +kernel)
lemma h425989 : Hole 5 416 1 416 :=
  hole [(0,[(0,3),(1,3),(126,3),(133,3)]),(32,[(0,35),(1,35),(126,35),(133,35)]),(128,[(0,131),(1,131),(126,131),(133,131)]),(160,[(0,163),(1,163),(110,163),(5,163)]),(256,[(0,259),(1,259),(148,259),(133,259)]),(288,[(0,291),(1,291),(148,291),(133,291)]),(384,[(0,387),(1,387),(148,387),(133,387)]),(416,[(10,419),(1,416),(148,419),(149,419)])] (by decide +kernel) (by decide +kernel)
lemma h458757 : Hole 5 448 1 448 :=
  hole [(0,[(0,3),(1,3),(126,3),(133,3)]),(64,[(0,67),(1,67),(126,67),(133,67)]),(128,[(0,131),(1,131),(126,131),(133,131)]),(192,[(0,195),(1,195),(126,195),(133,195)]),(256,[(0,259),(1,259),(148,259),(133,259)]),(320,[(0,323),(1,323),(148,323),(133,323)]),(384,[(0,387),(1,387),(148,387),(133,387)]),(448,[(10,451),(1,448),(148,451),(149,451)])] (by decide +kernel) (by decide +kernel)
lemma h360453 : Hole 5 352 1 352 :=
  hole [(0,[(0,3),(1,3),(126,3),(133,3)]),(32,[(0,35),(1,35),(126,35),(133,35)]),(64,[(0,67),(1,67),(126,67),(133,67)]),(96,[(0,115),(1,115),(110,115),(5,115)]),(256,[(0,259),(1,259),(148,259),(133,259)]),(288,[(0,291),(1,291),(148,291),(133,291)]),(320,[(0,323),(1,323),(148,323),(133,323)]),(352,[(10,371),(1,352),(148,371),(149,371)])] (by decide +kernel) (by decide +kernel)
lemma h147469 : Hole 13 144 13 0 :=
  hole [(0,[(0,3),(1,3),(148,3),(133,3),(10,3),(25,3),(126,3),(13,0)]),(16,[(0,19),(1,19),(148,19),(133,19),(10,19),(25,19),(126,19),(109,51)]),(128,[(0,131),(1,131),(148,131),(133,131),(10,131),(25,131),(126,131),(109,163)]),(144,[(0,179),(1,179),(148,179),(5,179),(8,179),(9,179),(110,179),(109,179)])] (by decide +kernel) (by decide +kernel)
lemma h98317 : Hole 13 96 13 0 :=
  hole [(0,[(0,3),(1,3),(148,3),(133,3),(10,3),(25,3),(126,3),(13,0)]),(32,[(0,35),(1,35),(148,35),(133,35),(10,35),(25,35),(126,35),(109,51)]),(64,[(0,67),(1,67),(148,67),(133,67),(10,67),(25,67),(126,67),(109,83)]),(96,[(0,115),(1,115),(148,115),(5,115),(8,115),(9,115),(110,115),(109,115)])] (by decide +kernel) (by decide +kernel)
lemma h147463 : Hole 7 144 7 0 :=
  hole [(0,[(0,3),(1,3),(2,3),(3,3),(148,3),(133,3),(126,3),(7,0)]),(16,[(0,19),(1,19),(2,19),(3,19),(148,19),(133,19),(126,19),(103,51)]),(128,[(0,131),(1,131),(2,131),(3,131),(148,131),(133,131),(126,131),(111,163)]),(144,[(0,179),(1,179),(2,179),(3,179),(148,179),(5,179),(110,179),(111,179)])] (by decide +kernel) (by decide +kernel)
lemma h98311 : Hole 7 96 7 0 :=
  hole [(0,[(0,3),(1,3),(2,3),(3,3),(148,3),(133,3),(126,3),(7,0)]),(32,[(0,35),(1,35),(2,35),(3,35),(148,35),(133,35),(126,35),(103,51)]),(64,[(0,67),(1,67),(2,67),(3,67),(148,67),(133,67),(126,67),(111,83)]),(96,[(0,115),(1,115),(2,115),(3,115),(148,115),(5,115),(110,115),(111,115)])] (by decide +kernel) (by decide +kernel)
lemma h147589 : Hole 133 144 5 0 :=
  hole [(0,[(0,3),(1,3),(126,3),(5,0),(144,3),(129,3),(148,3),(133,3)]),(16,[(0,19),(1,19),(126,19),(5,51),(144,19),(129,19),(148,19),(133,19)]),(128,[(0,131),(1,131),(126,131),(5,163),(144,131),(129,131),(148,131),(133,131)]),(144,[(0,179),(1,179),(110,179),(5,179),(128,179),(129,179),(148,179),(133,179)])] (by decide +kernel) (by decide +kernel)
lemma h98437 : Hole 133 96 5 0 :=
  hole [(0,[(0,3),(1,3),(126,3),(5,0),(144,3),(129,3),(148,3),(133,3)]),(32,[(0,35),(1,35),(126,35),(5,51),(144,35),(129,35),(148,35),(133,35)]),(64,[(0,67),(1,67),(126,67),(5,83),(144,67),(129,67),(148,67),(133,67)]),(96,[(0,115),(1,115),(110,115),(5,115),(128,115),(129,115),(148,115),(133,115)])] (by decide +kernel) (by decide +kernel)
lemma h409606 : Hole 6 400 0 400 :=
  hole [(0,[(0,3),(2,3),(133,3),(126,3)]),(16,[(0,19),(2,19),(133,19),(126,19)]),(128,[(0,131),(2,131),(133,131),(126,131)]),(144,[(0,179),(2,179),(5,179),(110,179)]),(256,[(0,259),(2,259),(133,259),(158,259)]),(272,[(0,275),(2,275),(133,275),(158,275)]),(384,[(0,387),(2,387),(133,387),(158,387)]),(400,[(0,400),(10,435),(148,435),(158,435)])] (by decide +kernel) (by decide +kernel)
lemma h311302 : Hole 6 304 0 304 :=
  hole [(0,[(0,3),(2,3),(133,3),(126,3)]),(16,[(0,19),(2,19),(133,19),(126,19)]),(32,[(0,35),(2,35),(133,35),(126,35)]),(48,[(0,48),(2,48),(133,48),(126,48)]),(256,[(0,259),(2,259),(133,259),(158,259)]),(272,[(0,275),(2,275),(133,275),(158,275)]),(288,[(0,291),(2,291),(133,291),(158,291)]),(304,[(0,304),(10,304),(148,304),(126,304)])] (by decide +kernel) (by decide +kernel)
lemma h344070 : Hole 6 336 0 336 :=
  hole [(0,[(0,3),(2,3),(133,3),(126,3)]),(16,[(0,19),(2,19),(133,19),(126,19)]),(64,[(0,67),(2,67),(133,67),(126,67)]),(80,[(0,83),(2,83),(5,83),(110,83)]),(256,[(0,259),(2,259),(133,259),(158,259)]),(272,[(0,275),(2,275),(133,275),(158,275)]),(320,[(0,323),(2,323),(133,323),(158,323)]),(336,[(0,336),(10,339),(148,339),(158,339)])] (by decide +kernel) (by decide +kernel)
lemma h425990 : Hole 6 416 0 416 :=
  hole [(0,[(0,3),(2,3),(133,3),(126,3)]),(32,[(0,35),(2,35),(133,35),(126,35)]),(128,[(0,131),(2,131),(133,131),(126,131)]),(160,[(0,163),(2,163),(5,163),(110,163)]),(256,[(0,259),(2,259),(133,259),(158,259)]),(288,[(0,291),(2,291),(133,291),(158,291)]),(384,[(0,387),(2,387),(133,387),(158,387)]),(416,[(0,416),(10,419),(148,419),(158,419)])] (by decide +kernel) (by decide +kernel)
lemma h458758 : Hole 6 448 0 448 :=
  hole [(0,[(0,3),(2,3),(133,3),(126,3)]),(64,[(0,67),(2,67),(133,67),(126,67)]),(128,[(0,131),(2,131),(133,131),(126,131)]),(192,[(0,195),(2,195),(133,195),(126,195)]),(256,[(0,259),(2,259),(133,259),(158,259)]),(320,[(0,323),(2,323),(133,323),(158,323)]),(384,[(0,387),(2,387),(133,387),(158,387)]),(448,[(0,448),(10,451),(148,451),(158,451)])] (by decide +kernel) (by decide +kernel)
lemma h360454 : Hole 6 352 0 352 :=
  hole [(0,[(0,3),(2,3),(133,3),(126,3)]),(32,[(0,35),(2,35),(133,35),(126,35)]),(64,[(0,67),(2,67),(133,67),(126,67)]),(96,[(0,115),(2,115),(5,115),(110,115)]),(256,[(0,259),(2,259),(133,259),(158,259)]),(288,[(0,291),(2,291),(133,291),(158,291)]),(320,[(0,323),(2,323),(133,323),(158,323)]),(352,[(0,352),(10,371),(148,371),(158,371)])] (by decide +kernel) (by decide +kernel)
lemma h147470 : Hole 14 144 6 0 :=
  hole [(0,[(0,3),(2,3),(133,3),(6,0),(24,3),(10,3),(156,3),(126,3)]),(16,[(0,19),(2,19),(133,19),(103,51),(24,19),(10,19),(156,19),(126,19)]),(128,[(0,131),(2,131),(133,131),(231,163),(24,131),(10,131),(156,131),(126,131)]),(144,[(0,179),(2,179),(5,179),(231,179),(8,179),(10,179),(109,179),(110,179)])] (by decide +kernel) (by decide +kernel)
lemma h98318 : Hole 14 96 6 0 :=
  hole [(0,[(0,3),(2,3),(133,3),(6,0),(24,3),(10,3),(156,3),(126,3)]),(32,[(0,35),(2,35),(133,35),(103,51),(24,35),(10,35),(156,35),(126,35)]),(64,[(0,67),(2,67),(133,67),(231,83),(24,67),(10,67),(156,67),(126,67)]),(96,[(0,115),(2,115),(5,115),(231,115),(8,115),(10,115),(109,115),(110,115)])] (by decide +kernel) (by decide +kernel)
lemma h409609 : Hole 9 400 9 400 :=
  hole [(0,[(0,3),(1,3),(10,3),(25,3)]),(16,[(0,19),(1,19),(10,19),(25,19)]),(128,[(0,131),(1,131),(10,131),(25,131)]),(144,[(0,179),(1,179),(8,179),(9,179)]),(256,[(0,259),(1,259),(10,259),(25,259)]),(272,[(0,275),(1,275),(10,275),(25,275)]),(384,[(0,387),(1,387),(10,387),(25,387)]),(400,[(148,435),(149,435),(10,435),(9,400)])] (by decide +kernel) (by decide +kernel)
lemma h311305 : Hole 9 304 9 304 :=
  hole [(0,[(0,3),(1,3),(10,3),(25,3)]),(16,[(0,19),(1,19),(10,19),(25,19)]),(32,[(0,35),(1,35),(10,35),(25,35)]),(48,[(0,48),(1,48),(10,48),(25,48)]),(256,[(0,259),(1,259),(10,259),(25,259)]),(272,[(0,275),(1,275),(10,275),(25,275)]),(288,[(0,291),(1,291),(10,291),(25,291)]),(304,[(148,304),(149,304),(10,304),(9,304)])] (by decide +kernel) (by decide +kernel)
lemma h344073 : Hole 9 336 9 336 :=
  hole [(0,[(0,3),(1,3),(10,3),(25,3)]),(16,[(0,19),(1,19),(10,19),(25,19)]),(64,[(0,67),(1,67),(10,67),(25,67)]),(80,[(0,83),(1,83),(8,83),(9,83)]),(256,[(0,259),(1,259),(10,259),(25,259)]),(272,[(0,275),(1,275),(10,275),(25,275)]),(320,[(0,323),(1,323),(10,323),(25,323)]),(336,[(148,339),(149,339),(10,339),(9,336)])] (by decide +kernel) (by decide +kernel)
lemma h425993 : Hole 9 416 9 416 :=
  hole [(0,[(0,3),(1,3),(10,3),(25,3)]),(32,[(0,35),(1,35),(10,35),(25,35)]),(128,[(0,131),(1,131),(10,131),(25,131)]),(160,[(0,163),(1,163),(8,163),(9,163)]),(256,[(0,259),(1,259),(10,259),(25,259)]),(288,[(0,291),(1,291),(10,291),(25,291)]),(384,[(0,387),(1,387),(10,387),(25,387)]),(416,[(148,419),(149,419),(10,419),(9,416)])] (by decide +kernel) (by decide +kernel)
lemma h458761 : Hole 9 448 9 448 :=
  hole [(0,[(0,3),(1,3),(10,3),(25,3)]),(64,[(0,67),(1,67),(10,67),(25,67)]),(128,[(0,131),(1,131),(10,131),(25,131)]),(192,[(0,195),(1,195),(10,195),(25,195)]),(256,[(0,259),(1,259),(10,259),(25,259)]),(320,[(0,323),(1,323),(10,323),(25,323)]),(384,[(0,387),(1,387),(10,387),(25,387)]),(448,[(148,451),(149,451),(10,451),(9,448)])] (by decide +kernel) (by decide +kernel)
lemma h360457 : Hole 9 352 9 352 :=
  hole [(0,[(0,3),(1,3),(10,3),(25,3)]),(32,[(0,35),(1,35),(10,35),(25,35)]),(64,[(0,67),(1,67),(10,67),(25,67)]),(96,[(0,115),(1,115),(8,115),(9,115)]),(256,[(0,259),(1,259),(10,259),(25,259)]),(288,[(0,291),(1,291),(10,291),(25,291)]),(320,[(0,323),(1,323),(10,323),(25,323)]),(352,[(148,371),(149,371),(10,371),(9,352)])] (by decide +kernel) (by decide +kernel)
lemma h147497 : Hole 41 144 41 0 :=
  hole [(0,[(0,3),(1,3),(10,3),(25,3),(244,3),(245,3),(106,3),(41,0)]),(16,[(0,19),(1,19),(10,19),(25,19),(244,19),(245,19),(106,19),(41,51)]),(128,[(0,131),(1,131),(10,131),(25,131),(244,131),(245,131),(106,131),(41,163)]),(144,[(0,179),(1,179),(8,179),(9,179),(32,179),(33,179),(40,179),(41,179)])] (by decide +kernel) (by decide +kernel)
lemma h98345 : Hole 41 96 41 0 :=
  hole [(0,[(0,3),(1,3),(10,3),(25,3),(244,3),(245,3),(106,3),(41,0)]),(32,[(0,35),(1,35),(10,35),(25,35),(244,35),(245,35),(106,35),(41,51)]),(64,[(0,67),(1,67),(10,67),(25,67),(244,67),(245,67),(106,67),(41,83)]),(96,[(0,115),(1,115),(8,115),(9,115),(32,115),(33,115),(40,115),(41,115)])] (by decide +kernel) (by decide +kernel)
lemma h409610 : Hole 10 400 2 400 :=
  hole [(0,[(0,3),(2,3),(24,3),(10,3)]),(16,[(0,19),(2,19),(24,19),(10,19)]),(128,[(0,131),(2,131),(24,131),(10,131)]),(144,[(0,179),(2,179),(8,179),(10,179)]),(256,[(0,259),(2,259),(24,259),(10,259)]),(272,[(0,275),(2,275),(24,275),(10,275)]),(384,[(0,387),(2,387),(24,387),(10,387)]),(400,[(148,435),(2,400),(156,435),(10,435)])] (by decide +kernel) (by decide +kernel)
lemma h311306 : Hole 10 304 2 304 :=
  hole [(0,[(0,3),(2,3),(24,3),(10,3)]),(16,[(0,19),(2,19),(24,19),(10,19)]),(32,[(0,35),(2,35),(24,35),(10,35)]),(48,[(0,48),(2,48),(24,48),(10,48)]),(256,[(0,259),(2,259),(24,259),(10,259)]),(272,[(0,275),(2,275),(24,275),(10,275)]),(288,[(0,291),(2,291),(24,291),(10,291)]),(304,[(148,304),(2,304),(156,304),(10,304)])] (by decide +kernel) (by decide +kernel)
lemma h344074 : Hole 10 336 2 336 :=
  hole [(0,[(0,3),(2,3),(24,3),(10,3)]),(16,[(0,19),(2,19),(24,19),(10,19)]),(64,[(0,67),(2,67),(24,67),(10,67)]),(80,[(0,83),(2,83),(8,83),(10,83)]),(256,[(0,259),(2,259),(24,259),(10,259)]),(272,[(0,275),(2,275),(24,275),(10,275)]),(320,[(0,323),(2,323),(24,323),(10,323)]),(336,[(148,339),(2,336),(156,339),(10,339)])] (by decide +kernel) (by decide +kernel)
lemma h425994 : Hole 10 416 2 416 :=
  hole [(0,[(0,3),(2,3),(24,3),(10,3)]),(32,[(0,35),(2,35),(24,35),(10,35)]),(128,[(0,131),(2,131),(24,131),(10,131)]),(160,[(0,163),(2,163),(8,163),(10,163)]),(256,[(0,259),(2,259),(24,259),(10,259)]),(288,[(0,291),(2,291),(24,291),(10,291)]),(384,[(0,387),(2,387),(24,387),(10,387)]),(416,[(148,419),(2,416),(156,419),(10,419)])] (by decide +kernel) (by decide +kernel)
lemma h458762 : Hole 10 448 2 448 :=
  hole [(0,[(0,3),(2,3),(24,3),(10,3)]),(64,[(0,67),(2,67),(24,67),(10,67)]),(128,[(0,131),(2,131),(24,131),(10,131)]),(192,[(0,195),(2,195),(24,195),(10,195)]),(256,[(0,259),(2,259),(24,259),(10,259)]),(320,[(0,323),(2,323),(24,323),(10,323)]),(384,[(0,387),(2,387),(24,387),(10,387)]),(448,[(148,451),(2,448),(156,451),(10,451)])] (by decide +kernel) (by decide +kernel)
lemma h360458 : Hole 10 352 2 352 :=
  hole [(0,[(0,3),(2,3),(24,3),(10,3)]),(32,[(0,35),(2,35),(24,35),(10,35)]),(64,[(0,67),(2,67),(24,67),(10,67)]),(96,[(0,115),(2,115),(8,115),(10,115)]),(256,[(0,259),(2,259),(24,259),(10,259)]),(288,[(0,291),(2,291),(24,291),(10,291)]),(320,[(0,323),(2,323),(24,323),(10,323)]),(352,[(148,371),(2,352),(156,371),(10,371)])] (by decide +kernel) (by decide +kernel)
end
end SuffixMatrix
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

namespace SuffixMatrix
open TightFace Finset AmpleBlock AmpleTen
open scoped Classical
noncomputable section

variable {f : MapK} (hf : Code exampleC 4 f) (hc : Copy f)
include hf hc

lemma z5_16384_131072 : ZeroPair f (tile 5 0) (Sum.inr 4) (Sum.inr 7) :=
  ⟨zero hf hc h409605 (insert (Sum.inr 4) (tile 5 0)) (Sum.inr 7) (by decide +kernel),
   zero hf hc h409605 (insert (Sum.inr 7) (tile 5 0)) (Sum.inr 4) (by decide +kernel),
   (cols hf h409605 (insert (Sum.inr 4) (tile 5 0)) (insert (Sum.inr 7) (tile 5 0)) (Sum.inr 4) (Sum.inr 7) (by decide +kernel))⟩

lemma z5_16384_32768 : ZeroPair f (tile 5 0) (Sum.inr 4) (Sum.inr 5) :=
  ⟨zero hf hc h311301 (insert (Sum.inr 4) (tile 5 0)) (Sum.inr 5) (by decide +kernel),
   zero hf hc h311301 (insert (Sum.inr 5) (tile 5 0)) (Sum.inr 4) (by decide +kernel),
   (cols hf h311301 (insert (Sum.inr 4) (tile 5 0)) (insert (Sum.inr 5) (tile 5 0)) (Sum.inr 4) (Sum.inr 5) (by decide +kernel))⟩

lemma z5_16384_65536 : ZeroPair f (tile 5 0) (Sum.inr 4) (Sum.inr 6) :=
  ⟨zero hf hc h344069 (insert (Sum.inr 4) (tile 5 0)) (Sum.inr 6) (by decide +kernel),
   zero hf hc h344069 (insert (Sum.inr 6) (tile 5 0)) (Sum.inr 4) (by decide +kernel),
   (cols hf h344069 (insert (Sum.inr 4) (tile 5 0)) (insert (Sum.inr 6) (tile 5 0)) (Sum.inr 4) (Sum.inr 6) (by decide +kernel))⟩

lemma z5_32768_131072 : ZeroPair f (tile 5 0) (Sum.inr 7) (Sum.inr 5) :=
  ⟨zero hf hc h425989 (insert (Sum.inr 7) (tile 5 0)) (Sum.inr 5) (by decide +kernel),
   zero hf hc h425989 (insert (Sum.inr 5) (tile 5 0)) (Sum.inr 7) (by decide +kernel),
   (cols hf h425989 (insert (Sum.inr 7) (tile 5 0)) (insert (Sum.inr 5) (tile 5 0)) (Sum.inr 7) (Sum.inr 5) (by decide +kernel))⟩

lemma z5_65536_131072 : ZeroPair f (tile 5 0) (Sum.inr 7) (Sum.inr 6) :=
  ⟨zero hf hc h458757 (insert (Sum.inr 7) (tile 5 0)) (Sum.inr 6) (by decide +kernel),
   zero hf hc h458757 (insert (Sum.inr 6) (tile 5 0)) (Sum.inr 7) (by decide +kernel),
   (cols hf h458757 (insert (Sum.inr 7) (tile 5 0)) (insert (Sum.inr 6) (tile 5 0)) (Sum.inr 7) (Sum.inr 6) (by decide +kernel))⟩

lemma z5_32768_65536 : ZeroPair f (tile 5 0) (Sum.inr 5) (Sum.inr 6) :=
  ⟨zero hf hc h360453 (insert (Sum.inr 5) (tile 5 0)) (Sum.inr 6) (by decide +kernel),
   zero hf hc h360453 (insert (Sum.inr 6) (tile 5 0)) (Sum.inr 5) (by decide +kernel),
   (cols hf h360453 (insert (Sum.inr 5) (tile 5 0)) (insert (Sum.inr 6) (tile 5 0)) (Sum.inr 5) (Sum.inr 6) (by decide +kernel))⟩

lemma pin7_2 : f (tile 7 0) (Sum.inl 1) = true :=
  inside
    (pairhit (rows hf h147463 (tile 7 0) (Sum.inr 4) (Sum.inr 7) false false (by decide +kernel))
      (rows hf h147463 (insert (Sum.inr 4) (tile 5 0)) (Sum.inl 1) (Sum.inr 7) true false (by decide +kernel))
      (rows hf h147463 (insert (Sum.inr 7) (tile 5 0)) (Sum.inl 1) (Sum.inr 4) true false (by decide +kernel))
      (cols hf h147463 (tile 7 0) (insert (Sum.inr 4) (tile 5 0)) (Sum.inl 1) (Sum.inr 4) (by decide +kernel))
      (cols hf h147463 (tile 7 0) (insert (Sum.inr 7) (tile 5 0)) (Sum.inl 1) (Sum.inr 7) (by decide +kernel))
      (z5_16384_131072 hf hc))
    (pairhit (rows hf h98311 (tile 7 0) (Sum.inr 5) (Sum.inr 6) false false (by decide +kernel))
      (rows hf h98311 (insert (Sum.inr 5) (tile 5 0)) (Sum.inl 1) (Sum.inr 6) true false (by decide +kernel))
      (rows hf h98311 (insert (Sum.inr 6) (tile 5 0)) (Sum.inl 1) (Sum.inr 5) true false (by decide +kernel))
      (cols hf h98311 (tile 7 0) (insert (Sum.inr 5) (tile 5 0)) (Sum.inl 1) (Sum.inr 5) (by decide +kernel))
      (cols hf h98311 (tile 7 0) (insert (Sum.inr 6) (tile 5 0)) (Sum.inl 1) (Sum.inr 6) (by decide +kernel))
      (z5_32768_65536 hf hc))
    (z5_16384_32768 hf hc) (z5_16384_65536 hf hc) (z5_32768_131072 hf hc) (z5_65536_131072 hf hc)

lemma pin13_8 : f (tile 13 0) (Sum.inl 3) = true :=
  inside
    (pairhit (rows hf h147469 (tile 13 0) (Sum.inr 4) (Sum.inr 7) false false (by decide +kernel))
      (rows hf h147469 (insert (Sum.inr 4) (tile 5 0)) (Sum.inl 3) (Sum.inr 7) true false (by decide +kernel))
      (rows hf h147469 (insert (Sum.inr 7) (tile 5 0)) (Sum.inl 3) (Sum.inr 4) true false (by decide +kernel))
      (cols hf h147469 (tile 13 0) (insert (Sum.inr 4) (tile 5 0)) (Sum.inl 3) (Sum.inr 4) (by decide +kernel))
      (cols hf h147469 (tile 13 0) (insert (Sum.inr 7) (tile 5 0)) (Sum.inl 3) (Sum.inr 7) (by decide +kernel))
      (z5_16384_131072 hf hc))
    (pairhit (rows hf h98317 (tile 13 0) (Sum.inr 5) (Sum.inr 6) false false (by decide +kernel))
      (rows hf h98317 (insert (Sum.inr 5) (tile 5 0)) (Sum.inl 3) (Sum.inr 6) true false (by decide +kernel))
      (rows hf h98317 (insert (Sum.inr 6) (tile 5 0)) (Sum.inl 3) (Sum.inr 5) true false (by decide +kernel))
      (cols hf h98317 (tile 13 0) (insert (Sum.inr 5) (tile 5 0)) (Sum.inl 3) (Sum.inr 5) (by decide +kernel))
      (cols hf h98317 (tile 13 0) (insert (Sum.inr 6) (tile 5 0)) (Sum.inl 3) (Sum.inr 6) (by decide +kernel))
      (z5_32768_65536 hf hc))
    (z5_16384_32768 hf hc) (z5_16384_65536 hf hc) (z5_32768_131072 hf hc) (z5_65536_131072 hf hc)

lemma pin133_128 : f (tile 133 0) (Sum.inl 7) = false :=
  inside
    (pairhit (rows hf h147589 (tile 133 0) (Sum.inr 4) (Sum.inr 7) false false (by decide +kernel))
      (rows hf h147589 (insert (Sum.inr 4) (tile 5 0)) (Sum.inl 7) (Sum.inr 7) false false (by decide +kernel))
      (rows hf h147589 (insert (Sum.inr 7) (tile 5 0)) (Sum.inl 7) (Sum.inr 4) false false (by decide +kernel))
      (cols hf h147589 (tile 133 0) (insert (Sum.inr 4) (tile 5 0)) (Sum.inl 7) (Sum.inr 4) (by decide +kernel))
      (cols hf h147589 (tile 133 0) (insert (Sum.inr 7) (tile 5 0)) (Sum.inl 7) (Sum.inr 7) (by decide +kernel))
      (z5_16384_131072 hf hc))
    (pairhit (rows hf h98437 (tile 133 0) (Sum.inr 5) (Sum.inr 6) false false (by decide +kernel))
      (rows hf h98437 (insert (Sum.inr 5) (tile 5 0)) (Sum.inl 7) (Sum.inr 6) false false (by decide +kernel))
      (rows hf h98437 (insert (Sum.inr 6) (tile 5 0)) (Sum.inl 7) (Sum.inr 5) false false (by decide +kernel))
      (cols hf h98437 (tile 133 0) (insert (Sum.inr 5) (tile 5 0)) (Sum.inl 7) (Sum.inr 5) (by decide +kernel))
      (cols hf h98437 (tile 133 0) (insert (Sum.inr 6) (tile 5 0)) (Sum.inl 7) (Sum.inr 6) (by decide +kernel))
      (z5_32768_65536 hf hc))
    (z5_16384_32768 hf hc) (z5_16384_65536 hf hc) (z5_32768_131072 hf hc) (z5_65536_131072 hf hc)

lemma z6_16384_131072 : ZeroPair f (tile 6 0) (Sum.inr 4) (Sum.inr 7) :=
  ⟨zero hf hc h409606 (insert (Sum.inr 4) (tile 6 0)) (Sum.inr 7) (by decide +kernel),
   zero hf hc h409606 (insert (Sum.inr 7) (tile 6 0)) (Sum.inr 4) (by decide +kernel),
   (cols hf h409606 (insert (Sum.inr 4) (tile 6 0)) (insert (Sum.inr 7) (tile 6 0)) (Sum.inr 4) (Sum.inr 7) (by decide +kernel))⟩

lemma z6_16384_32768 : ZeroPair f (tile 6 0) (Sum.inr 4) (Sum.inr 5) :=
  ⟨zero hf hc h311302 (insert (Sum.inr 4) (tile 6 0)) (Sum.inr 5) (by decide +kernel),
   zero hf hc h311302 (insert (Sum.inr 5) (tile 6 0)) (Sum.inr 4) (by decide +kernel),
   (cols hf h311302 (insert (Sum.inr 4) (tile 6 0)) (insert (Sum.inr 5) (tile 6 0)) (Sum.inr 4) (Sum.inr 5) (by decide +kernel))⟩

lemma z6_16384_65536 : ZeroPair f (tile 6 0) (Sum.inr 4) (Sum.inr 6) :=
  ⟨zero hf hc h344070 (insert (Sum.inr 4) (tile 6 0)) (Sum.inr 6) (by decide +kernel),
   zero hf hc h344070 (insert (Sum.inr 6) (tile 6 0)) (Sum.inr 4) (by decide +kernel),
   (cols hf h344070 (insert (Sum.inr 4) (tile 6 0)) (insert (Sum.inr 6) (tile 6 0)) (Sum.inr 4) (Sum.inr 6) (by decide +kernel))⟩

lemma z6_32768_131072 : ZeroPair f (tile 6 0) (Sum.inr 7) (Sum.inr 5) :=
  ⟨zero hf hc h425990 (insert (Sum.inr 7) (tile 6 0)) (Sum.inr 5) (by decide +kernel),
   zero hf hc h425990 (insert (Sum.inr 5) (tile 6 0)) (Sum.inr 7) (by decide +kernel),
   (cols hf h425990 (insert (Sum.inr 7) (tile 6 0)) (insert (Sum.inr 5) (tile 6 0)) (Sum.inr 7) (Sum.inr 5) (by decide +kernel))⟩

lemma z6_65536_131072 : ZeroPair f (tile 6 0) (Sum.inr 7) (Sum.inr 6) :=
  ⟨zero hf hc h458758 (insert (Sum.inr 7) (tile 6 0)) (Sum.inr 6) (by decide +kernel),
   zero hf hc h458758 (insert (Sum.inr 6) (tile 6 0)) (Sum.inr 7) (by decide +kernel),
   (cols hf h458758 (insert (Sum.inr 7) (tile 6 0)) (insert (Sum.inr 6) (tile 6 0)) (Sum.inr 7) (Sum.inr 6) (by decide +kernel))⟩

lemma z6_32768_65536 : ZeroPair f (tile 6 0) (Sum.inr 5) (Sum.inr 6) :=
  ⟨zero hf hc h360454 (insert (Sum.inr 5) (tile 6 0)) (Sum.inr 6) (by decide +kernel),
   zero hf hc h360454 (insert (Sum.inr 6) (tile 6 0)) (Sum.inr 5) (by decide +kernel),
   (cols hf h360454 (insert (Sum.inr 5) (tile 6 0)) (insert (Sum.inr 6) (tile 6 0)) (Sum.inr 5) (Sum.inr 6) (by decide +kernel))⟩

lemma pin7_1 : f (tile 7 0) (Sum.inl 0) = true :=
  inside
    (pairhit (rows hf h147463 (tile 7 0) (Sum.inr 4) (Sum.inr 7) false false (by decide +kernel))
      (rows hf h147463 (insert (Sum.inr 4) (tile 6 0)) (Sum.inl 0) (Sum.inr 7) true false (by decide +kernel))
      (rows hf h147463 (insert (Sum.inr 7) (tile 6 0)) (Sum.inl 0) (Sum.inr 4) true false (by decide +kernel))
      (cols hf h147463 (tile 7 0) (insert (Sum.inr 4) (tile 6 0)) (Sum.inl 0) (Sum.inr 4) (by decide +kernel))
      (cols hf h147463 (tile 7 0) (insert (Sum.inr 7) (tile 6 0)) (Sum.inl 0) (Sum.inr 7) (by decide +kernel))
      (z6_16384_131072 hf hc))
    (pairhit (rows hf h98311 (tile 7 0) (Sum.inr 5) (Sum.inr 6) false false (by decide +kernel))
      (rows hf h98311 (insert (Sum.inr 5) (tile 6 0)) (Sum.inl 0) (Sum.inr 6) true false (by decide +kernel))
      (rows hf h98311 (insert (Sum.inr 6) (tile 6 0)) (Sum.inl 0) (Sum.inr 5) true false (by decide +kernel))
      (cols hf h98311 (tile 7 0) (insert (Sum.inr 5) (tile 6 0)) (Sum.inl 0) (Sum.inr 5) (by decide +kernel))
      (cols hf h98311 (tile 7 0) (insert (Sum.inr 6) (tile 6 0)) (Sum.inl 0) (Sum.inr 6) (by decide +kernel))
      (z6_32768_65536 hf hc))
    (z6_16384_32768 hf hc) (z6_16384_65536 hf hc) (z6_32768_131072 hf hc) (z6_65536_131072 hf hc)

lemma pin14_8 : f (tile 14 0) (Sum.inl 3) = false :=
  inside
    (pairhit (rows hf h147470 (tile 14 0) (Sum.inr 4) (Sum.inr 7) false false (by decide +kernel))
      (rows hf h147470 (insert (Sum.inr 4) (tile 6 0)) (Sum.inl 3) (Sum.inr 7) false false (by decide +kernel))
      (rows hf h147470 (insert (Sum.inr 7) (tile 6 0)) (Sum.inl 3) (Sum.inr 4) false false (by decide +kernel))
      (cols hf h147470 (tile 14 0) (insert (Sum.inr 4) (tile 6 0)) (Sum.inl 3) (Sum.inr 4) (by decide +kernel))
      (cols hf h147470 (tile 14 0) (insert (Sum.inr 7) (tile 6 0)) (Sum.inl 3) (Sum.inr 7) (by decide +kernel))
      (z6_16384_131072 hf hc))
    (pairhit (rows hf h98318 (tile 14 0) (Sum.inr 5) (Sum.inr 6) false false (by decide +kernel))
      (rows hf h98318 (insert (Sum.inr 5) (tile 6 0)) (Sum.inl 3) (Sum.inr 6) false false (by decide +kernel))
      (rows hf h98318 (insert (Sum.inr 6) (tile 6 0)) (Sum.inl 3) (Sum.inr 5) false false (by decide +kernel))
      (cols hf h98318 (tile 14 0) (insert (Sum.inr 5) (tile 6 0)) (Sum.inl 3) (Sum.inr 5) (by decide +kernel))
      (cols hf h98318 (tile 14 0) (insert (Sum.inr 6) (tile 6 0)) (Sum.inl 3) (Sum.inr 6) (by decide +kernel))
      (z6_32768_65536 hf hc))
    (z6_16384_32768 hf hc) (z6_16384_65536 hf hc) (z6_32768_131072 hf hc) (z6_65536_131072 hf hc)

lemma pin22_16 : f (tile 22 0) (Sum.inl 4) = false :=
  inside
    (pairhit (rows hf h147478 (tile 22 0) (Sum.inr 4) (Sum.inr 7) false false (by decide +kernel))
      (rows hf h147478 (insert (Sum.inr 4) (tile 6 0)) (Sum.inl 4) (Sum.inr 7) false false (by decide +kernel))
      (rows hf h147478 (insert (Sum.inr 7) (tile 6 0)) (Sum.inl 4) (Sum.inr 4) false false (by decide +kernel))
      (cols hf h147478 (tile 22 0) (insert (Sum.inr 4) (tile 6 0)) (Sum.inl 4) (Sum.inr 4) (by decide +kernel))
      (cols hf h147478 (tile 22 0) (insert (Sum.inr 7) (tile 6 0)) (Sum.inl 4) (Sum.inr 7) (by decide +kernel))
      (z6_16384_131072 hf hc))
    (pairhit (rows hf h98326 (tile 22 0) (Sum.inr 5) (Sum.inr 6) false false (by decide +kernel))
      (rows hf h98326 (insert (Sum.inr 5) (tile 6 0)) (Sum.inl 4) (Sum.inr 6) false false (by decide +kernel))
      (rows hf h98326 (insert (Sum.inr 6) (tile 6 0)) (Sum.inl 4) (Sum.inr 5) false false (by decide +kernel))
      (cols hf h98326 (tile 22 0) (insert (Sum.inr 5) (tile 6 0)) (Sum.inl 4) (Sum.inr 5) (by decide +kernel))
      (cols hf h98326 (tile 22 0) (insert (Sum.inr 6) (tile 6 0)) (Sum.inl 4) (Sum.inr 6) (by decide +kernel))
      (z6_32768_65536 hf hc))
    (z6_16384_32768 hf hc) (z6_16384_65536 hf hc) (z6_32768_131072 hf hc) (z6_65536_131072 hf hc)

lemma z9_16384_131072 : ZeroPair f (tile 9 0) (Sum.inr 4) (Sum.inr 7) :=
  ⟨zero hf hc h409609 (insert (Sum.inr 4) (tile 9 0)) (Sum.inr 7) (by decide +kernel),
   zero hf hc h409609 (insert (Sum.inr 7) (tile 9 0)) (Sum.inr 4) (by decide +kernel),
   (cols hf h409609 (insert (Sum.inr 4) (tile 9 0)) (insert (Sum.inr 7) (tile 9 0)) (Sum.inr 4) (Sum.inr 7) (by decide +kernel))⟩

lemma z9_16384_32768 : ZeroPair f (tile 9 0) (Sum.inr 4) (Sum.inr 5) :=
  ⟨zero hf hc h311305 (insert (Sum.inr 4) (tile 9 0)) (Sum.inr 5) (by decide +kernel),
   zero hf hc h311305 (insert (Sum.inr 5) (tile 9 0)) (Sum.inr 4) (by decide +kernel),
   (cols hf h311305 (insert (Sum.inr 4) (tile 9 0)) (insert (Sum.inr 5) (tile 9 0)) (Sum.inr 4) (Sum.inr 5) (by decide +kernel))⟩

lemma z9_16384_65536 : ZeroPair f (tile 9 0) (Sum.inr 4) (Sum.inr 6) :=
  ⟨zero hf hc h344073 (insert (Sum.inr 4) (tile 9 0)) (Sum.inr 6) (by decide +kernel),
   zero hf hc h344073 (insert (Sum.inr 6) (tile 9 0)) (Sum.inr 4) (by decide +kernel),
   (cols hf h344073 (insert (Sum.inr 4) (tile 9 0)) (insert (Sum.inr 6) (tile 9 0)) (Sum.inr 4) (Sum.inr 6) (by decide +kernel))⟩

lemma z9_32768_131072 : ZeroPair f (tile 9 0) (Sum.inr 7) (Sum.inr 5) :=
  ⟨zero hf hc h425993 (insert (Sum.inr 7) (tile 9 0)) (Sum.inr 5) (by decide +kernel),
   zero hf hc h425993 (insert (Sum.inr 5) (tile 9 0)) (Sum.inr 7) (by decide +kernel),
   (cols hf h425993 (insert (Sum.inr 7) (tile 9 0)) (insert (Sum.inr 5) (tile 9 0)) (Sum.inr 7) (Sum.inr 5) (by decide +kernel))⟩

lemma z9_65536_131072 : ZeroPair f (tile 9 0) (Sum.inr 7) (Sum.inr 6) :=
  ⟨zero hf hc h458761 (insert (Sum.inr 7) (tile 9 0)) (Sum.inr 6) (by decide +kernel),
   zero hf hc h458761 (insert (Sum.inr 6) (tile 9 0)) (Sum.inr 7) (by decide +kernel),
   (cols hf h458761 (insert (Sum.inr 7) (tile 9 0)) (insert (Sum.inr 6) (tile 9 0)) (Sum.inr 7) (Sum.inr 6) (by decide +kernel))⟩

lemma z9_32768_65536 : ZeroPair f (tile 9 0) (Sum.inr 5) (Sum.inr 6) :=
  ⟨zero hf hc h360457 (insert (Sum.inr 5) (tile 9 0)) (Sum.inr 6) (by decide +kernel),
   zero hf hc h360457 (insert (Sum.inr 6) (tile 9 0)) (Sum.inr 5) (by decide +kernel),
   (cols hf h360457 (insert (Sum.inr 5) (tile 9 0)) (insert (Sum.inr 6) (tile 9 0)) (Sum.inr 5) (Sum.inr 6) (by decide +kernel))⟩

lemma pin13_4 : f (tile 13 0) (Sum.inl 2) = true :=
  inside
    (pairhit (rows hf h147469 (tile 13 0) (Sum.inr 4) (Sum.inr 7) false false (by decide +kernel))
      (rows hf h147469 (insert (Sum.inr 4) (tile 9 0)) (Sum.inl 2) (Sum.inr 7) true false (by decide +kernel))
      (rows hf h147469 (insert (Sum.inr 7) (tile 9 0)) (Sum.inl 2) (Sum.inr 4) true false (by decide +kernel))
      (cols hf h147469 (tile 13 0) (insert (Sum.inr 4) (tile 9 0)) (Sum.inl 2) (Sum.inr 4) (by decide +kernel))
      (cols hf h147469 (tile 13 0) (insert (Sum.inr 7) (tile 9 0)) (Sum.inl 2) (Sum.inr 7) (by decide +kernel))
      (z9_16384_131072 hf hc))
    (pairhit (rows hf h98317 (tile 13 0) (Sum.inr 5) (Sum.inr 6) false false (by decide +kernel))
      (rows hf h98317 (insert (Sum.inr 5) (tile 9 0)) (Sum.inl 2) (Sum.inr 6) true false (by decide +kernel))
      (rows hf h98317 (insert (Sum.inr 6) (tile 9 0)) (Sum.inl 2) (Sum.inr 5) true false (by decide +kernel))
      (cols hf h98317 (tile 13 0) (insert (Sum.inr 5) (tile 9 0)) (Sum.inl 2) (Sum.inr 5) (by decide +kernel))
      (cols hf h98317 (tile 13 0) (insert (Sum.inr 6) (tile 9 0)) (Sum.inl 2) (Sum.inr 6) (by decide +kernel))
      (z9_32768_65536 hf hc))
    (z9_16384_32768 hf hc) (z9_16384_65536 hf hc) (z9_32768_131072 hf hc) (z9_65536_131072 hf hc)

lemma pin41_32 : f (tile 41 0) (Sum.inl 5) = true :=
  inside
    (pairhit (rows hf h147497 (tile 41 0) (Sum.inr 4) (Sum.inr 7) false false (by decide +kernel))
      (rows hf h147497 (insert (Sum.inr 4) (tile 9 0)) (Sum.inl 5) (Sum.inr 7) true false (by decide +kernel))
      (rows hf h147497 (insert (Sum.inr 7) (tile 9 0)) (Sum.inl 5) (Sum.inr 4) true false (by decide +kernel))
      (cols hf h147497 (tile 41 0) (insert (Sum.inr 4) (tile 9 0)) (Sum.inl 5) (Sum.inr 4) (by decide +kernel))
      (cols hf h147497 (tile 41 0) (insert (Sum.inr 7) (tile 9 0)) (Sum.inl 5) (Sum.inr 7) (by decide +kernel))
      (z9_16384_131072 hf hc))
    (pairhit (rows hf h98345 (tile 41 0) (Sum.inr 5) (Sum.inr 6) false false (by decide +kernel))
      (rows hf h98345 (insert (Sum.inr 5) (tile 9 0)) (Sum.inl 5) (Sum.inr 6) true false (by decide +kernel))
      (rows hf h98345 (insert (Sum.inr 6) (tile 9 0)) (Sum.inl 5) (Sum.inr 5) true false (by decide +kernel))
      (cols hf h98345 (tile 41 0) (insert (Sum.inr 5) (tile 9 0)) (Sum.inl 5) (Sum.inr 5) (by decide +kernel))
      (cols hf h98345 (tile 41 0) (insert (Sum.inr 6) (tile 9 0)) (Sum.inl 5) (Sum.inr 6) (by decide +kernel))
      (z9_32768_65536 hf hc))
    (z9_16384_32768 hf hc) (z9_16384_65536 hf hc) (z9_32768_131072 hf hc) (z9_65536_131072 hf hc)

lemma z10_16384_131072 : ZeroPair f (tile 10 0) (Sum.inr 4) (Sum.inr 7) :=
  ⟨zero hf hc h409610 (insert (Sum.inr 4) (tile 10 0)) (Sum.inr 7) (by decide +kernel),
   zero hf hc h409610 (insert (Sum.inr 7) (tile 10 0)) (Sum.inr 4) (by decide +kernel),
   (cols hf h409610 (insert (Sum.inr 4) (tile 10 0)) (insert (Sum.inr 7) (tile 10 0)) (Sum.inr 4) (Sum.inr 7) (by decide +kernel))⟩

lemma z10_16384_32768 : ZeroPair f (tile 10 0) (Sum.inr 4) (Sum.inr 5) :=
  ⟨zero hf hc h311306 (insert (Sum.inr 4) (tile 10 0)) (Sum.inr 5) (by decide +kernel),
   zero hf hc h311306 (insert (Sum.inr 5) (tile 10 0)) (Sum.inr 4) (by decide +kernel),
   (cols hf h311306 (insert (Sum.inr 4) (tile 10 0)) (insert (Sum.inr 5) (tile 10 0)) (Sum.inr 4) (Sum.inr 5) (by decide +kernel))⟩

lemma z10_16384_65536 : ZeroPair f (tile 10 0) (Sum.inr 4) (Sum.inr 6) :=
  ⟨zero hf hc h344074 (insert (Sum.inr 4) (tile 10 0)) (Sum.inr 6) (by decide +kernel),
   zero hf hc h344074 (insert (Sum.inr 6) (tile 10 0)) (Sum.inr 4) (by decide +kernel),
   (cols hf h344074 (insert (Sum.inr 4) (tile 10 0)) (insert (Sum.inr 6) (tile 10 0)) (Sum.inr 4) (Sum.inr 6) (by decide +kernel))⟩

lemma z10_32768_131072 : ZeroPair f (tile 10 0) (Sum.inr 7) (Sum.inr 5) :=
  ⟨zero hf hc h425994 (insert (Sum.inr 7) (tile 10 0)) (Sum.inr 5) (by decide +kernel),
   zero hf hc h425994 (insert (Sum.inr 5) (tile 10 0)) (Sum.inr 7) (by decide +kernel),
   (cols hf h425994 (insert (Sum.inr 7) (tile 10 0)) (insert (Sum.inr 5) (tile 10 0)) (Sum.inr 7) (Sum.inr 5) (by decide +kernel))⟩

lemma z10_65536_131072 : ZeroPair f (tile 10 0) (Sum.inr 7) (Sum.inr 6) :=
  ⟨zero hf hc h458762 (insert (Sum.inr 7) (tile 10 0)) (Sum.inr 6) (by decide +kernel),
   zero hf hc h458762 (insert (Sum.inr 6) (tile 10 0)) (Sum.inr 7) (by decide +kernel),
   (cols hf h458762 (insert (Sum.inr 7) (tile 10 0)) (insert (Sum.inr 6) (tile 10 0)) (Sum.inr 7) (Sum.inr 6) (by decide +kernel))⟩

lemma z10_32768_65536 : ZeroPair f (tile 10 0) (Sum.inr 5) (Sum.inr 6) :=
  ⟨zero hf hc h360458 (insert (Sum.inr 5) (tile 10 0)) (Sum.inr 6) (by decide +kernel),
   zero hf hc h360458 (insert (Sum.inr 6) (tile 10 0)) (Sum.inr 5) (by decide +kernel),
   (cols hf h360458 (insert (Sum.inr 5) (tile 10 0)) (insert (Sum.inr 6) (tile 10 0)) (Sum.inr 5) (Sum.inr 6) (by decide +kernel))⟩

lemma pin14_4 : f (tile 14 0) (Sum.inl 2) = true :=
  inside
    (pairhit (rows hf h147470 (tile 14 0) (Sum.inr 4) (Sum.inr 7) false false (by decide +kernel))
      (rows hf h147470 (insert (Sum.inr 4) (tile 10 0)) (Sum.inl 2) (Sum.inr 7) true false (by decide +kernel))
      (rows hf h147470 (insert (Sum.inr 7) (tile 10 0)) (Sum.inl 2) (Sum.inr 4) true false (by decide +kernel))
      (cols hf h147470 (tile 14 0) (insert (Sum.inr 4) (tile 10 0)) (Sum.inl 2) (Sum.inr 4) (by decide +kernel))
      (cols hf h147470 (tile 14 0) (insert (Sum.inr 7) (tile 10 0)) (Sum.inl 2) (Sum.inr 7) (by decide +kernel))
      (z10_16384_131072 hf hc))
    (pairhit (rows hf h98318 (tile 14 0) (Sum.inr 5) (Sum.inr 6) false false (by decide +kernel))
      (rows hf h98318 (insert (Sum.inr 5) (tile 10 0)) (Sum.inl 2) (Sum.inr 6) true false (by decide +kernel))
      (rows hf h98318 (insert (Sum.inr 6) (tile 10 0)) (Sum.inl 2) (Sum.inr 5) true false (by decide +kernel))
      (cols hf h98318 (tile 14 0) (insert (Sum.inr 5) (tile 10 0)) (Sum.inl 2) (Sum.inr 5) (by decide +kernel))
      (cols hf h98318 (tile 14 0) (insert (Sum.inr 6) (tile 10 0)) (Sum.inl 2) (Sum.inr 6) (by decide +kernel))
      (z10_32768_65536 hf hc))
    (z10_16384_32768 hf hc) (z10_16384_65536 hf hc) (z10_32768_131072 hf hc) (z10_65536_131072 hf hc)

lemma pin266_256 : f (tile 266 0) (Sum.inl 8) = true :=
  inside
    (pairhit (rows hf h147722 (tile 266 0) (Sum.inr 4) (Sum.inr 7) false false (by decide +kernel))
      (rows hf h147722 (insert (Sum.inr 4) (tile 10 0)) (Sum.inl 8) (Sum.inr 7) true false (by decide +kernel))
      (rows hf h147722 (insert (Sum.inr 7) (tile 10 0)) (Sum.inl 8) (Sum.inr 4) true false (by decide +kernel))
      (cols hf h147722 (tile 266 0) (insert (Sum.inr 4) (tile 10 0)) (Sum.inl 8) (Sum.inr 4) (by decide +kernel))
      (cols hf h147722 (tile 266 0) (insert (Sum.inr 7) (tile 10 0)) (Sum.inl 8) (Sum.inr 7) (by decide +kernel))
      (z10_16384_131072 hf hc))
    (pairhit (rows hf h98570 (tile 266 0) (Sum.inr 5) (Sum.inr 6) false false (by decide +kernel))
      (rows hf h98570 (insert (Sum.inr 5) (tile 10 0)) (Sum.inl 8) (Sum.inr 6) true false (by decide +kernel))
      (rows hf h98570 (insert (Sum.inr 6) (tile 10 0)) (Sum.inl 8) (Sum.inr 5) true false (by decide +kernel))
      (cols hf h98570 (tile 266 0) (insert (Sum.inr 5) (tile 10 0)) (Sum.inl 8) (Sum.inr 5) (by decide +kernel))
      (cols hf h98570 (tile 266 0) (insert (Sum.inr 6) (tile 10 0)) (Sum.inl 8) (Sum.inr 6) (by decide +kernel))
      (z10_32768_65536 hf hc))
    (z10_16384_32768 hf hc) (z10_16384_65536 hf hc) (z10_32768_131072 hf hc) (z10_65536_131072 hf hc)

lemma z20_16384_131072 : ZeroPair f (tile 20 0) (Sum.inr 4) (Sum.inr 7) :=
  ⟨zero hf hc h409620 (insert (Sum.inr 4) (tile 20 0)) (Sum.inr 7) (by decide +kernel),
   zero hf hc h409620 (insert (Sum.inr 7) (tile 20 0)) (Sum.inr 4) (by decide +kernel),
   (cols hf h409620 (insert (Sum.inr 4) (tile 20 0)) (insert (Sum.inr 7) (tile 20 0)) (Sum.inr 4) (Sum.inr 7) (by decide +kernel))⟩

lemma z20_16384_32768 : ZeroPair f (tile 20 0) (Sum.inr 4) (Sum.inr 5) :=
  ⟨zero hf hc h311316 (insert (Sum.inr 4) (tile 20 0)) (Sum.inr 5) (by decide +kernel),
   zero hf hc h311316 (insert (Sum.inr 5) (tile 20 0)) (Sum.inr 4) (by decide +kernel),
   (cols hf h311316 (insert (Sum.inr 4) (tile 20 0)) (insert (Sum.inr 5) (tile 20 0)) (Sum.inr 4) (Sum.inr 5) (by decide +kernel))⟩

lemma z20_16384_65536 : ZeroPair f (tile 20 0) (Sum.inr 4) (Sum.inr 6) :=
  ⟨zero hf hc h344084 (insert (Sum.inr 4) (tile 20 0)) (Sum.inr 6) (by decide +kernel),
   zero hf hc h344084 (insert (Sum.inr 6) (tile 20 0)) (Sum.inr 4) (by decide +kernel),
   (cols hf h344084 (insert (Sum.inr 4) (tile 20 0)) (insert (Sum.inr 6) (tile 20 0)) (Sum.inr 4) (Sum.inr 6) (by decide +kernel))⟩

lemma z20_32768_131072 : ZeroPair f (tile 20 0) (Sum.inr 7) (Sum.inr 5) :=
  ⟨zero hf hc h426004 (insert (Sum.inr 7) (tile 20 0)) (Sum.inr 5) (by decide +kernel),
   zero hf hc h426004 (insert (Sum.inr 5) (tile 20 0)) (Sum.inr 7) (by decide +kernel),
   (cols hf h426004 (insert (Sum.inr 7) (tile 20 0)) (insert (Sum.inr 5) (tile 20 0)) (Sum.inr 7) (Sum.inr 5) (by decide +kernel))⟩

lemma z20_65536_131072 : ZeroPair f (tile 20 0) (Sum.inr 7) (Sum.inr 6) :=
  ⟨zero hf hc h458772 (insert (Sum.inr 7) (tile 20 0)) (Sum.inr 6) (by decide +kernel),
   zero hf hc h458772 (insert (Sum.inr 6) (tile 20 0)) (Sum.inr 7) (by decide +kernel),
   (cols hf h458772 (insert (Sum.inr 7) (tile 20 0)) (insert (Sum.inr 6) (tile 20 0)) (Sum.inr 7) (Sum.inr 6) (by decide +kernel))⟩

lemma z20_32768_65536 : ZeroPair f (tile 20 0) (Sum.inr 5) (Sum.inr 6) :=
  ⟨zero hf hc h360468 (insert (Sum.inr 5) (tile 20 0)) (Sum.inr 6) (by decide +kernel),
   zero hf hc h360468 (insert (Sum.inr 6) (tile 20 0)) (Sum.inr 5) (by decide +kernel),
   (cols hf h360468 (insert (Sum.inr 5) (tile 20 0)) (insert (Sum.inr 6) (tile 20 0)) (Sum.inr 5) (Sum.inr 6) (by decide +kernel))⟩

lemma pin22_2 : f (tile 22 0) (Sum.inl 1) = true :=
  inside
    (pairhit (rows hf h147478 (tile 22 0) (Sum.inr 4) (Sum.inr 7) false false (by decide +kernel))
      (rows hf h147478 (insert (Sum.inr 4) (tile 20 0)) (Sum.inl 1) (Sum.inr 7) true false (by decide +kernel))
      (rows hf h147478 (insert (Sum.inr 7) (tile 20 0)) (Sum.inl 1) (Sum.inr 4) true false (by decide +kernel))
      (cols hf h147478 (tile 22 0) (insert (Sum.inr 4) (tile 20 0)) (Sum.inl 1) (Sum.inr 4) (by decide +kernel))
      (cols hf h147478 (tile 22 0) (insert (Sum.inr 7) (tile 20 0)) (Sum.inl 1) (Sum.inr 7) (by decide +kernel))
      (z20_16384_131072 hf hc))
    (pairhit (rows hf h98326 (tile 22 0) (Sum.inr 5) (Sum.inr 6) false false (by decide +kernel))
      (rows hf h98326 (insert (Sum.inr 5) (tile 20 0)) (Sum.inl 1) (Sum.inr 6) true false (by decide +kernel))
      (rows hf h98326 (insert (Sum.inr 6) (tile 20 0)) (Sum.inl 1) (Sum.inr 5) true false (by decide +kernel))
      (cols hf h98326 (tile 22 0) (insert (Sum.inr 5) (tile 20 0)) (Sum.inl 1) (Sum.inr 5) (by decide +kernel))
      (cols hf h98326 (tile 22 0) (insert (Sum.inr 6) (tile 20 0)) (Sum.inl 1) (Sum.inr 6) (by decide +kernel))
      (z20_32768_65536 hf hc))
    (z20_16384_32768 hf hc) (z20_16384_65536 hf hc) (z20_32768_131072 hf hc) (z20_65536_131072 hf hc)

lemma pin52_32 : f (tile 52 0) (Sum.inl 5) = true :=
  inside
    (pairhit (rows hf h147508 (tile 52 0) (Sum.inr 4) (Sum.inr 7) false false (by decide +kernel))
      (rows hf h147508 (insert (Sum.inr 4) (tile 20 0)) (Sum.inl 5) (Sum.inr 7) true false (by decide +kernel))
      (rows hf h147508 (insert (Sum.inr 7) (tile 20 0)) (Sum.inl 5) (Sum.inr 4) true false (by decide +kernel))
      (cols hf h147508 (tile 52 0) (insert (Sum.inr 4) (tile 20 0)) (Sum.inl 5) (Sum.inr 4) (by decide +kernel))
      (cols hf h147508 (tile 52 0) (insert (Sum.inr 7) (tile 20 0)) (Sum.inl 5) (Sum.inr 7) (by decide +kernel))
      (z20_16384_131072 hf hc))
    (pairhit (rows hf h98356 (tile 52 0) (Sum.inr 5) (Sum.inr 6) false false (by decide +kernel))
      (rows hf h98356 (insert (Sum.inr 5) (tile 20 0)) (Sum.inl 5) (Sum.inr 6) true false (by decide +kernel))
      (rows hf h98356 (insert (Sum.inr 6) (tile 20 0)) (Sum.inl 5) (Sum.inr 5) true false (by decide +kernel))
      (cols hf h98356 (tile 52 0) (insert (Sum.inr 5) (tile 20 0)) (Sum.inl 5) (Sum.inr 5) (by decide +kernel))
      (cols hf h98356 (tile 52 0) (insert (Sum.inr 6) (tile 20 0)) (Sum.inl 5) (Sum.inr 6) (by decide +kernel))
      (z20_32768_65536 hf hc))
    (z20_16384_32768 hf hc) (z20_16384_65536 hf hc) (z20_32768_131072 hf hc) (z20_65536_131072 hf hc)

lemma z33_1024_8192 : ZeroPair f (tile 33 0) (Sum.inr 0) (Sum.inr 3) :=
  ⟨zero hf hc h271393 (insert (Sum.inr 0) (tile 33 0)) (Sum.inr 3) (by decide +kernel),
   zero hf hc h271393 (insert (Sum.inr 3) (tile 33 0)) (Sum.inr 0) (by decide +kernel),
   (cols hf h271393 (insert (Sum.inr 0) (tile 33 0)) (insert (Sum.inr 3) (tile 33 0)) (Sum.inr 0) (Sum.inr 3) (by decide +kernel))⟩

lemma z33_1024_2048 : ZeroPair f (tile 33 0) (Sum.inr 0) (Sum.inr 1) :=
  ⟨zero hf hc h265249 (insert (Sum.inr 0) (tile 33 0)) (Sum.inr 1) (by decide +kernel),
   zero hf hc h265249 (insert (Sum.inr 1) (tile 33 0)) (Sum.inr 0) (by decide +kernel),
   (cols hf h265249 (insert (Sum.inr 0) (tile 33 0)) (insert (Sum.inr 1) (tile 33 0)) (Sum.inr 0) (Sum.inr 1) (by decide +kernel))⟩

lemma z33_1024_4096 : ZeroPair f (tile 33 0) (Sum.inr 0) (Sum.inr 2) :=
  ⟨zero hf hc h267297 (insert (Sum.inr 0) (tile 33 0)) (Sum.inr 2) (by decide +kernel),
   zero hf hc h267297 (insert (Sum.inr 2) (tile 33 0)) (Sum.inr 0) (by decide +kernel),
   (cols hf h267297 (insert (Sum.inr 0) (tile 33 0)) (insert (Sum.inr 2) (tile 33 0)) (Sum.inr 0) (Sum.inr 2) (by decide +kernel))⟩

lemma z33_2048_8192 : ZeroPair f (tile 33 0) (Sum.inr 3) (Sum.inr 1) :=
  ⟨zero hf hc h272417 (insert (Sum.inr 3) (tile 33 0)) (Sum.inr 1) (by decide +kernel),
   zero hf hc h272417 (insert (Sum.inr 1) (tile 33 0)) (Sum.inr 3) (by decide +kernel),
   (cols hf h272417 (insert (Sum.inr 3) (tile 33 0)) (insert (Sum.inr 1) (tile 33 0)) (Sum.inr 3) (Sum.inr 1) (by decide +kernel))⟩

lemma z33_4096_8192 : ZeroPair f (tile 33 0) (Sum.inr 3) (Sum.inr 2) :=
  ⟨zero hf hc h274465 (insert (Sum.inr 3) (tile 33 0)) (Sum.inr 2) (by decide +kernel),
   zero hf hc h274465 (insert (Sum.inr 2) (tile 33 0)) (Sum.inr 3) (by decide +kernel),
   (cols hf h274465 (insert (Sum.inr 3) (tile 33 0)) (insert (Sum.inr 2) (tile 33 0)) (Sum.inr 3) (Sum.inr 2) (by decide +kernel))⟩

lemma z33_2048_4096 : ZeroPair f (tile 33 0) (Sum.inr 1) (Sum.inr 2) :=
  ⟨zero hf hc h268321 (insert (Sum.inr 1) (tile 33 0)) (Sum.inr 2) (by decide +kernel),
   zero hf hc h268321 (insert (Sum.inr 2) (tile 33 0)) (Sum.inr 1) (by decide +kernel),
   (cols hf h268321 (insert (Sum.inr 1) (tile 33 0)) (insert (Sum.inr 2) (tile 33 0)) (Sum.inr 1) (Sum.inr 2) (by decide +kernel))⟩

lemma pin41_8 : f (tile 41 0) (Sum.inl 3) = true :=
  inside
    (pairhit (rows hf h9257 (tile 41 0) (Sum.inr 0) (Sum.inr 3) false false (by decide +kernel))
      (rows hf h9257 (insert (Sum.inr 0) (tile 33 0)) (Sum.inl 3) (Sum.inr 3) true false (by decide +kernel))
      (rows hf h9257 (insert (Sum.inr 3) (tile 33 0)) (Sum.inl 3) (Sum.inr 0) true false (by decide +kernel))
      (cols hf h9257 (tile 41 0) (insert (Sum.inr 0) (tile 33 0)) (Sum.inl 3) (Sum.inr 0) (by decide +kernel))
      (cols hf h9257 (tile 41 0) (insert (Sum.inr 3) (tile 33 0)) (Sum.inl 3) (Sum.inr 3) (by decide +kernel))
      (z33_1024_8192 hf hc))
    (pairhit (rows hf h6185 (tile 41 0) (Sum.inr 1) (Sum.inr 2) false false (by decide +kernel))
      (rows hf h6185 (insert (Sum.inr 1) (tile 33 0)) (Sum.inl 3) (Sum.inr 2) true false (by decide +kernel))
      (rows hf h6185 (insert (Sum.inr 2) (tile 33 0)) (Sum.inl 3) (Sum.inr 1) true false (by decide +kernel))
      (cols hf h6185 (tile 41 0) (insert (Sum.inr 1) (tile 33 0)) (Sum.inl 3) (Sum.inr 1) (by decide +kernel))
      (cols hf h6185 (tile 41 0) (insert (Sum.inr 2) (tile 33 0)) (Sum.inl 3) (Sum.inr 2) (by decide +kernel))
      (z33_2048_4096 hf hc))
    (z33_1024_2048 hf hc) (z33_1024_4096 hf hc) (z33_2048_8192 hf hc) (z33_4096_8192 hf hc)

lemma pin97_64 : f (tile 97 0) (Sum.inl 6) = false :=
  inside
    (pairhit (rows hf h9313 (tile 97 0) (Sum.inr 0) (Sum.inr 3) false false (by decide +kernel))
      (rows hf h9313 (insert (Sum.inr 0) (tile 33 0)) (Sum.inl 6) (Sum.inr 3) false false (by decide +kernel))
      (rows hf h9313 (insert (Sum.inr 3) (tile 33 0)) (Sum.inl 6) (Sum.inr 0) false false (by decide +kernel))
      (cols hf h9313 (tile 97 0) (insert (Sum.inr 0) (tile 33 0)) (Sum.inl 6) (Sum.inr 0) (by decide +kernel))
      (cols hf h9313 (tile 97 0) (insert (Sum.inr 3) (tile 33 0)) (Sum.inl 6) (Sum.inr 3) (by decide +kernel))
      (z33_1024_8192 hf hc))
    (pairhit (rows hf h6241 (tile 97 0) (Sum.inr 1) (Sum.inr 2) false false (by decide +kernel))
      (rows hf h6241 (insert (Sum.inr 1) (tile 33 0)) (Sum.inl 6) (Sum.inr 2) false false (by decide +kernel))
      (rows hf h6241 (insert (Sum.inr 2) (tile 33 0)) (Sum.inl 6) (Sum.inr 1) false false (by decide +kernel))
      (cols hf h6241 (tile 97 0) (insert (Sum.inr 1) (tile 33 0)) (Sum.inl 6) (Sum.inr 1) (by decide +kernel))
      (cols hf h6241 (tile 97 0) (insert (Sum.inr 2) (tile 33 0)) (Sum.inl 6) (Sum.inr 2) (by decide +kernel))
      (z33_2048_4096 hf hc))
    (z33_1024_2048 hf hc) (z33_1024_4096 hf hc) (z33_2048_8192 hf hc) (z33_4096_8192 hf hc)

lemma z48_1024_8192 : ZeroPair f (tile 48 0) (Sum.inr 0) (Sum.inr 3) :=
  ⟨zero hf hc h271408 (insert (Sum.inr 0) (tile 48 0)) (Sum.inr 3) (by decide +kernel),
   zero hf hc h271408 (insert (Sum.inr 3) (tile 48 0)) (Sum.inr 0) (by decide +kernel),
   (cols hf h271408 (insert (Sum.inr 0) (tile 48 0)) (insert (Sum.inr 3) (tile 48 0)) (Sum.inr 0) (Sum.inr 3) (by decide +kernel))⟩

lemma z48_1024_2048 : ZeroPair f (tile 48 0) (Sum.inr 0) (Sum.inr 1) :=
  ⟨zero hf hc h265264 (insert (Sum.inr 0) (tile 48 0)) (Sum.inr 1) (by decide +kernel),
   zero hf hc h265264 (insert (Sum.inr 1) (tile 48 0)) (Sum.inr 0) (by decide +kernel),
   (cols hf h265264 (insert (Sum.inr 0) (tile 48 0)) (insert (Sum.inr 1) (tile 48 0)) (Sum.inr 0) (Sum.inr 1) (by decide +kernel))⟩

lemma z48_1024_4096 : ZeroPair f (tile 48 0) (Sum.inr 0) (Sum.inr 2) :=
  ⟨zero hf hc h267312 (insert (Sum.inr 0) (tile 48 0)) (Sum.inr 2) (by decide +kernel),
   zero hf hc h267312 (insert (Sum.inr 2) (tile 48 0)) (Sum.inr 0) (by decide +kernel),
   (cols hf h267312 (insert (Sum.inr 0) (tile 48 0)) (insert (Sum.inr 2) (tile 48 0)) (Sum.inr 0) (Sum.inr 2) (by decide +kernel))⟩

lemma z48_2048_8192 : ZeroPair f (tile 48 0) (Sum.inr 3) (Sum.inr 1) :=
  ⟨zero hf hc h272432 (insert (Sum.inr 3) (tile 48 0)) (Sum.inr 1) (by decide +kernel),
   zero hf hc h272432 (insert (Sum.inr 1) (tile 48 0)) (Sum.inr 3) (by decide +kernel),
   (cols hf h272432 (insert (Sum.inr 3) (tile 48 0)) (insert (Sum.inr 1) (tile 48 0)) (Sum.inr 3) (Sum.inr 1) (by decide +kernel))⟩

lemma z48_4096_8192 : ZeroPair f (tile 48 0) (Sum.inr 3) (Sum.inr 2) :=
  ⟨zero hf hc h274480 (insert (Sum.inr 3) (tile 48 0)) (Sum.inr 2) (by decide +kernel),
   zero hf hc h274480 (insert (Sum.inr 2) (tile 48 0)) (Sum.inr 3) (by decide +kernel),
   (cols hf h274480 (insert (Sum.inr 3) (tile 48 0)) (insert (Sum.inr 2) (tile 48 0)) (Sum.inr 3) (Sum.inr 2) (by decide +kernel))⟩

lemma z48_2048_4096 : ZeroPair f (tile 48 0) (Sum.inr 1) (Sum.inr 2) :=
  ⟨zero hf hc h268336 (insert (Sum.inr 1) (tile 48 0)) (Sum.inr 2) (by decide +kernel),
   zero hf hc h268336 (insert (Sum.inr 2) (tile 48 0)) (Sum.inr 1) (by decide +kernel),
   (cols hf h268336 (insert (Sum.inr 1) (tile 48 0)) (insert (Sum.inr 2) (tile 48 0)) (Sum.inr 1) (Sum.inr 2) (by decide +kernel))⟩

lemma pin52_4 : f (tile 52 0) (Sum.inl 2) = true :=
  inside
    (pairhit (rows hf h9268 (tile 52 0) (Sum.inr 0) (Sum.inr 3) false false (by decide +kernel))
      (rows hf h9268 (insert (Sum.inr 0) (tile 48 0)) (Sum.inl 2) (Sum.inr 3) true false (by decide +kernel))
      (rows hf h9268 (insert (Sum.inr 3) (tile 48 0)) (Sum.inl 2) (Sum.inr 0) true false (by decide +kernel))
      (cols hf h9268 (tile 52 0) (insert (Sum.inr 0) (tile 48 0)) (Sum.inl 2) (Sum.inr 0) (by decide +kernel))
      (cols hf h9268 (tile 52 0) (insert (Sum.inr 3) (tile 48 0)) (Sum.inl 2) (Sum.inr 3) (by decide +kernel))
      (z48_1024_8192 hf hc))
    (pairhit (rows hf h6196 (tile 52 0) (Sum.inr 1) (Sum.inr 2) false false (by decide +kernel))
      (rows hf h6196 (insert (Sum.inr 1) (tile 48 0)) (Sum.inl 2) (Sum.inr 2) true false (by decide +kernel))
      (rows hf h6196 (insert (Sum.inr 2) (tile 48 0)) (Sum.inl 2) (Sum.inr 1) true false (by decide +kernel))
      (cols hf h6196 (tile 52 0) (insert (Sum.inr 1) (tile 48 0)) (Sum.inl 2) (Sum.inr 1) (by decide +kernel))
      (cols hf h6196 (tile 52 0) (insert (Sum.inr 2) (tile 48 0)) (Sum.inl 2) (Sum.inr 2) (by decide +kernel))
      (z48_2048_4096 hf hc))
    (z48_1024_2048 hf hc) (z48_1024_4096 hf hc) (z48_2048_8192 hf hc) (z48_4096_8192 hf hc)

lemma pin112_64 : f (tile 112 0) (Sum.inl 6) = false :=
  inside
    (pairhit (rows hf h9328 (tile 112 0) (Sum.inr 0) (Sum.inr 3) false false (by decide +kernel))
      (rows hf h9328 (insert (Sum.inr 0) (tile 48 0)) (Sum.inl 6) (Sum.inr 3) false false (by decide +kernel))
      (rows hf h9328 (insert (Sum.inr 3) (tile 48 0)) (Sum.inl 6) (Sum.inr 0) false false (by decide +kernel))
      (cols hf h9328 (tile 112 0) (insert (Sum.inr 0) (tile 48 0)) (Sum.inl 6) (Sum.inr 0) (by decide +kernel))
      (cols hf h9328 (tile 112 0) (insert (Sum.inr 3) (tile 48 0)) (Sum.inl 6) (Sum.inr 3) (by decide +kernel))
      (z48_1024_8192 hf hc))
    (pairhit (rows hf h6256 (tile 112 0) (Sum.inr 1) (Sum.inr 2) false false (by decide +kernel))
      (rows hf h6256 (insert (Sum.inr 1) (tile 48 0)) (Sum.inl 6) (Sum.inr 2) false false (by decide +kernel))
      (rows hf h6256 (insert (Sum.inr 2) (tile 48 0)) (Sum.inl 6) (Sum.inr 1) false false (by decide +kernel))
      (cols hf h6256 (tile 112 0) (insert (Sum.inr 1) (tile 48 0)) (Sum.inl 6) (Sum.inr 1) (by decide +kernel))
      (cols hf h6256 (tile 112 0) (insert (Sum.inr 2) (tile 48 0)) (Sum.inl 6) (Sum.inr 2) (by decide +kernel))
      (z48_2048_4096 hf hc))
    (z48_1024_2048 hf hc) (z48_1024_4096 hf hc) (z48_2048_8192 hf hc) (z48_4096_8192 hf hc)

lemma z96_1024_8192 : ZeroPair f (tile 96 0) (Sum.inr 0) (Sum.inr 3) :=
  ⟨zero hf hc h271456 (insert (Sum.inr 0) (tile 96 0)) (Sum.inr 3) (by decide +kernel),
   zero hf hc h271456 (insert (Sum.inr 3) (tile 96 0)) (Sum.inr 0) (by decide +kernel),
   (cols hf h271456 (insert (Sum.inr 0) (tile 96 0)) (insert (Sum.inr 3) (tile 96 0)) (Sum.inr 0) (Sum.inr 3) (by decide +kernel))⟩

lemma z96_1024_2048 : ZeroPair f (tile 96 0) (Sum.inr 0) (Sum.inr 1) :=
  ⟨zero hf hc h265312 (insert (Sum.inr 0) (tile 96 0)) (Sum.inr 1) (by decide +kernel),
   zero hf hc h265312 (insert (Sum.inr 1) (tile 96 0)) (Sum.inr 0) (by decide +kernel),
   (cols hf h265312 (insert (Sum.inr 0) (tile 96 0)) (insert (Sum.inr 1) (tile 96 0)) (Sum.inr 0) (Sum.inr 1) (by decide +kernel))⟩

lemma z96_1024_4096 : ZeroPair f (tile 96 0) (Sum.inr 0) (Sum.inr 2) :=
  ⟨zero hf hc h267360 (insert (Sum.inr 0) (tile 96 0)) (Sum.inr 2) (by decide +kernel),
   zero hf hc h267360 (insert (Sum.inr 2) (tile 96 0)) (Sum.inr 0) (by decide +kernel),
   (cols hf h267360 (insert (Sum.inr 0) (tile 96 0)) (insert (Sum.inr 2) (tile 96 0)) (Sum.inr 0) (Sum.inr 2) (by decide +kernel))⟩

lemma z96_2048_8192 : ZeroPair f (tile 96 0) (Sum.inr 3) (Sum.inr 1) :=
  ⟨zero hf hc h272480 (insert (Sum.inr 3) (tile 96 0)) (Sum.inr 1) (by decide +kernel),
   zero hf hc h272480 (insert (Sum.inr 1) (tile 96 0)) (Sum.inr 3) (by decide +kernel),
   (cols hf h272480 (insert (Sum.inr 3) (tile 96 0)) (insert (Sum.inr 1) (tile 96 0)) (Sum.inr 3) (Sum.inr 1) (by decide +kernel))⟩

lemma z96_4096_8192 : ZeroPair f (tile 96 0) (Sum.inr 3) (Sum.inr 2) :=
  ⟨zero hf hc h274528 (insert (Sum.inr 3) (tile 96 0)) (Sum.inr 2) (by decide +kernel),
   zero hf hc h274528 (insert (Sum.inr 2) (tile 96 0)) (Sum.inr 3) (by decide +kernel),
   (cols hf h274528 (insert (Sum.inr 3) (tile 96 0)) (insert (Sum.inr 2) (tile 96 0)) (Sum.inr 3) (Sum.inr 2) (by decide +kernel))⟩

lemma z96_2048_4096 : ZeroPair f (tile 96 0) (Sum.inr 1) (Sum.inr 2) :=
  ⟨zero hf hc h268384 (insert (Sum.inr 1) (tile 96 0)) (Sum.inr 2) (by decide +kernel),
   zero hf hc h268384 (insert (Sum.inr 2) (tile 96 0)) (Sum.inr 1) (by decide +kernel),
   (cols hf h268384 (insert (Sum.inr 1) (tile 96 0)) (insert (Sum.inr 2) (tile 96 0)) (Sum.inr 1) (Sum.inr 2) (by decide +kernel))⟩

lemma pin97_1 : f (tile 97 0) (Sum.inl 0) = true :=
  inside
    (pairhit (rows hf h9313 (tile 97 0) (Sum.inr 0) (Sum.inr 3) false false (by decide +kernel))
      (rows hf h9313 (insert (Sum.inr 0) (tile 96 0)) (Sum.inl 0) (Sum.inr 3) true false (by decide +kernel))
      (rows hf h9313 (insert (Sum.inr 3) (tile 96 0)) (Sum.inl 0) (Sum.inr 0) true false (by decide +kernel))
      (cols hf h9313 (tile 97 0) (insert (Sum.inr 0) (tile 96 0)) (Sum.inl 0) (Sum.inr 0) (by decide +kernel))
      (cols hf h9313 (tile 97 0) (insert (Sum.inr 3) (tile 96 0)) (Sum.inl 0) (Sum.inr 3) (by decide +kernel))
      (z96_1024_8192 hf hc))
    (pairhit (rows hf h6241 (tile 97 0) (Sum.inr 1) (Sum.inr 2) false false (by decide +kernel))
      (rows hf h6241 (insert (Sum.inr 1) (tile 96 0)) (Sum.inl 0) (Sum.inr 2) true false (by decide +kernel))
      (rows hf h6241 (insert (Sum.inr 2) (tile 96 0)) (Sum.inl 0) (Sum.inr 1) true false (by decide +kernel))
      (cols hf h6241 (tile 97 0) (insert (Sum.inr 1) (tile 96 0)) (Sum.inl 0) (Sum.inr 1) (by decide +kernel))
      (cols hf h6241 (tile 97 0) (insert (Sum.inr 2) (tile 96 0)) (Sum.inl 0) (Sum.inr 2) (by decide +kernel))
      (z96_2048_4096 hf hc))
    (z96_1024_2048 hf hc) (z96_1024_4096 hf hc) (z96_2048_8192 hf hc) (z96_4096_8192 hf hc)

lemma pin112_16 : f (tile 112 0) (Sum.inl 4) = false :=
  inside
    (pairhit (rows hf h9328 (tile 112 0) (Sum.inr 0) (Sum.inr 3) false false (by decide +kernel))
      (rows hf h9328 (insert (Sum.inr 0) (tile 96 0)) (Sum.inl 4) (Sum.inr 3) false false (by decide +kernel))
      (rows hf h9328 (insert (Sum.inr 3) (tile 96 0)) (Sum.inl 4) (Sum.inr 0) false false (by decide +kernel))
      (cols hf h9328 (tile 112 0) (insert (Sum.inr 0) (tile 96 0)) (Sum.inl 4) (Sum.inr 0) (by decide +kernel))
      (cols hf h9328 (tile 112 0) (insert (Sum.inr 3) (tile 96 0)) (Sum.inl 4) (Sum.inr 3) (by decide +kernel))
      (z96_1024_8192 hf hc))
    (pairhit (rows hf h6256 (tile 112 0) (Sum.inr 1) (Sum.inr 2) false false (by decide +kernel))
      (rows hf h6256 (insert (Sum.inr 1) (tile 96 0)) (Sum.inl 4) (Sum.inr 2) false false (by decide +kernel))
      (rows hf h6256 (insert (Sum.inr 2) (tile 96 0)) (Sum.inl 4) (Sum.inr 1) false false (by decide +kernel))
      (cols hf h6256 (tile 112 0) (insert (Sum.inr 1) (tile 96 0)) (Sum.inl 4) (Sum.inr 1) (by decide +kernel))
      (cols hf h6256 (tile 112 0) (insert (Sum.inr 2) (tile 96 0)) (Sum.inl 4) (Sum.inr 2) (by decide +kernel))
      (z96_2048_4096 hf hc))
    (z96_1024_2048 hf hc) (z96_1024_4096 hf hc) (z96_2048_8192 hf hc) (z96_4096_8192 hf hc)

lemma z132_1024_8192 : ZeroPair f (tile 132 0) (Sum.inr 0) (Sum.inr 3) :=
  ⟨zero hf hc h271492 (insert (Sum.inr 0) (tile 132 0)) (Sum.inr 3) (by decide +kernel),
   zero hf hc h271492 (insert (Sum.inr 3) (tile 132 0)) (Sum.inr 0) (by decide +kernel),
   (cols hf h271492 (insert (Sum.inr 0) (tile 132 0)) (insert (Sum.inr 3) (tile 132 0)) (Sum.inr 0) (Sum.inr 3) (by decide +kernel))⟩

lemma z132_1024_2048 : ZeroPair f (tile 132 0) (Sum.inr 0) (Sum.inr 1) :=
  ⟨zero hf hc h265348 (insert (Sum.inr 0) (tile 132 0)) (Sum.inr 1) (by decide +kernel),
   zero hf hc h265348 (insert (Sum.inr 1) (tile 132 0)) (Sum.inr 0) (by decide +kernel),
   (cols hf h265348 (insert (Sum.inr 0) (tile 132 0)) (insert (Sum.inr 1) (tile 132 0)) (Sum.inr 0) (Sum.inr 1) (by decide +kernel))⟩

lemma z132_1024_4096 : ZeroPair f (tile 132 0) (Sum.inr 0) (Sum.inr 2) :=
  ⟨zero hf hc h267396 (insert (Sum.inr 0) (tile 132 0)) (Sum.inr 2) (by decide +kernel),
   zero hf hc h267396 (insert (Sum.inr 2) (tile 132 0)) (Sum.inr 0) (by decide +kernel),
   (cols hf h267396 (insert (Sum.inr 0) (tile 132 0)) (insert (Sum.inr 2) (tile 132 0)) (Sum.inr 0) (Sum.inr 2) (by decide +kernel))⟩

lemma z132_2048_8192 : ZeroPair f (tile 132 0) (Sum.inr 3) (Sum.inr 1) :=
  ⟨zero hf hc h272516 (insert (Sum.inr 3) (tile 132 0)) (Sum.inr 1) (by decide +kernel),
   zero hf hc h272516 (insert (Sum.inr 1) (tile 132 0)) (Sum.inr 3) (by decide +kernel),
   (cols hf h272516 (insert (Sum.inr 3) (tile 132 0)) (insert (Sum.inr 1) (tile 132 0)) (Sum.inr 3) (Sum.inr 1) (by decide +kernel))⟩

lemma z132_4096_8192 : ZeroPair f (tile 132 0) (Sum.inr 3) (Sum.inr 2) :=
  ⟨zero hf hc h274564 (insert (Sum.inr 3) (tile 132 0)) (Sum.inr 2) (by decide +kernel),
   zero hf hc h274564 (insert (Sum.inr 2) (tile 132 0)) (Sum.inr 3) (by decide +kernel),
   (cols hf h274564 (insert (Sum.inr 3) (tile 132 0)) (insert (Sum.inr 2) (tile 132 0)) (Sum.inr 3) (Sum.inr 2) (by decide +kernel))⟩

lemma z132_2048_4096 : ZeroPair f (tile 132 0) (Sum.inr 1) (Sum.inr 2) :=
  ⟨zero hf hc h268420 (insert (Sum.inr 1) (tile 132 0)) (Sum.inr 2) (by decide +kernel),
   zero hf hc h268420 (insert (Sum.inr 2) (tile 132 0)) (Sum.inr 1) (by decide +kernel),
   (cols hf h268420 (insert (Sum.inr 1) (tile 132 0)) (insert (Sum.inr 2) (tile 132 0)) (Sum.inr 1) (Sum.inr 2) (by decide +kernel))⟩

lemma pin133_1 : f (tile 133 0) (Sum.inl 0) = true :=
  inside
    (pairhit (rows hf h9349 (tile 133 0) (Sum.inr 0) (Sum.inr 3) false false (by decide +kernel))
      (rows hf h9349 (insert (Sum.inr 0) (tile 132 0)) (Sum.inl 0) (Sum.inr 3) true false (by decide +kernel))
      (rows hf h9349 (insert (Sum.inr 3) (tile 132 0)) (Sum.inl 0) (Sum.inr 0) true false (by decide +kernel))
      (cols hf h9349 (tile 133 0) (insert (Sum.inr 0) (tile 132 0)) (Sum.inl 0) (Sum.inr 0) (by decide +kernel))
      (cols hf h9349 (tile 133 0) (insert (Sum.inr 3) (tile 132 0)) (Sum.inl 0) (Sum.inr 3) (by decide +kernel))
      (z132_1024_8192 hf hc))
    (pairhit (rows hf h6277 (tile 133 0) (Sum.inr 1) (Sum.inr 2) false false (by decide +kernel))
      (rows hf h6277 (insert (Sum.inr 1) (tile 132 0)) (Sum.inl 0) (Sum.inr 2) true false (by decide +kernel))
      (rows hf h6277 (insert (Sum.inr 2) (tile 132 0)) (Sum.inl 0) (Sum.inr 1) true false (by decide +kernel))
      (cols hf h6277 (tile 133 0) (insert (Sum.inr 1) (tile 132 0)) (Sum.inl 0) (Sum.inr 1) (by decide +kernel))
      (cols hf h6277 (tile 133 0) (insert (Sum.inr 2) (tile 132 0)) (Sum.inl 0) (Sum.inr 2) (by decide +kernel))
      (z132_2048_4096 hf hc))
    (z132_1024_2048 hf hc) (z132_1024_4096 hf hc) (z132_2048_8192 hf hc) (z132_4096_8192 hf hc)

lemma pin388_256 : f (tile 388 0) (Sum.inl 8) = true :=
  inside
    (pairhit (rows hf h9604 (tile 388 0) (Sum.inr 0) (Sum.inr 3) false false (by decide +kernel))
      (rows hf h9604 (insert (Sum.inr 0) (tile 132 0)) (Sum.inl 8) (Sum.inr 3) true false (by decide +kernel))
      (rows hf h9604 (insert (Sum.inr 3) (tile 132 0)) (Sum.inl 8) (Sum.inr 0) true false (by decide +kernel))
      (cols hf h9604 (tile 388 0) (insert (Sum.inr 0) (tile 132 0)) (Sum.inl 8) (Sum.inr 0) (by decide +kernel))
      (cols hf h9604 (tile 388 0) (insert (Sum.inr 3) (tile 132 0)) (Sum.inl 8) (Sum.inr 3) (by decide +kernel))
      (z132_1024_8192 hf hc))
    (pairhit (rows hf h6532 (tile 388 0) (Sum.inr 1) (Sum.inr 2) false false (by decide +kernel))
      (rows hf h6532 (insert (Sum.inr 1) (tile 132 0)) (Sum.inl 8) (Sum.inr 2) true false (by decide +kernel))
      (rows hf h6532 (insert (Sum.inr 2) (tile 132 0)) (Sum.inl 8) (Sum.inr 1) true false (by decide +kernel))
      (cols hf h6532 (tile 388 0) (insert (Sum.inr 1) (tile 132 0)) (Sum.inl 8) (Sum.inr 1) (by decide +kernel))
      (cols hf h6532 (tile 388 0) (insert (Sum.inr 2) (tile 132 0)) (Sum.inl 8) (Sum.inr 2) (by decide +kernel))
      (z132_2048_4096 hf hc))
    (z132_1024_2048 hf hc) (z132_1024_4096 hf hc) (z132_2048_8192 hf hc) (z132_4096_8192 hf hc)

lemma z258_16384_131072 : ZeroPair f (tile 258 0) (Sum.inr 4) (Sum.inr 7) :=
  ⟨zero hf hc h409858 (insert (Sum.inr 4) (tile 258 0)) (Sum.inr 7) (by decide +kernel),
   zero hf hc h409858 (insert (Sum.inr 7) (tile 258 0)) (Sum.inr 4) (by decide +kernel),
   (cols hf h409858 (insert (Sum.inr 4) (tile 258 0)) (insert (Sum.inr 7) (tile 258 0)) (Sum.inr 4) (Sum.inr 7) (by decide +kernel))⟩

lemma z258_16384_32768 : ZeroPair f (tile 258 0) (Sum.inr 4) (Sum.inr 5) :=
  ⟨zero hf hc h311554 (insert (Sum.inr 4) (tile 258 0)) (Sum.inr 5) (by decide +kernel),
   zero hf hc h311554 (insert (Sum.inr 5) (tile 258 0)) (Sum.inr 4) (by decide +kernel),
   (cols hf h311554 (insert (Sum.inr 4) (tile 258 0)) (insert (Sum.inr 5) (tile 258 0)) (Sum.inr 4) (Sum.inr 5) (by decide +kernel))⟩

lemma z258_16384_65536 : ZeroPair f (tile 258 0) (Sum.inr 4) (Sum.inr 6) :=
  ⟨zero hf hc h344322 (insert (Sum.inr 4) (tile 258 0)) (Sum.inr 6) (by decide +kernel),
   zero hf hc h344322 (insert (Sum.inr 6) (tile 258 0)) (Sum.inr 4) (by decide +kernel),
   (cols hf h344322 (insert (Sum.inr 4) (tile 258 0)) (insert (Sum.inr 6) (tile 258 0)) (Sum.inr 4) (Sum.inr 6) (by decide +kernel))⟩

lemma z258_32768_131072 : ZeroPair f (tile 258 0) (Sum.inr 7) (Sum.inr 5) :=
  ⟨zero hf hc h426242 (insert (Sum.inr 7) (tile 258 0)) (Sum.inr 5) (by decide +kernel),
   zero hf hc h426242 (insert (Sum.inr 5) (tile 258 0)) (Sum.inr 7) (by decide +kernel),
   (cols hf h426242 (insert (Sum.inr 7) (tile 258 0)) (insert (Sum.inr 5) (tile 258 0)) (Sum.inr 7) (Sum.inr 5) (by decide +kernel))⟩

lemma z258_65536_131072 : ZeroPair f (tile 258 0) (Sum.inr 7) (Sum.inr 6) :=
  ⟨zero hf hc h459010 (insert (Sum.inr 7) (tile 258 0)) (Sum.inr 6) (by decide +kernel),
   zero hf hc h459010 (insert (Sum.inr 6) (tile 258 0)) (Sum.inr 7) (by decide +kernel),
   (cols hf h459010 (insert (Sum.inr 7) (tile 258 0)) (insert (Sum.inr 6) (tile 258 0)) (Sum.inr 7) (Sum.inr 6) (by decide +kernel))⟩

lemma z258_32768_65536 : ZeroPair f (tile 258 0) (Sum.inr 5) (Sum.inr 6) :=
  ⟨zero hf hc h360706 (insert (Sum.inr 5) (tile 258 0)) (Sum.inr 6) (by decide +kernel),
   zero hf hc h360706 (insert (Sum.inr 6) (tile 258 0)) (Sum.inr 5) (by decide +kernel),
   (cols hf h360706 (insert (Sum.inr 5) (tile 258 0)) (insert (Sum.inr 6) (tile 258 0)) (Sum.inr 5) (Sum.inr 6) (by decide +kernel))⟩

lemma pin266_8 : f (tile 266 0) (Sum.inl 3) = false :=
  inside
    (pairhit (rows hf h147722 (tile 266 0) (Sum.inr 4) (Sum.inr 7) false false (by decide +kernel))
      (rows hf h147722 (insert (Sum.inr 4) (tile 258 0)) (Sum.inl 3) (Sum.inr 7) false false (by decide +kernel))
      (rows hf h147722 (insert (Sum.inr 7) (tile 258 0)) (Sum.inl 3) (Sum.inr 4) false false (by decide +kernel))
      (cols hf h147722 (tile 266 0) (insert (Sum.inr 4) (tile 258 0)) (Sum.inl 3) (Sum.inr 4) (by decide +kernel))
      (cols hf h147722 (tile 266 0) (insert (Sum.inr 7) (tile 258 0)) (Sum.inl 3) (Sum.inr 7) (by decide +kernel))
      (z258_16384_131072 hf hc))
    (pairhit (rows hf h98570 (tile 266 0) (Sum.inr 5) (Sum.inr 6) false false (by decide +kernel))
      (rows hf h98570 (insert (Sum.inr 5) (tile 258 0)) (Sum.inl 3) (Sum.inr 6) false false (by decide +kernel))
      (rows hf h98570 (insert (Sum.inr 6) (tile 258 0)) (Sum.inl 3) (Sum.inr 5) false false (by decide +kernel))
      (cols hf h98570 (tile 266 0) (insert (Sum.inr 5) (tile 258 0)) (Sum.inl 3) (Sum.inr 5) (by decide +kernel))
      (cols hf h98570 (tile 266 0) (insert (Sum.inr 6) (tile 258 0)) (Sum.inl 3) (Sum.inr 6) (by decide +kernel))
      (z258_32768_65536 hf hc))
    (z258_16384_32768 hf hc) (z258_16384_65536 hf hc) (z258_32768_131072 hf hc) (z258_65536_131072 hf hc)

lemma pin770_512 : f (tile 770 0) (Sum.inl 9) = false :=
  inside
    (pairhit (rows hf h148226 (tile 770 0) (Sum.inr 4) (Sum.inr 7) false false (by decide +kernel))
      (rows hf h148226 (insert (Sum.inr 4) (tile 258 0)) (Sum.inl 9) (Sum.inr 7) false false (by decide +kernel))
      (rows hf h148226 (insert (Sum.inr 7) (tile 258 0)) (Sum.inl 9) (Sum.inr 4) false false (by decide +kernel))
      (cols hf h148226 (tile 770 0) (insert (Sum.inr 4) (tile 258 0)) (Sum.inl 9) (Sum.inr 4) (by decide +kernel))
      (cols hf h148226 (tile 770 0) (insert (Sum.inr 7) (tile 258 0)) (Sum.inl 9) (Sum.inr 7) (by decide +kernel))
      (z258_16384_131072 hf hc))
    (pairhit (rows hf h99074 (tile 770 0) (Sum.inr 5) (Sum.inr 6) false false (by decide +kernel))
      (rows hf h99074 (insert (Sum.inr 5) (tile 258 0)) (Sum.inl 9) (Sum.inr 6) false false (by decide +kernel))
      (rows hf h99074 (insert (Sum.inr 6) (tile 258 0)) (Sum.inl 9) (Sum.inr 5) false false (by decide +kernel))
      (cols hf h99074 (tile 770 0) (insert (Sum.inr 5) (tile 258 0)) (Sum.inl 9) (Sum.inr 5) (by decide +kernel))
      (cols hf h99074 (tile 770 0) (insert (Sum.inr 6) (tile 258 0)) (Sum.inl 9) (Sum.inr 6) (by decide +kernel))
      (z258_32768_65536 hf hc))
    (z258_16384_32768 hf hc) (z258_16384_65536 hf hc) (z258_32768_131072 hf hc) (z258_65536_131072 hf hc)

lemma z384_16384_131072 : ZeroPair f (tile 384 0) (Sum.inr 4) (Sum.inr 7) :=
  ⟨zero hf hc h409984 (insert (Sum.inr 4) (tile 384 0)) (Sum.inr 7) (by decide +kernel),
   zero hf hc h409984 (insert (Sum.inr 7) (tile 384 0)) (Sum.inr 4) (by decide +kernel),
   (cols hf h409984 (insert (Sum.inr 4) (tile 384 0)) (insert (Sum.inr 7) (tile 384 0)) (Sum.inr 4) (Sum.inr 7) (by decide +kernel))⟩

lemma z384_16384_32768 : ZeroPair f (tile 384 0) (Sum.inr 4) (Sum.inr 5) :=
  ⟨zero hf hc h311680 (insert (Sum.inr 4) (tile 384 0)) (Sum.inr 5) (by decide +kernel),
   zero hf hc h311680 (insert (Sum.inr 5) (tile 384 0)) (Sum.inr 4) (by decide +kernel),
   (cols hf h311680 (insert (Sum.inr 4) (tile 384 0)) (insert (Sum.inr 5) (tile 384 0)) (Sum.inr 4) (Sum.inr 5) (by decide +kernel))⟩

lemma z384_16384_65536 : ZeroPair f (tile 384 0) (Sum.inr 4) (Sum.inr 6) :=
  ⟨zero hf hc h344448 (insert (Sum.inr 4) (tile 384 0)) (Sum.inr 6) (by decide +kernel),
   zero hf hc h344448 (insert (Sum.inr 6) (tile 384 0)) (Sum.inr 4) (by decide +kernel),
   (cols hf h344448 (insert (Sum.inr 4) (tile 384 0)) (insert (Sum.inr 6) (tile 384 0)) (Sum.inr 4) (Sum.inr 6) (by decide +kernel))⟩

lemma z384_32768_131072 : ZeroPair f (tile 384 0) (Sum.inr 7) (Sum.inr 5) :=
  ⟨zero hf hc h426368 (insert (Sum.inr 7) (tile 384 0)) (Sum.inr 5) (by decide +kernel),
   zero hf hc h426368 (insert (Sum.inr 5) (tile 384 0)) (Sum.inr 7) (by decide +kernel),
   (cols hf h426368 (insert (Sum.inr 7) (tile 384 0)) (insert (Sum.inr 5) (tile 384 0)) (Sum.inr 7) (Sum.inr 5) (by decide +kernel))⟩

lemma z384_65536_131072 : ZeroPair f (tile 384 0) (Sum.inr 7) (Sum.inr 6) :=
  ⟨zero hf hc h459136 (insert (Sum.inr 7) (tile 384 0)) (Sum.inr 6) (by decide +kernel),
   zero hf hc h459136 (insert (Sum.inr 6) (tile 384 0)) (Sum.inr 7) (by decide +kernel),
   (cols hf h459136 (insert (Sum.inr 7) (tile 384 0)) (insert (Sum.inr 6) (tile 384 0)) (Sum.inr 7) (Sum.inr 6) (by decide +kernel))⟩

lemma z384_32768_65536 : ZeroPair f (tile 384 0) (Sum.inr 5) (Sum.inr 6) :=
  ⟨zero hf hc h360832 (insert (Sum.inr 5) (tile 384 0)) (Sum.inr 6) (by decide +kernel),
   zero hf hc h360832 (insert (Sum.inr 6) (tile 384 0)) (Sum.inr 5) (by decide +kernel),
   (cols hf h360832 (insert (Sum.inr 5) (tile 384 0)) (insert (Sum.inr 6) (tile 384 0)) (Sum.inr 5) (Sum.inr 6) (by decide +kernel))⟩

lemma pin388_4 : f (tile 388 0) (Sum.inl 2) = true :=
  inside
    (pairhit (rows hf h147844 (tile 388 0) (Sum.inr 4) (Sum.inr 7) false false (by decide +kernel))
      (rows hf h147844 (insert (Sum.inr 4) (tile 384 0)) (Sum.inl 2) (Sum.inr 7) true false (by decide +kernel))
      (rows hf h147844 (insert (Sum.inr 7) (tile 384 0)) (Sum.inl 2) (Sum.inr 4) true false (by decide +kernel))
      (cols hf h147844 (tile 388 0) (insert (Sum.inr 4) (tile 384 0)) (Sum.inl 2) (Sum.inr 4) (by decide +kernel))
      (cols hf h147844 (tile 388 0) (insert (Sum.inr 7) (tile 384 0)) (Sum.inl 2) (Sum.inr 7) (by decide +kernel))
      (z384_16384_131072 hf hc))
    (pairhit (rows hf h98692 (tile 388 0) (Sum.inr 5) (Sum.inr 6) false false (by decide +kernel))
      (rows hf h98692 (insert (Sum.inr 5) (tile 384 0)) (Sum.inl 2) (Sum.inr 6) true false (by decide +kernel))
      (rows hf h98692 (insert (Sum.inr 6) (tile 384 0)) (Sum.inl 2) (Sum.inr 5) true false (by decide +kernel))
      (cols hf h98692 (tile 388 0) (insert (Sum.inr 5) (tile 384 0)) (Sum.inl 2) (Sum.inr 5) (by decide +kernel))
      (cols hf h98692 (tile 388 0) (insert (Sum.inr 6) (tile 384 0)) (Sum.inl 2) (Sum.inr 6) (by decide +kernel))
      (z384_32768_65536 hf hc))
    (z384_16384_32768 hf hc) (z384_16384_65536 hf hc) (z384_32768_131072 hf hc) (z384_65536_131072 hf hc)

lemma pin896_512 : f (tile 896 0) (Sum.inl 9) = false :=
  inside
    (pairhit (rows hf h148352 (tile 896 0) (Sum.inr 4) (Sum.inr 7) false false (by decide +kernel))
      (rows hf h148352 (insert (Sum.inr 4) (tile 384 0)) (Sum.inl 9) (Sum.inr 7) false false (by decide +kernel))
      (rows hf h148352 (insert (Sum.inr 7) (tile 384 0)) (Sum.inl 9) (Sum.inr 4) false false (by decide +kernel))
      (cols hf h148352 (tile 896 0) (insert (Sum.inr 4) (tile 384 0)) (Sum.inl 9) (Sum.inr 4) (by decide +kernel))
      (cols hf h148352 (tile 896 0) (insert (Sum.inr 7) (tile 384 0)) (Sum.inl 9) (Sum.inr 7) (by decide +kernel))
      (z384_16384_131072 hf hc))
    (pairhit (rows hf h99200 (tile 896 0) (Sum.inr 5) (Sum.inr 6) false false (by decide +kernel))
      (rows hf h99200 (insert (Sum.inr 5) (tile 384 0)) (Sum.inl 9) (Sum.inr 6) false false (by decide +kernel))
      (rows hf h99200 (insert (Sum.inr 6) (tile 384 0)) (Sum.inl 9) (Sum.inr 5) false false (by decide +kernel))
      (cols hf h99200 (tile 896 0) (insert (Sum.inr 5) (tile 384 0)) (Sum.inl 9) (Sum.inr 5) (by decide +kernel))
      (cols hf h99200 (tile 896 0) (insert (Sum.inr 6) (tile 384 0)) (Sum.inl 9) (Sum.inr 6) (by decide +kernel))
      (z384_32768_65536 hf hc))
    (z384_16384_32768 hf hc) (z384_16384_65536 hf hc) (z384_32768_131072 hf hc) (z384_65536_131072 hf hc)

lemma z768_16384_131072 : ZeroPair f (tile 768 0) (Sum.inr 4) (Sum.inr 7) :=
  ⟨zero hf hc h410368 (insert (Sum.inr 4) (tile 768 0)) (Sum.inr 7) (by decide +kernel),
   zero hf hc h410368 (insert (Sum.inr 7) (tile 768 0)) (Sum.inr 4) (by decide +kernel),
   (cols hf h410368 (insert (Sum.inr 4) (tile 768 0)) (insert (Sum.inr 7) (tile 768 0)) (Sum.inr 4) (Sum.inr 7) (by decide +kernel))⟩

lemma z768_16384_32768 : ZeroPair f (tile 768 0) (Sum.inr 4) (Sum.inr 5) :=
  ⟨zero hf hc h312064 (insert (Sum.inr 4) (tile 768 0)) (Sum.inr 5) (by decide +kernel),
   zero hf hc h312064 (insert (Sum.inr 5) (tile 768 0)) (Sum.inr 4) (by decide +kernel),
   (cols hf h312064 (insert (Sum.inr 4) (tile 768 0)) (insert (Sum.inr 5) (tile 768 0)) (Sum.inr 4) (Sum.inr 5) (by decide +kernel))⟩

lemma z768_16384_65536 : ZeroPair f (tile 768 0) (Sum.inr 4) (Sum.inr 6) :=
  ⟨zero hf hc h344832 (insert (Sum.inr 4) (tile 768 0)) (Sum.inr 6) (by decide +kernel),
   zero hf hc h344832 (insert (Sum.inr 6) (tile 768 0)) (Sum.inr 4) (by decide +kernel),
   (cols hf h344832 (insert (Sum.inr 4) (tile 768 0)) (insert (Sum.inr 6) (tile 768 0)) (Sum.inr 4) (Sum.inr 6) (by decide +kernel))⟩

lemma z768_32768_131072 : ZeroPair f (tile 768 0) (Sum.inr 7) (Sum.inr 5) :=
  ⟨zero hf hc h426752 (insert (Sum.inr 7) (tile 768 0)) (Sum.inr 5) (by decide +kernel),
   zero hf hc h426752 (insert (Sum.inr 5) (tile 768 0)) (Sum.inr 7) (by decide +kernel),
   (cols hf h426752 (insert (Sum.inr 7) (tile 768 0)) (insert (Sum.inr 5) (tile 768 0)) (Sum.inr 7) (Sum.inr 5) (by decide +kernel))⟩

lemma z768_65536_131072 : ZeroPair f (tile 768 0) (Sum.inr 7) (Sum.inr 6) :=
  ⟨zero hf hc h459520 (insert (Sum.inr 7) (tile 768 0)) (Sum.inr 6) (by decide +kernel),
   zero hf hc h459520 (insert (Sum.inr 6) (tile 768 0)) (Sum.inr 7) (by decide +kernel),
   (cols hf h459520 (insert (Sum.inr 7) (tile 768 0)) (insert (Sum.inr 6) (tile 768 0)) (Sum.inr 7) (Sum.inr 6) (by decide +kernel))⟩

lemma z768_32768_65536 : ZeroPair f (tile 768 0) (Sum.inr 5) (Sum.inr 6) :=
  ⟨zero hf hc h361216 (insert (Sum.inr 5) (tile 768 0)) (Sum.inr 6) (by decide +kernel),
   zero hf hc h361216 (insert (Sum.inr 6) (tile 768 0)) (Sum.inr 5) (by decide +kernel),
   (cols hf h361216 (insert (Sum.inr 5) (tile 768 0)) (insert (Sum.inr 6) (tile 768 0)) (Sum.inr 5) (Sum.inr 6) (by decide +kernel))⟩

lemma pin770_2 : f (tile 770 0) (Sum.inl 1) = true :=
  inside
    (pairhit (rows hf h148226 (tile 770 0) (Sum.inr 4) (Sum.inr 7) false false (by decide +kernel))
      (rows hf h148226 (insert (Sum.inr 4) (tile 768 0)) (Sum.inl 1) (Sum.inr 7) true false (by decide +kernel))
      (rows hf h148226 (insert (Sum.inr 7) (tile 768 0)) (Sum.inl 1) (Sum.inr 4) true false (by decide +kernel))
      (cols hf h148226 (tile 770 0) (insert (Sum.inr 4) (tile 768 0)) (Sum.inl 1) (Sum.inr 4) (by decide +kernel))
      (cols hf h148226 (tile 770 0) (insert (Sum.inr 7) (tile 768 0)) (Sum.inl 1) (Sum.inr 7) (by decide +kernel))
      (z768_16384_131072 hf hc))
    (pairhit (rows hf h99074 (tile 770 0) (Sum.inr 5) (Sum.inr 6) false false (by decide +kernel))
      (rows hf h99074 (insert (Sum.inr 5) (tile 768 0)) (Sum.inl 1) (Sum.inr 6) true false (by decide +kernel))
      (rows hf h99074 (insert (Sum.inr 6) (tile 768 0)) (Sum.inl 1) (Sum.inr 5) true false (by decide +kernel))
      (cols hf h99074 (tile 770 0) (insert (Sum.inr 5) (tile 768 0)) (Sum.inl 1) (Sum.inr 5) (by decide +kernel))
      (cols hf h99074 (tile 770 0) (insert (Sum.inr 6) (tile 768 0)) (Sum.inl 1) (Sum.inr 6) (by decide +kernel))
      (z768_32768_65536 hf hc))
    (z768_16384_32768 hf hc) (z768_16384_65536 hf hc) (z768_32768_131072 hf hc) (z768_65536_131072 hf hc)

lemma pin896_128 : f (tile 896 0) (Sum.inl 7) = false :=
  inside
    (pairhit (rows hf h148352 (tile 896 0) (Sum.inr 4) (Sum.inr 7) false false (by decide +kernel))
      (rows hf h148352 (insert (Sum.inr 4) (tile 768 0)) (Sum.inl 7) (Sum.inr 7) false false (by decide +kernel))
      (rows hf h148352 (insert (Sum.inr 7) (tile 768 0)) (Sum.inl 7) (Sum.inr 4) false false (by decide +kernel))
      (cols hf h148352 (tile 896 0) (insert (Sum.inr 4) (tile 768 0)) (Sum.inl 7) (Sum.inr 4) (by decide +kernel))
      (cols hf h148352 (tile 896 0) (insert (Sum.inr 7) (tile 768 0)) (Sum.inl 7) (Sum.inr 7) (by decide +kernel))
      (z768_16384_131072 hf hc))
    (pairhit (rows hf h99200 (tile 896 0) (Sum.inr 5) (Sum.inr 6) false false (by decide +kernel))
      (rows hf h99200 (insert (Sum.inr 5) (tile 768 0)) (Sum.inl 7) (Sum.inr 6) false false (by decide +kernel))
      (rows hf h99200 (insert (Sum.inr 6) (tile 768 0)) (Sum.inl 7) (Sum.inr 5) false false (by decide +kernel))
      (cols hf h99200 (tile 896 0) (insert (Sum.inr 5) (tile 768 0)) (Sum.inl 7) (Sum.inr 5) (by decide +kernel))
      (cols hf h99200 (tile 896 0) (insert (Sum.inr 6) (tile 768 0)) (Sum.inl 7) (Sum.inr 6) (by decide +kernel))
      (z768_32768_65536 hf hc))
    (z768_16384_32768 hf hc) (z768_16384_65536 hf hc) (z768_32768_131072 hf hc) (z768_65536_131072 hf hc)

lemma impossible : False := by
  cases e0 : f (tile 7 0) (Sum.inl 3) with
  | false =>
    have e1 := row_step (rows hf h143 (tile 7 0) (Sum.inl 3) (Sum.inl 7) false true (by decide +kernel)) e0
    have e2 := col_step (cols hf h143 (tile 7 0) (tile 133 0) (Sum.inl 7) (Sum.inl 1) (by decide +kernel))
      (e1.trans (pin133_128 hf hc).symm) (pin7_2 hf hc)
    have e3 := row_step (rows hf h391 (tile 133 0) (Sum.inl 1) (Sum.inl 8) false false (by decide +kernel)) e2
    have e4 := col_step (cols hf h391 (tile 133 0) (tile 388 0) (Sum.inl 8) (Sum.inl 0) (by decide +kernel))
      (e3.trans (pin388_256 hf hc).symm) (pin133_1 hf hc)
    have e5 := row_step (rows hf h901 (tile 388 0) (Sum.inl 0) (Sum.inl 9) false true (by decide +kernel)) e4
    have e6 := col_step (cols hf h901 (tile 388 0) (tile 896 0) (Sum.inl 9) (Sum.inl 2) (by decide +kernel))
      (e5.trans (pin896_512 hf hc).symm) (pin388_4 hf hc)
    have e7 := row_step (rows hf h902 (tile 896 0) (Sum.inl 2) (Sum.inl 1) false false (by decide +kernel)) e6
    have e8 := col_step (cols hf h902 (tile 896 0) (tile 770 0) (Sum.inl 1) (Sum.inl 7) (by decide +kernel))
      (e7.trans (pin770_2 hf hc).symm) (pin896_128 hf hc)
    have e9 := row_step (rows hf h906 (tile 770 0) (Sum.inl 7) (Sum.inl 3) true true (by decide +kernel)) e8
    have e10 := col_step (cols hf h906 (tile 770 0) (tile 266 0) (Sum.inl 3) (Sum.inl 9) (by decide +kernel))
      (e9.trans (pin266_8 hf hc).symm) (pin770_512 hf hc)
    have e11 := row_step (rows hf h782 (tile 266 0) (Sum.inl 9) (Sum.inl 2) true false (by decide +kernel)) e10
    have e12 := col_step (cols hf h782 (tile 266 0) (tile 14 0) (Sum.inl 2) (Sum.inl 8) (by decide +kernel))
      (e11.trans (pin14_4 hf hc).symm) (pin266_256 hf hc)
    have e13 := row_step (rows hf h271 (tile 14 0) (Sum.inl 8) (Sum.inl 0) false false (by decide +kernel)) e12
    have e14 := col_step (cols hf h271 (tile 14 0) (tile 7 0) (Sum.inl 0) (Sum.inl 3) (by decide +kernel))
      (e13.trans (pin7_1 hf hc).symm) (pin14_8 hf hc)
    rw [e0] at e14
    contradiction
  | true =>
    have e1 := row_step (rows hf h31 (tile 7 0) (Sum.inl 3) (Sum.inl 4) true true (by decide +kernel)) e0
    have e2 := col_step (cols hf h31 (tile 7 0) (tile 22 0) (Sum.inl 4) (Sum.inl 0) (by decide +kernel))
      (e1.trans (pin22_16 hf hc).symm) (pin7_1 hf hc)
    have e3 := row_step (rows hf h55 (tile 22 0) (Sum.inl 0) (Sum.inl 5) false false (by decide +kernel)) e2
    have e4 := col_step (cols hf h55 (tile 22 0) (tile 52 0) (Sum.inl 5) (Sum.inl 1) (by decide +kernel))
      (e3.trans (pin52_32 hf hc).symm) (pin22_2 hf hc)
    have e5 := row_step (rows hf h118 (tile 52 0) (Sum.inl 1) (Sum.inl 6) false true (by decide +kernel)) e4
    have e6 := col_step (cols hf h118 (tile 52 0) (tile 112 0) (Sum.inl 6) (Sum.inl 2) (by decide +kernel))
      (e5.trans (pin112_64 hf hc).symm) (pin52_4 hf hc)
    have e7 := row_step (rows hf h117 (tile 112 0) (Sum.inl 2) (Sum.inl 0) false false (by decide +kernel)) e6
    have e8 := col_step (cols hf h117 (tile 112 0) (tile 97 0) (Sum.inl 0) (Sum.inl 4) (by decide +kernel))
      (e7.trans (pin97_1 hf hc).symm) (pin112_16 hf hc)
    have e9 := row_step (rows hf h121 (tile 97 0) (Sum.inl 4) (Sum.inl 3) true false (by decide +kernel)) e8
    have e10 := col_step (cols hf h121 (tile 97 0) (tile 41 0) (Sum.inl 3) (Sum.inl 6) (by decide +kernel))
      (e9.trans (pin41_8 hf hc).symm) (pin97_64 hf hc)
    have e11 := row_step (rows hf h109 (tile 41 0) (Sum.inl 6) (Sum.inl 2) true false (by decide +kernel)) e10
    have e12 := col_step (cols hf h109 (tile 41 0) (tile 13 0) (Sum.inl 2) (Sum.inl 5) (by decide +kernel))
      (e11.trans (pin13_4 hf hc).symm) (pin41_32 hf hc)
    have e13 := row_step (rows hf h47 (tile 13 0) (Sum.inl 5) (Sum.inl 1) false false (by decide +kernel)) e12
    have e14 := col_step (cols hf h47 (tile 13 0) (tile 7 0) (Sum.inl 1) (Sum.inl 3) (by decide +kernel))
      (e13.trans (pin7_2 hf hc).symm) (pin13_8 hf hc)
    rw [e0] at e14
    contradiction
end
end SuffixMatrix

theorem ample_suffix_copy_conflict (f : Finset SuffixMatrix.K → SuffixMatrix.K → Bool)
    (hf : ∀ Y : Finset SuffixMatrix.K,
      (SuffixMatrix.exampleC.image (fun w => fun i : Y => w i.val)).card =
        (Y.powerset.filter (fun S => S.card ≤ 4)).card →
      ∀ w ∈ SuffixMatrix.exampleC, ∃ S : Finset SuffixMatrix.K,
        S ⊆ Y ∧ S.card ≤ 4 ∧ ∀ i ∈ Y, f S i = w i) :
    ¬ SuffixMatrix.Copy f := by
  exact fun hc => SuffixMatrix.impossible hf hc
