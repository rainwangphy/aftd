import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceForestDecomposition

/-!
# half_bundle_price_track_labels

Topic: fair_division   Node: 0902efef6834

Provenance: helper lemma. Helper in the OP-4146 campaign on sharp conditional half-bundle lotteries, IN-2954.

For every HalfForest decomposition of an exterior leaf and branch which respects a given incidence relation, the tracks preserve exactly the row and good labels with multiplicities and use only legal incidences.
-/

namespace HalfForest
variable {I G : Type}

def contents : Branch I G → Multiset I × Multiset G
  | .leaf i a => ({i},{a})
  | .node i x y T U => (({i},{x,y}) : Multiset I × Multiset G) + contents T + contents U

def linked (ok : I → G → Prop) : G → Branch I G → Prop
  | z, .leaf i a => ok i z ∧ ok i a
  | z, .node i x y T U => ok i z ∧ ok i x ∧ ok i y ∧ linked ok x T ∧ linked ok y U

def items : Track I G → Multiset I × Multiset G
  | .one i a b => ({i},{a,b})
  | .two i j a b c => ({i,j},{a,b,c})
  | .three i j k a b c d => ({i,j,k},{a,b,c,d})

def legal (ok : I → G → Prop) : Track I G → Prop
  | .one i a b => ok i a ∧ ok i b
  | .two i j a b c => ok i a ∧ ok i b ∧ ok j b ∧ ok j c
  | .three i j k a b c d => ok i a ∧ ok i b ∧ ok j b ∧ ok j c ∧ ok k c ∧ ok k d

lemma contents_budget (f : G → ℝ) (T : Branch I G) :
    ((contents T).2.map f).sum = budget f T := by
  induction T with
  | leaf i a => simp [contents,budget]
  | node i x y T U ht hu =>
    simp only [contents,budget,Prod.snd_add,Multiset.map_add,Multiset.sum_add,ht,hu] <;>
      simp [Multiset.insert_eq_cons]

def armItems : Option (Arm I G) → Multiset I × Multiset G
  | none => 0
  | some (.one i a) => ({i},{a})
  | some (.two i j a b) => ({i,j},{a,b})

lemma extend_items (i : I) (x y : G) (A : Arm I G) :
    items (extendArm i x y A) =
      (({i},{x,y}) : Multiset I × Multiset G) + armItems (some A) := by
  cases A <;> apply Prod.ext <;>
    simp only [extendArm,items,armItems,Prod.fst_add,Prod.snd_add,
      Multiset.insert_eq_cons,← Multiset.singleton_add] <;> ac_rfl

lemma close_items (x : G) (A : Arm I G) :
    items (closeArm x A) = ((0,{x}) : Multiset I × Multiset G) + armItems (some A) := by
  cases A <;> apply Prod.ext <;>
    simp only [closeArm,items,armItems,Prod.fst_add,Prod.snd_add,
      zero_add,Multiset.insert_eq_cons,← Multiset.singleton_add] <;> ac_rfl

lemma plan_items {T : Branch I G} {A : Option (Arm I G)} {L : List (Track I G)}
    (h : Plan T A L) : armItems A + (L.map items).sum = contents T := by
  induction h with
  | leaf => simp [armItems,contents]
  | cherry =>
    apply Prod.ext <;>
      simp only [contents,armItems,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        zero_add,add_zero,items,Prod.fst_add,Prod.snd_add,Multiset.insert_eq_cons,
        ← Multiset.singleton_add] <;> ac_rfl
  | @takeLeft i x y _ _ _ _ _ hl hr ihl ihr =>
    rw [contents,← ihl,← ihr]
    simp only [List.map_cons,List.sum_cons,List.map_append,List.sum_append,
      extend_items,armItems,zero_add]
    ac_rfl
  | @takeRight i x y _ _ _ _ _ hl hr ihl ihr =>
    rw [contents,← ihl,← ihr]
    have hxy : ({y,x} : Multiset G) = {x,y} := by
      simp only [Multiset.insert_eq_cons,← Multiset.singleton_add,add_comm]
    simp only [List.map_cons,List.sum_cons,List.map_append,List.sum_append,
      extend_items,hxy,armItems,zero_add]
    ac_rfl
  | @dropLeft i x y _ _ _ _ _ hl hr ihl ihr =>
    rw [contents,← ihl,← ihr]
    apply Prod.ext <;>
      simp only [List.map_cons,List.sum_cons,List.map_append,List.sum_append,
        close_items,armItems,zero_add,Prod.fst_add,Prod.snd_add,
        Multiset.insert_eq_cons,← Multiset.singleton_add] <;> ac_rfl
  | @dropRight i x y _ _ _ _ _ hl hr ihl ihr =>
    rw [contents,← ihl,← ihr]
    apply Prod.ext <;>
      simp only [List.map_cons,List.sum_cons,List.map_append,List.sum_append,
        close_items,armItems,zero_add,Prod.fst_add,Prod.snd_add,
        Multiset.insert_eq_cons,← Multiset.singleton_add] <;> ac_rfl
  | @keepLeftLeaf i j x y a _ _ _ hr ihr =>
    rw [contents,← ihr]
    apply Prod.ext <;>
      simp only [contents,List.map_cons,List.sum_cons,close_items,armItems,zero_add,
        Prod.fst_add,Prod.snd_add,Multiset.insert_eq_cons,← Multiset.singleton_add] <;> ac_rfl
  | @keepRightLeaf i k x y b _ _ _ hl ihl =>
    rw [contents,← ihl]
    apply Prod.ext <;>
      simp only [contents,List.map_cons,List.sum_cons,close_items,armItems,zero_add,
        Prod.fst_add,Prod.snd_add,Multiset.insert_eq_cons,← Multiset.singleton_add] <;> ac_rfl

def armLegal (ok : I → G → Prop) (z : G) : Option (Arm I G) → Prop
  | none => True
  | some A => legal ok (closeArm z A)

lemma legal_extend {ok : I → G → Prop} {i : I} {x y : G} {A : Arm I G}
    (h : armLegal ok x (some A)) (hx : ok i x) (hy : ok i y) :
    legal ok (extendArm i x y A) := by
  cases A with
  | one => exact ⟨h.1,h.2,hx,hy⟩
  | two => exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,hx,hy⟩

lemma plan_legal {T : Branch I G} {A : Option (Arm I G)} {L : List (Track I G)}
    {ok : I → G → Prop} (h : Plan T A L) (z : G) (ht : linked ok z T) :
    armLegal ok z A ∧ ∀ p ∈ L, legal ok p := by
  induction h generalizing z with
  | leaf => exact ⟨⟨ht.2,ht.1⟩,by simp⟩
  | cherry =>
    rcases ht with ⟨_,hx,hy,⟨hjx,hja⟩,⟨hky,hkb⟩⟩
    rw [List.forall_mem_singleton]
    exact ⟨trivial,hja,hjx,hx,hy,hky,hkb⟩
  | @takeLeft i x y _ _ _ _ _ hl hr ihl ihr =>
    rcases ht with ⟨_,hx,hy,hl',hr'⟩
    obtain ⟨ha,hL⟩ := ihl x hl'
    obtain ⟨_,hR⟩ := ihr y hr'
    rw [List.forall_mem_cons,List.forall_mem_append]
    exact ⟨trivial,legal_extend ha hx hy,hL,hR⟩
  | @takeRight i x y _ _ _ _ _ hl hr ihl ihr =>
    rcases ht with ⟨_,hx,hy,hl',hr'⟩
    obtain ⟨_,hL⟩ := ihl x hl'
    obtain ⟨ha,hR⟩ := ihr y hr'
    rw [List.forall_mem_cons,List.forall_mem_append]
    exact ⟨trivial,legal_extend ha hy hx,hL,hR⟩
  | @dropLeft i x y _ _ _ _ _ hl hr ihl ihr =>
    rcases ht with ⟨hz,_,hy,hl',hr'⟩
    obtain ⟨ha,hL⟩ := ihl x hl'
    obtain ⟨_,hR⟩ := ihr y hr'
    rw [List.forall_mem_cons,List.forall_mem_append]
    exact ⟨⟨hy,hz⟩,ha,hL,hR⟩
  | @dropRight i x y _ _ _ _ _ hl hr ihl ihr =>
    rcases ht with ⟨hz,hx,_,hl',hr'⟩
    obtain ⟨_,hL⟩ := ihl x hl'
    obtain ⟨ha,hR⟩ := ihr y hr'
    rw [List.forall_mem_cons,List.forall_mem_append]
    exact ⟨⟨hx,hz⟩,ha,hL,hR⟩
  | @keepLeftLeaf i j x y a _ _ _ hr ihr =>
    rcases ht with ⟨hz,hx,_,⟨hjx,hja⟩,hr'⟩
    obtain ⟨ha,hR⟩ := ihr y hr'
    rw [List.forall_mem_cons]
    exact ⟨⟨hja,hjx,hx,hz⟩,ha,hR⟩
  | @keepRightLeaf i k x y b _ _ _ hl ihl =>
    rcases ht with ⟨hz,_,hy,hl',⟨hky,hkb⟩⟩
    obtain ⟨ha,hL⟩ := ihl x hl'
    rw [List.forall_mem_cons]
    exact ⟨⟨hkb,hky,hy,hz⟩,ha,hL⟩

end HalfForest

open HalfForest

theorem half_bundle_price_track_labels
    {I G : Type} (ok : I → G → Prop) (i : I) (a x : G)
    (T : Branch I G) (L : List (Track I G)) (h : Decomposition i a x T L)
    (ha : ok i a) (hx : ok i x) (ht : linked ok x T) :
    (L.map items).sum = (({i},{a,x}) : Multiset I × Multiset G) + contents T ∧
      ∀ p ∈ L, legal ok p := by
  cases h with
  | separate hs =>
    have he := plan_items hs
    simp only [armItems,zero_add] at he
    rw [List.map_cons,List.sum_cons,items,he,List.forall_mem_cons]
    exact ⟨rfl,⟨ha,hx⟩,(plan_legal hs x ht).2⟩
  | join hj =>
    obtain ⟨hA,hL⟩ := plan_legal hj x ht
    have he := plan_items hj
    have hxa : ({x,a} : Multiset G) = {a,x} := by
      simp only [Multiset.insert_eq_cons,← Multiset.singleton_add,add_comm]
    rw [List.map_cons,List.sum_cons,extend_items,hxa,add_assoc,he,List.forall_mem_cons]
    exact ⟨rfl,legal_extend hA hx ha,hL⟩
