import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.HasTraceNoClashTeaching
import AFTD.Kb.Tcs.StableCompressionTwoSmallDomainMaximum
import AFTD.Kb.Tcs.TraceNoClashTeachingOfStableCompression
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# stable_compression_two_five_chains

Topic: learning   Node: f9d1f6938f86

Provenance: original. Related work: OP-3800, motivated by arXiv:2612.23478 Lemma 39 and Theorem 2, and arXiv:2612.21318 Proposition 2. These give lower bounds via teaching. Related extremal problem in arXiv:2205.02792 Open Problem 2, here with the additional requirement of stability. Divide the domain into five ordered groups of sizes differing by at most one, arranged around a cycle with the larger groups consecutive. A word uses one interval of ones in each group, possibly empty. The sample in each group has six possible shapes. A search for compatible rules on shape tuples gives 30 families of full words, with three types of marked pairs between adjacent groups, two between other groups and one internal type per group. Kernel reduction checks the finite table for compatibility when labels outside the marked examples are deleted. Locate boundary examples by order and count the disjoint families.

For each natural number n ≥ 5 there exists a class H of functions Fin n → Bool whose cardinality is ⌊(11n²−5n)/10⌋, which has both a stable learner of size two and projected no-clash teaching budget two. A stable learner of size k predicts a total binary function extending each realizable labeled sample S. Some subset of at most k labeled examples in S preserves the entire prediction under every deletion of the other examples. Predictions may lie outside the class. Projected no-clash teaching with budget p requires, for every coordinate subset separately, an assignment of at most p coordinates to each distinct projected word so that two words disagree on the union of their assignments.
-/

open Finset
namespace FiveChains
open scoped Classical
noncomputable section

inductive Mode where
| Z | O | U | D | P | Pulse
deriving DecidableEq
open Mode
variable {X : Type} [LinearOrder X]
abbrev Sample (X : Type) := Finset (X × Bool)
abbrev Seg (X : Type) [LinearOrder X] := {v : X × X // v.1 < v.2}
abbrev Key (X : Type) [LinearOrder X] : Mode → Type
  | Z | O => Unit
  | U | D | P => X
  | Pulse => Seg X

def cost : Mode → ℕ
  | Z | O => 0
  | U | D | P => 1
  | Pulse => 2

def pred (X : Type) [LinearOrder X] : (m : Mode) → Key X m → X → Bool
  | Z, _ => fun _ => false
  | O, _ => fun _ => true
  | U, a => fun x => decide (a ≤ x)
  | D, a => fun x => decide (x < a)
  | P, a => fun x => decide (x ≤ a)
  | Pulse, v => fun x => decide (v.val.1 < x ∧ x ≤ v.val.2)

def mark (X : Type) [LinearOrder X] : (m : Mode) → Key X m → Sample X
  | Z, _ | O, _ => ∅
  | U, a | P, a => {(a,true)}
  | D, a => {(a,false)}
  | Pulse, v => {(v.val.1,false),(v.val.2,true)}

def agrees (S : Sample X) (f : X → Bool) := ∀ e∈S,f e.1=e.2
def located (S : Sample X) (m : Mode) (k : Key X m) :=
  mark X m k ⊆ S ∧ agrees S (pred X m k)

lemma num (m : Mode) (k : Key X m) : (mark X m k).card ≤ cost m := by
  cases m <;> simp [mark,cost]

lemma anchors (m : Mode) (k : Key X m) : agrees (mark X m k) (pred X m k) := by
  cases m <;> simp [agrees,mark,pred]
  exact k.property

lemma unique_key {S : Sample X} {m : Mode} {k l : Key X m}
    (v : located S m k) (w : located S m l) : k=l := by
  have a : agrees (mark X m k) (pred X m l) := fun e b => w.2 e (v.1 b)
  have b : agrees (mark X m l) (pred X m k) := fun e d => v.2 e (w.1 d)
  cases m
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _
  · simp [agrees,mark,pred] at a b
    exact le_antisymm b a
  · simp [agrees,mark,pred] at a b
    exact le_antisymm b a
  · simp [agrees,mark,pred] at a b
    exact le_antisymm a b
  change Seg X at k l
  have u : (l.val.1 < k.val.1 → l.val.2 < k.val.1) ∧
      l.val.1 < k.val.2 ∧ k.val.2 ≤ l.val.2 := by simpa [agrees,mark,pred] using a
  have t : (k.val.1 < l.val.1 → k.val.2 < l.val.1) ∧
      k.val.1 < l.val.2 ∧ l.val.2 ≤ k.val.2 := by simpa [agrees,mark,pred] using b
  have le : k.val.1≤l.val.1 := not_lt.mp fun h => (not_lt.mpr t.2.1.le) (u.1 h)
  have ge : l.val.1≤k.val.1 := not_lt.mp fun h => (not_lt.mpr u.2.1.le) (t.1 h)
  exact Subtype.ext (Prod.ext (le_antisymm le ge) (le_antisymm u.2.2 t.2.2))

def convex (S : Sample X) : Prop :=
  ∀ a b c : X, (a,true)∈S → (b,false)∈S → (c,true)∈S → a≤b → b≤c → False

lemma convex_pred {S : Sample X} (m : Mode) (k : Key X m) (h : agrees S (pred X m k)) :
    convex S := by
  intro a b c x y z ab bc
  have i := h _ x
  have j := h _ y
  have l := h _ z
  cases m <;> simp [pred] at i j l <;> grind

def seen (S : Sample X) (b : Bool) := ∃ x : X, (x,b)∈S
def before (S : Sample X) (b : Bool) := ∃ x y : X, (x,b)∈S ∧ (y,!b)∈S ∧ x<y

def ready (S : Sample X) : Mode → Prop
  | Z => ¬seen S true
  | O => ¬seen S false
  | U => seen S true ∧ ¬before S true
  | D => seen S false ∧ ¬before S false
  | P => seen S true ∧ ¬before S false
  | Pulse => before S false

lemma ready_of_located {S : Sample X} {m : Mode} {k : Key X m} (v : located S m k) :
    ready S m := by
  cases m
  · rintro ⟨x,h⟩
    have := v.2 _ h
    simp [pred] at this
  · rintro ⟨x,h⟩
    have := v.2 _ h
    simp [pred] at this
  · refine ⟨⟨k,v.1 (by simp [mark])⟩,?_⟩
    rintro ⟨x,y,t,u,h⟩
    have a := v.2 _ t
    have b := v.2 _ u
    simp [pred] at a b
    exact (not_lt.mpr a) (h.trans b)
  · refine ⟨⟨k,v.1 (by simp [mark])⟩,?_⟩
    rintro ⟨x,y,t,u,h⟩
    have a := v.2 _ t
    have b := v.2 _ u
    simp [pred] at a b
    exact (not_lt.mpr a) (h.trans b)
  · refine ⟨⟨k,v.1 (by simp [mark])⟩,?_⟩
    rintro ⟨x,y,t,u,h⟩
    have a := v.2 _ t
    have b := v.2 _ u
    simp [pred] at a b
    exact (not_lt.mpr b) (a.trans h)
  change Seg X at k
  exact ⟨k.val.1,k.val.2,v.1 (by simp [mark]),v.1 (by simp [mark]),k.property⟩

lemma distinct {S : Sample X} (c : convex S) {x y : X} (x0 : (x,false)∈S)
    (y1 : (y,true)∈S) : x≠y := by
  rintro rfl;exact c x x x y1 x0 y1 le_rfl le_rfl

lemma low {S : Sample X} {b : Bool} (p : seen S b) :
    ∃ x, (x,b)∈S ∧ ∀ y,(y,b)∈S → x≤y := by
  obtain ⟨x,d⟩ := p
  let T := S.filter (fun e => e.2=b)
  obtain ⟨⟨y,i⟩,m,v⟩ := T.exists_min_image Prod.fst
    (show T.Nonempty from ⟨(x,b),mem_filter.mpr ⟨d,rfl⟩⟩)
  obtain ⟨a,h⟩ := mem_filter.mp m
  change i=b at h
  subst i
  exact ⟨y,a,fun z t => v (z,b) (mem_filter.mpr ⟨t,rfl⟩)⟩

lemma high {S : Sample X} {b : Bool} (p : seen S b) :
    ∃ x, (x,b)∈S ∧ ∀ y,(y,b)∈S → y≤x := by
  obtain ⟨x,d⟩ := p
  let T := S.filter (fun e => e.2=b)
  obtain ⟨⟨y,i⟩,m,v⟩ := T.exists_max_image Prod.fst
    (show T.Nonempty from ⟨(x,b),mem_filter.mpr ⟨d,rfl⟩⟩)
  obtain ⟨a,h⟩ := mem_filter.mp m
  change i=b at h
  subst i
  exact ⟨y,a,fun z t => v (z,b) (mem_filter.mpr ⟨t,rfl⟩)⟩

lemma realize {S : Sample X} (c : convex S) (m : Mode) (t : ready S m) :
    ∃ k,located S m k := by
  cases m
  · refine ⟨(),by simp [mark],?_⟩
    rintro ⟨x,_|_⟩ h
    · rfl
    exact (t ⟨x,h⟩).elim
  · refine ⟨(),by simp [mark],?_⟩
    rintro ⟨x,_|_⟩ h
    · exact (t ⟨x,h⟩).elim
    rfl
  · obtain ⟨a,h,v⟩ := low t.1
    refine ⟨a,by simpa [mark] using h,?_⟩
    rintro ⟨x,_|_⟩ j
    · have e : x<a := lt_of_not_ge (fun l =>
        t.2 ⟨a,x,h,j,lt_of_le_of_ne l (Ne.symm (distinct c j h))⟩)
      simp [pred,e]
    simp [pred,v x j]
  · obtain ⟨a,h,v⟩ := low t.1
    refine ⟨a,by simpa [mark] using h,?_⟩
    rintro ⟨x,_|_⟩ j
    · simp [pred,v x j]
    have e : x<a := lt_of_not_ge (fun l => t.2 ⟨a,x,h,j,lt_of_le_of_ne l (distinct c h j)⟩)
    simp [pred,e]
  · obtain ⟨a,h,v⟩ := high t.1
    refine ⟨a,by simpa [mark] using h,?_⟩
    rintro ⟨x,_|_⟩ j
    · have e : a<x := lt_of_not_ge (fun l => t.2 ⟨x,a,j,h,lt_of_le_of_ne l (distinct c j h)⟩)
      simp [pred,e]
    simp [pred,v x j]
  obtain ⟨i,j,b,d,e⟩ := t
  obtain ⟨r,z,w⟩ := high (S:=S) (b:=true) ⟨j,d⟩
  let T := S.filter (fun a => a.1<r)
  obtain ⟨l,o,u⟩ := high (S:=T) (b:=false) ⟨i,mem_filter.mpr ⟨b,e.trans_le (w _ d)⟩⟩
  obtain ⟨p,q⟩ := mem_filter.mp o
  change l<r at q
  let k : Seg X := ⟨(l,r),q⟩
  refine ⟨k,by simpa [mark,k,insert_subset_iff] using (show (l,false)∈S ∧ (r,true)∈S from ⟨p,z⟩),?_⟩
  rintro ⟨x,_|_⟩ j
  · have d : l<x → r<x := by
      intro a
      by_contra! h
      exact (not_lt.mpr (u x (mem_filter.mpr ⟨j,lt_of_le_of_ne h (distinct c j z)⟩))) a
    simpa [pred,k] using d
  have d : l<x := lt_of_not_ge (fun h => c _ _ _ j p z h q.le)
  simp [pred,k,d,w x j]
end
end FiveChains

open Finset
namespace FiveChains
open Mode
abbrev Shape := Fin 6
abbrev hasP (a : Shape) := 2 ≤ a.val
abbrev hasN (a : Shape) := a=1 ∨ 3 ≤ a.val
abbrev rises (a : Shape) := a=3 ∨ a=5
abbrev falls (a : Shape) := a=4 ∨ a=5
abbrev below (a b : Shape) :=
  (hasP a → hasP b) ∧ (hasN a → hasN b) ∧ (rises a → rises b) ∧ (falls a → falls b)
abbrev fits (a : Shape) (m : Mode) :=
  (m=Z ∧ ¬hasP a) ∨ (m=O ∧ ¬hasN a) ∨
  (m=U ∧ hasP a ∧ ¬falls a) ∨ (m=D ∧ hasN a ∧ ¬rises a) ∨
  (m=P ∧ hasP a ∧ ¬rises a) ∨ (m=Pulse ∧ rises a)

variable {X : Type} [LinearOrder X]
def form (S : Sample X) (a : Shape) :=
  (seen S true ↔ hasP a) ∧ (seen S false ↔ hasN a) ∧
  (before S false ↔ rises a) ∧ (before S true ↔ falls a)

lemma form_of_convex {S : Sample X} (c : convex S) : ∃ a,form S a := by
  have i : before S false → seen S false ∧ seen S true := by
    rintro ⟨a,b,u,v,_⟩;exact ⟨⟨a,u⟩,⟨b,v⟩⟩
  have j : before S true → seen S false ∧ seen S true := by
    rintro ⟨a,b,u,v,_⟩;exact ⟨⟨b,v⟩,⟨a,u⟩⟩
  have k : seen S false → seen S true → before S false ∨ before S true := by
    rintro ⟨a,u⟩ ⟨b,v⟩
    rcases lt_or_gt_of_ne (distinct c u v) with h|h
    · exact Or.inl ⟨a,b,u,v,h⟩
    exact Or.inr ⟨b,a,v,u,h⟩
  by_cases p : seen S true
  · by_cases n : seen S false
    · by_cases a : before S false
      · by_cases b : before S true
        · exact ⟨5,by simp [form,hasP,hasN,rises,falls,p,n,a,b]⟩
        exact ⟨3,by simp [form,hasP,hasN,rises,falls,p,n,a,b]⟩
      have b := (k n p).resolve_left a
      exact ⟨4,by simp [form,hasP,hasN,rises,falls,p,n,a,b]⟩
    have a := mt (fun w => (i w).1) n
    have b := mt (fun w => (j w).1) n
    exact ⟨2,by simp [form,hasP,hasN,rises,falls,p,n,a,b]⟩
  have a := mt (fun w => (i w).2) p
  have b := mt (fun w => (j w).2) p
  by_cases n : seen S false
  · exact ⟨1,by simp [form,hasP,hasN,rises,falls,p,n,a,b]⟩
  exact ⟨0,by simp [form,hasP,hasN,rises,falls,p,n,a,b]⟩

lemma desc {S T : Sample X} {a b : Shape} (u : form S a) (v : form T b)
    (h : S⊆T) : below a b := by
  rcases u with ⟨u₁,u₂,u₃,u₄⟩
  rcases v with ⟨v₁,v₂,v₃,v₄⟩
  unfold below
  rw [←u₁,←u₂,←u₃,←u₄,←v₁,←v₂,←v₃,←v₄]
  have s (b : Bool) : seen S b → seen T b := by
    rintro ⟨x,j⟩;exact ⟨x,h j⟩
  have r (b : Bool) : before S b → before T b := by
    rintro ⟨x,y,j,k,w⟩;exact ⟨x,y,h j,h k,w⟩
  exact ⟨s _,s _,r _,r _⟩

lemma ready_iff {S : Sample X} {a : Shape} (h : form S a) (m : Mode) :
    ready S m ↔ fits a m := by
  rcases h with ⟨u,v,w,t⟩
  cases m <;> simp [ready,fits,u,v,w,t]

open scoped Classical in
noncomputable def shape (S : Sample X) : Shape :=
  if e : ∃ a,form S a then e.choose else 0
lemma spec {S : Sample X} (c : convex S) : form S (shape S) := by
  unfold shape
  rw [dif_pos (form_of_convex c)]
  exact (form_of_convex c).choose_spec
end FiveChains

open Finset
namespace FiveChains
open Mode
abbrev Ix := Fin 5
abbrev View := Ix → Shape
abbrev Rule := Fin 55
abbrev Line := Fin 30
def base (j : Line) : Rule := ⟨j.val+1,by omega⟩
def mode : Rule → Ix → Mode := ![
  ![Pulse,Pulse,Pulse,Pulse,Pulse],
  ![D,D,O,Z,Z],
  ![D,O,Z,Z,D],
  ![D,U,Z,Z,O],
  ![D,Z,O,P,Z],
  ![Pulse,Z,Z,Z,O],
  ![O,D,U,Z,Z],
  ![O,Pulse,Z,Z,Z],
  ![O,P,Z,D,Z],
  ![O,U,Z,Z,P],
  ![O,Z,U,P,Z],
  ![O,Z,Z,D,D],
  ![P,O,U,Z,Z],
  ![P,Z,D,Z,O],
  ![P,Z,O,Z,U],
  ![U,P,Z,O,Z],
  ![U,Z,Z,O,D],
  ![U,Z,Z,P,O],
  ![Z,D,D,O,Z],
  ![Z,D,Z,O,P],
  ![Z,O,D,U,Z],
  ![Z,O,Pulse,Z,Z],
  ![Z,O,P,Z,D],
  ![Z,O,Z,U,P],
  ![Z,P,O,U,Z],
  ![Z,U,P,Z,O],
  ![Z,Z,D,D,O],
  ![Z,Z,O,D,U],
  ![Z,Z,O,Pulse,Z],
  ![Z,Z,P,O,U],
  ![Z,Z,Z,O,Pulse],
  ![D,O,D,Z,O],
  ![D,O,P,Z,O],
  ![D,O,Z,O,U],
  ![D,Z,Z,D,Z],
  ![O,D,Z,D,O],
  ![O,D,Z,O,D],
  ![O,D,Z,P,O],
  ![O,O,O,P,Z],
  ![O,P,D,Z,Z],
  ![O,Z,D,O,D],
  ![O,Z,U,D,Z],
  ![O,Z,Z,O,P],
  ![P,O,O,O,O],
  ![P,Z,O,D,O],
  ![U,D,Z,O,O],
  ![Z,D,Z,O,O],
  ![Z,O,D,O,P],
  ![Z,O,Z,U,D],
  ![Z,P,O,Z,D],
  ![Z,P,Z,O,Z],
  ![Z,Z,D,O,O],
  ![Z,Z,P,Z,Z],
  ![Z,Z,Z,O,D],
  ![Z,Z,Z,Z,Z]]

-- Six bits per tuple of five shapes. The first group is the low digit in base six.
def packed : Shape → ℕ := ![
  0x71c00000071c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071c00000071c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069a00000069a00000000000000000000000000000000000000000a00a00000a00a00000000000000000000000000000000000000400a10a00400a10a00000000000000800800000000000000800800045169a00045169a00000000000000800800000000000000800800445112300445112600000000000000000000000000000000000000000000000000000000000000000000000000000000000000051400000000000000051400000000000000000000000000000000000000000000000000000000000000000000061800000000000000061800000071c00000071c00000000000000000000000000000000051400000000000000051400000000000000061800000000000000061800000071c00000071c00000000000000000000000000000000000000000000000000000000000000000000049200000000000000051400000049200000051400000000000000000000000000000000000000000a00a00000a00a00000000000000061800000000000000061800400a10a00400a10a0000000000003cf4920000000000003cf5140004514920004515140000000000003cf6180000000000003cf61800445112500445112600000000000000000000000000000000055500000000000000055500000000000000000000000065900000065900d00d69a00d00d69a00000000000000600600000000000c00c55500000600600c00c55500000000000100604600000065900c00c65900100604600c00c8290000070070000080080030070c70030080c814d14d69a14d14d69a0000070070010080480030070c70030080c814116306316c16c8b600000000000000000000000000000000055500000000000000055500000000000000049200000065900000065900d00d49200d00d83400000000000000600600000000000c00c55500000600600c00c55500000000000100604600000065900c00c65900100604600c00c8340000070070003cf4920030070c70033cf0e714d14d49214d14d7f30000070070013cf0720030070c70033cf0f214116d06e16b16bdb6,
  0x71c00000071c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071c00000071c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00a00000a00a00000000000000000000000000000000000000400a10a00400a10a00000000000000800800000000000000800800000b00b00000b00b00000000000000800800000000000000800800400b10b00400b10b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000051400000000000000051400000000000000000000000000000000000000000000000000000000000000000000061800000000000000061800000071c00000071c00000000000000000000000000000000051400000000000000051400000000000000061800000000000000061800000071c00000071c00000000000000000000000000000000000000000000000000000000000000000000049200000000000000051400000049200000051400000000000000000000000000000000000000000a00a00000a00a00000000000000061800000000000000061800400a10a00400a10a0000000000003cf4920000000000003cf5140004104920004105140000000000003cf6180000000000003cf61800441012400441013000000000000000000000000000000000055500000000000000055500000000000000000000000000000000059600000000000000059600000000000000600600000000000c00c55500000600600c00c55500000000000100604600000000000c00c59600100604600c00c59600000700700000800800000700700200808800000b00b00200b08b00000700700100804800000700700200808800100b04b00200b08b00000000000000000000000000000000055500000000000000055500000000000000049200000000000000059600000049200000059600000000000000600600000000000c00c55500000600600c00c55500000000000100604600000000000c00c59600100604600c00c5960000070070003cf4920000070070023cf0a70004104920024100a80000070070013cf0640000070070023cf0b10014100640024100b5,
  0x69a00000069a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006db0000006db00000000000000000000000000000000000000045169a00045169a0000000000000000000000000000000000000004516db0004516db0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d70000000000000005d70000000000000000000000000000000005d70000000000000005d700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075d00000075d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075d00000075d0000000000000004d30000000000000005d70004514d30004515d70000000000000004d30000000000000005d70004514d30004515d700000000000000000000000000000000000000000000000000000000000000000000000000000065900000065900d00d69a00d00d69a00000000000000000000000000000000000000000000000000000000000000000000000000000065900000065900e00e6db00e00e6db0000000000000000000030090c90030090c914d14d69a14d14d69a0000000000000000000030090c90030090c914e14e6db14e14e6db00000000000000000000000000000000000000000000000000000000000000000000000000000065900000065900d00d75d00d00d75d00000000000000000000000000000000000000000000000000000000000000000000000000000065900000065900e00e75d00e00e75d0000000000000004d30030090c90030090c914d14d4d314d14d7ef0000000000000004d30030090c90030090c914e14e4d314e14e86a,
  0x6db0000006db0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006db0000006db00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075d00000075d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075d00000075d00000000000000000000000000000000000000000079e00000079e00000000000000000000000000000000000000000079e00000079e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e00e6db00e00e6db00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e00e6db00e00e6db00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075d00000075d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e00e75d00e00e75d00000000000000000000000000000000000000000079e00000079e00000000000000000000000000000000000000e00e79e00e00e79e,
  0xb00b00000b00b00000000000000000000000000000000000000000b00b00000b00b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d70000000000000005d70000000000000000000000000000000005d70000000000000005d70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d30000000000000005d70004104d30004105d70000000000000004d30000000000000005d70004104d30004105d700000000000000000000000000000000000000000000000000000000000000000000000000000000000000059600000000000000059600000000000000000000000000000000000000000000000000000000000000000000000000000000000000059600000000000000059600000000000000000000000900900200908900000b00b00200b08b00000000000000000000000900900200908900000b00b00200b08b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000005960000000000000005960000000000000000000000000000000000000000000000000000000000000000000000000000000000000005960000000000000005960000000000000004d30000090090020090890004104d30024100a80000000000000004d30000090090020090890004104d30024100aa,
  0x79e00000079e00000000000000000000000000000000000000000079e00000079e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000079e00000079e00000000000000000000000000000000000000000079e00000079e]
def pick (x : View) : Rule :=
  let i := (x 0).val + 6*(x 1).val + 36*(x 2).val + 216*(x 3).val
  ⟨(packed (x 4) >>> (6*i)) % 64 % 55,Nat.mod_lt _ (by decide)⟩

abbrev works (x : View) (r : Rule) := ∀ i, fits (x i) (mode r i)
def each (a : Shape) (f : Shape → Bool) :=
  (if below 0 a then f 0 else true) &&
  (if below 1 a then f 1 else true) &&
  (if below 2 a then f 2 else true) &&
  (if below 3 a then f 3 else true) &&
  (if below 4 a then f 4 else true) &&
  (if below 5 a then f 5 else true)

lemma each_ok {d e : Shape} {f : Shape → Bool} (a : below e d)
    (b : each d f=true) : f e=true := by
  simp only [each,Bool.and_eq_true] at b
  fin_cases e <;> simp_all [a]

def check (x : View) : Bool :=
  if pick x=0 then true else
    decide (works x (pick x)) &&
    each (x 0) fun a => each (x 1) fun b => each (x 2) fun c => each (x 3) fun d => each (x 4) fun e =>
      let y : View := ![a,b,c,d,e]
      decide (pick y≠0 ∧ (works y (pick x) → pick y=pick x))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma verified : ∀ a b c d e : Shape, check ![a,b,c,d,e]=true := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

lemma view (x : View) : x= ![x 0,x 1,x 2,x 3,x 4] := by funext i;fin_cases i <;> rfl

lemma usable (x : View) (h : pick x≠0) :
    works x (pick x) ∧ ∀ y : View,(∀ i,below (y i) (x i)) →
      pick y≠0 ∧ (works y (pick x) → pick y=pick x) := by
  have q : check x=true := by rw [view x];apply verified
  rw [check,if_neg h,Bool.and_eq_true] at q
  refine ⟨of_decide_eq_true q.1,?_⟩
  intro y a
  have d := each_ok (a 4) (each_ok (a 3) (each_ok (a 2) (each_ok (a 1) (each_ok (a 0) q.2))))
  rw [view y]
  exact of_decide_eq_true d


def options (m : Mode) (f : Shape → Bool) : Bool :=
  match m with
  | Z => f 1
  | O => f 2
  | U => f 2 && f 3
  | D => f 1 && f 4
  | P => f 2 && f 4
  | Pulse => f 3 && f 5

set_option maxHeartbeats 1000000 in
lemma valid {m : Mode} {f : Shape → Bool} {a : Shape} (h : a≠0) (u : fits a m)
    (t : options m f = true) : f a=true := by
  cases m <;> fin_cases a <;> simp [fits,hasP,hasN,rises,falls,options] at h u t ⊢ <;> tauto

def good (j : Line) :=
  let w := mode (base j)
  options (w 0) fun a => options (w 1) fun b => options (w 2) fun c =>
    options (w 3) fun d => options (w 4) fun e => decide (pick ![a,b,c,d,e]=base j)

lemma approved (j : Line) (a b c d e : Shape) (f : a≠0) (g : b≠0) (h : c≠0) (i : d≠0)
    (k : e≠0) (w : works ![a,b,c,d,e] (base j)) : pick ![a,b,c,d,e]=base j := by
  have t : ∀ j : Line, good j=true := by decide +kernel
  have R := t j
  simp only [good] at R
  have A := valid (a:=a) f (w 0) R
  have B := valid (a:=b) g (w 1) A
  have C := valid (a:=c) h (w 2) B
  have D := valid (a:=d) i (w 3) C
  exact of_decide_eq_true (valid (a:=e) k (w 4) D)

lemma limit (r : Rule) (h : r≠0) : ∑ i, cost (mode r i) ≤ 2 := by
  have u : ∀ j : Rule, j≠0 → cost (mode j 0) + cost (mode j 1) +
      cost (mode j 2) + cost (mode j 3) + cost (mode j 4) ≤ 2 := by decide +kernel
  simpa [Ix,Fin.sum_univ_succ,add_assoc] using u r h
end FiveChains

open Finset
namespace FiveChains
open Mode
open scoped Classical
noncomputable section
abbrev Len := Ix → ℕ
abbrev Axis (s : Len) := Σ i, Fin (s i)
abbrev Data (s : Len) := Finset (Axis s × Bool)
abbrev Slots (s : Len) (r : Rule) := (i : Ix) → Key (Fin (s i)) (mode r i)
abbrev Entry (s : Len) := Σ j : Line, Slots s (base j)
variable {s : Len}

def render (r : Rule) (a : Slots s r) : Axis s → Bool :=
  fun x => pred _ (mode r x.1) (a x.1) x.2
def word (v : Entry s) := render (s:=s) (base v.1) v.2

def inject (s : Len) (i : Ix) (e : Fin (s i) × Bool) : Axis s × Bool :=
  (⟨i,e.1⟩,e.2)
def part (S : Data s) (i : Ix) : Sample (Fin (s i)) :=
  univ.filter fun e => inject s i e ∈ S
def sig4 (S : Data s) : View := fun i => shape (part S i)
def flags (S : Data s) := ∀ i,convex (part S i)
def legal (S : Data s) := flags S ∧ pick (sig4 S) ≠ 0
def fit (S : Data s) (r : Rule) (a : Slots s r) :=
  ∀ i, located (part S i) (mode r i) (a i)
def core (r : Rule) (a : Slots s r) : Data s :=
  univ.biUnion (fun i => (mark _ (mode r i) (a i)).image (inject s i))

lemma piece_mem {S : Data s} {i : Ix} {e : Fin (s i) × Bool} :
    e∈part S i ↔ inject s i e∈S := by simp [part]
lemma contained {S T : Data s} (h : T⊆S) (i : Ix) :
    part T i ⊆ part S i := fun _ m => piece_mem.mpr (h (piece_mem.mp m))
lemma sub {S T : Data s} (h : T⊆S) (a : flags S) : flags T := by
  intro i x y z v u w
  exact a i x y z (contained h i v) (contained h i u) (contained h i w)

lemma forced {S : Data s} {r : Rule} {a : Slots s r} (f : fit S r a) (u : flags S) :
    works (sig4 S) r := fun i => (ready_iff (spec (u i)) _).mp (ready_of_located (f i))

lemma cores {S : Data s} {r : Rule} {a : Slots s r} (f : fit S r a) :
    core r a⊆S := by
  intro e v
  obtain ⟨i,_,m⟩ := mem_biUnion.mp v
  obtain ⟨d,t,rfl⟩ := mem_image.mp m
  exact piece_mem.mp ((f i).1 t)

lemma shrink {S T : Data s} {r : Rule} {a : Slots s r} (f : fit S r a)
    (l : core r a ⊆ T) (u : T⊆S) : fit T r a := by
  intro i
  constructor
  · intro d t
    exact piece_mem.mpr (l (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ t⟩))
  exact fun _ t => (f i).2 _ (contained u _ t)

lemma build {S : Data s} (h : legal S) : ∃ a,fit S (pick (sig4 S)) a := by
  have d := (usable _ h.2).1
  have g (i : Ix) := realize (h.1 i) _ ((ready_iff (spec (h.1 i)) _).mpr (d i))
  choose a t using g
  exact ⟨a,t⟩

lemma transfer {S T : Data s} (a : legal S) (b : T⊆S) :
    legal T ∧ (works (sig4 T) (pick (sig4 S)) → pick (sig4 T)=pick (sig4 S)) := by
  have d := sub b a.1
  have k := (usable _ a.2).2 (sig4 T)
    (fun i => desc (spec (d i)) (spec (a.1 i)) (contained b i))
  exact ⟨⟨d,k.1⟩,k.2⟩

def full (w : Axis s → Bool) : Data s := univ.image (fun x => (x,w x))

lemma complete (p : ∀ i,0 < s i) (v : Entry s) :
    legal (full (word v)) ∧ pick (sig4 (full (word v)))=base v.1 := by
  let S := full (word v)
  have m (i : Ix) (e : Fin (s i) × Bool) :
      e∈part S i ↔ pred _ (mode (base v.1) i) (v.2 i) e.1=e.2 := by
    rw [piece_mem]
    simp [S,full,inject,word,render]
  have f : fit S (base v.1) v.2 :=
    fun i => ⟨fun e u => (m i e).mpr (anchors _ (v.2 i) _ u),fun e u => (m i e).mp u⟩
  have t : flags S := fun i => convex_pred _ (v.2 i) (f i).2
  have z (i : Ix) : sig4 S i ≠ 0 := by
    have k := spec (t i)
    let x : Fin (s i) := ⟨0,p i⟩
    let b := pred _ (mode (base v.1) i) (v.2 i) x
    have w : (x,b)∈part S i := (m i _).mpr rfl
    change form _ (sig4 S i) at k
    intro e
    rw [e] at k
    rcases k with ⟨a,c,_⟩
    cases y : b
    · have l := c.mp ⟨x,by rwa [y] at w⟩
      exact (by decide : ¬hasN 0) l
    have l := a.mp ⟨x,by rwa [y] at w⟩
    exact (by decide : ¬hasP 0) l
  have d := forced f t
  have y : pick (sig4 S)=base v.1 := by
    nth_rw 1 [view (sig4 S)]
    rw [view (sig4 S)] at d
    exact approved v.1 _ _ _ _ _ (z 0) (z 1) (z 2) (z 3) (z 4) d
  have b : base v.1 ≠ 0 := by exact (show ∀ j, base j≠0 by decide +kernel) _
  exact ⟨⟨t,y ▸ b⟩,y⟩

lemma injective (p : ∀ i,0 < s i) : Function.Injective (word (s:=s)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have e : base i=base j := (complete p ⟨i,a⟩).2.symm.trans
    ((congrArg (fun w => pick (sig4 (full w))) h).trans (complete p ⟨j,b⟩).2)
  have t : i=j := Fin.ext (Nat.add_right_cancel (congrArg Fin.val e))
  subst j
  have f (i : Line) (a : Slots s (base i)) :
      fit (full (word ⟨i,a⟩)) (base i) a := by
    intro j
    have m (e : Fin (s j) × Bool) :
        e∈part (full (word ⟨i,a⟩)) j ↔ pred _ (mode (base i) j) (a j) e.1=e.2 := by
      rw [piece_mem]
      simp [full,inject,word,render]
    exact ⟨fun e u => (m e).mpr (anchors _ (a j) _ u),fun e u => (m e).mp u⟩
  have b' := f i b
  change word (s:=s) ⟨i,a⟩=word ⟨i,b⟩ at h
  rw [←h] at b'
  have : a=b := funext fun j => unique_key (f i a j) (b' j)
  subst b
  rfl

def solve (S : Data s) : Axis s → Bool :=
  if h : legal S then render _ (build h).choose else fun _ => false

lemma solve_eq {S : Data s} {r : Rule} {a : Slots s r}
    (p : legal S) (e : pick (sig4 S)=r) (f : fit S r a) : solve S=render r a := by
  subst r
  have h : (build p).choose = a := funext fun i => unique_key ((build p).choose_spec i) (f i)
  rw [solve,dif_pos p,h]

lemma stable (p : ∀ i,0 < s i) :
    has_stable_sample_compression (Set.range (word (s:=s))) 2 := by
  refine ⟨solve,?_⟩
  rintro S ⟨_,⟨v,rfl⟩,b⟩
  have j : S⊆full (word v) := by
    rintro ⟨x,y⟩ h
    exact mem_image.mpr ⟨x,mem_univ _,Prod.ext rfl (b _ h)⟩
  have u := (transfer (complete p v).1 j).1
  obtain ⟨a,f⟩ := build u
  let r := pick (sig4 S)
  refine ⟨?_,core r a,cores f,?_,?_⟩
  · rintro ⟨⟨i,x⟩,y⟩ v
    rw [solve_eq u rfl f]
    exact (f i).2 (x,y) (piece_mem.mpr v)
  · unfold core
    refine card_biUnion_le.trans (le_trans ?_ (limit r u.2))
    exact sum_le_sum (fun i _ => card_image_le.trans (num _ _))
  intro T l h
  obtain ⟨g,o⟩ := transfer u h
  have y := shrink f l h
  exact (solve_eq g (o (forced y g.1)) y).trans (solve_eq u rfl f).symm
end
end FiveChains

open Finset
namespace FiveChains
open Mode
open scoped Classical
noncomputable section

local instance keyFi (n : ℕ) (m : Mode) : Fintype (Key (Fin n) m) := by
  cases m <;> unfold Key <;> infer_instance

def len (n : ℕ) : Mode → ℕ
  | Z | O => 1
  | U | D | P => n
  | Pulse => n.choose 2

lemma keyCount (n : ℕ) (m : Mode) : Fintype.card (Key (Fin n) m) = len n m := by
  cases m
  all_goals try simp [Key,len]
  change Fintype.card (Seg (Fin n)) = n.choose 2
  rw [Fintype.card_subtype]
  exact (Fintype.card_product_filter_lt (α:=Fin n)).trans (by rw [Fintype.card_fin])

def count (s : Len) :=
  (s 0).choose 2 + (s 1).choose 2 + (s 2).choose 2 + (s 3).choose 2 + (s 4).choose 2 +
  3*(s 0*s 1 + s 1*s 2 + s 2*s 3 + s 3*s 4 + s 4*s 0) +
  2*(s 0*s 2 + s 1*s 3 + s 2*s 4 + s 3*s 0 + s 4*s 1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma countRows (s : Len) : Fintype.card (Entry s) = count s := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_pi, keyCount]
  simp only [Ix,Line,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.prod_univ_succ,Fin.prod_univ_zero]
  change (s 0 * (s 1 * (1 * (1 * (1 * 1))))) + ((s 0 * (1 * (1 * (1 * (s 4 * 1))))) + ((s 0 * (s 1 * (1 * (1 * (1 * 1))))) + ((s 0 * (1 * (1 * (s 3 * (1 * 1))))) + ((((s 0).choose 2) * (1 * (1 * (1 * (1 * 1))))) + ((1 * (s 1 * (s 2 * (1 * (1 * 1))))) + ((1 * (((s 1).choose 2) * (1 * (1 * (1 * 1))))) + ((1 * (s 1 * (1 * (s 3 * (1 * 1))))) + ((1 * (s 1 * (1 * (1 * (s 4 * 1))))) + ((1 * (1 * (s 2 * (s 3 * (1 * 1))))) + ((1 * (1 * (1 * (s 3 * (s 4 * 1))))) + ((s 0 * (1 * (s 2 * (1 * (1 * 1))))) + ((s 0 * (1 * (s 2 * (1 * (1 * 1))))) + ((s 0 * (1 * (1 * (1 * (s 4 * 1))))) + ((s 0 * (s 1 * (1 * (1 * (1 * 1))))) + ((s 0 * (1 * (1 * (1 * (s 4 * 1))))) + ((s 0 * (1 * (1 * (s 3 * (1 * 1))))) + ((1 * (s 1 * (s 2 * (1 * (1 * 1))))) + ((1 * (s 1 * (1 * (1 * (s 4 * 1))))) + ((1 * (1 * (s 2 * (s 3 * (1 * 1))))) + ((1 * (1 * (((s 2).choose 2) * (1 * (1 * 1))))) + ((1 * (1 * (s 2 * (1 * (s 4 * 1))))) + ((1 * (1 * (1 * (s 3 * (s 4 * 1))))) + ((1 * (s 1 * (1 * (s 3 * (1 * 1))))) + ((1 * (s 1 * (s 2 * (1 * (1 * 1))))) + ((1 * (1 * (s 2 * (s 3 * (1 * 1))))) + ((1 * (1 * (1 * (s 3 * (s 4 * 1))))) + ((1 * (1 * (1 * (((s 3).choose 2) * (1 * 1))))) + ((1 * (1 * (s 2 * (1 * (s 4 * 1))))) + ((1 * (1 * (1 * (1 * (((s 4).choose 2) * 1))))) + (0)))))))))))))))))))))))))))))) = _
  unfold count
  ring

lemma twice (n : ℕ) : 2*n.choose 2+n=n^2 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 2
  rw [show Nat.factorial 2 = 2 by decide,Nat.descFactorial_succ,Nat.descFactorial_one] at h
  rw [←h]
  cases n <;> simp <;> ring

set_option maxHeartbeats 3000000 in
lemma sizes (n : ℕ) (h : 5≤n) : ∃ s : Len,
    (∀ i,0<s i) ∧ Fintype.card (Axis s)=n ∧ count s=(11*n^2-5*n)/10 := by
  let q := n/5
  have a := twice q
  have b := twice (q+1)
  have r : n=5*q ∨ n=5*q+1 ∨ n=5*q+2 ∨ n=5*q+3 ∨ n=5*q+4 := by unfold q;omega
  rcases r with r|r|r|r|r <;>
    [refine ⟨![q,q,q,q,q],?_,?_,?_⟩; refine ⟨![q+1,q,q,q,q],?_,?_,?_⟩;
     refine ⟨![q+1,q+1,q,q,q],?_,?_,?_⟩; refine ⟨![q+1,q+1,q+1,q,q],?_,?_,?_⟩;
     refine ⟨![q+1,q+1,q+1,q+1,q],?_,?_,?_⟩]
  all_goals
    first
    | intro i; fin_cases i <;> simp <;> omega
    | rw [Fintype.card_sigma];simp [Ix,Fin.sum_univ_succ];omega
    | rw [r]
      simp [count]
      ring_nf at a b ⊢
      omega

lemma exhibit (s : Len) (p : ∀ i,0<s i) :
    ∃ H : Set (Axis s → Bool), H.ncard=count s ∧ has_stable_sample_compression H 2 := by
  refine ⟨Set.range (word (s:=s)),?_,stable p⟩
  rw [Set.ncard_range_of_injective (injective p),Nat.card_eq_fintype_card,countRows]
end
end FiveChains

theorem stable_compression_two_five_chains (n : ℕ) (hn : 5≤n) :
    ∃ H : Set (Fin n → Bool), H.ncard=(11*n^2-5*n)/10 ∧
      has_stable_sample_compression H 2 ∧ has_trace_no_clash_teaching H 2 := by
  obtain ⟨s,p,m,h⟩ := FiveChains.sizes n hn
  obtain ⟨H,c,b⟩ := FiveChains.exhibit s p
  let e := (Fintype.equivFinOfCardEq m).symm
  let f := fun g : FiveChains.Axis s → Bool => g ∘ e
  have i : Function.Injective f := by
    intro g w h
    funext x
    obtain ⟨y,rfl⟩ := e.surjective x
    exact congrFun h y
  have v : has_stable_sample_compression (f '' H) 2 := by
    refine SevenRows.pullback b e _ ?_
    rintro _ ⟨g,u,rfl⟩
    exact ⟨g,u,rfl⟩
  exact ⟨f '' H,by rw [Set.ncard_image_of_injective H i,c,h],v,
    trace_no_clash_teaching_of_stable_compression _ _ v⟩
