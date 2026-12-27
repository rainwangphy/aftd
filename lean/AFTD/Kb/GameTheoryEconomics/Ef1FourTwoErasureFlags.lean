import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourCycleWeights
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ef1_four_two_erasure_flags

Topic: fair_division   Node: 7be695b1124e

Provenance: helper lemma. OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf . AFTD campaign on four agents, parity method for three common rankings and a two-level observer. Pair the product of two consecutive rainbow tests with the trace weights.

For two translation-equivariant colorings of partial assignments of n+7 items to four slots there are six distinct positions a through f and a complete word of nonzero coefficient on them. Starting after erasures a,b,c, the successive erasures d,e,f give four different colors for the second coloring. For the first coloring, summing over the possible labels at a,b,c and all their erasure orders, the weighted count of four different colors is odd.
-/

namespace EfTests
open EfCycle EfBox Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000

abbrev Item (n : ℕ) := Fin (n+7)
abbrev Pos (n : ℕ) := Item n → Col
abbrev B (n : ℕ) := Item n → Option Col
abbrev Six (α : Type) := α → α → α → α → α → α → Bit
abbrev Seven (α : Type) := α → α → α → α → α → α → α → Bit
variable {n : ℕ}

def mark (F : Pos n) (S : Finset (Item n)) : B n :=
  fun i => if i ∈ S then none else some (F i)
def shift (g : Col) (p : B n) : B n := fun i => (p i).map (move g)
def Live (p : B n) := ∃ i, p i ≠ none
def Paints (L : B n → Col) := ∀ g p, Live p → L (shift g p) = move g (L p)
def Stable (h : Six (B n)) :=
  ∀ g a b c d e f, Live a → Live b → Live c → Live d → Live e → Live f →
    h (shift g a) (shift g b) (shift g c) (shift g d) (shift g e) (shift g f) = h a b c d e f

lemma fresh (S : Finset (Item n)) (h : S.card ≤ 6) : ∃ j, j ∉ S := by
  by_contra! no
  have k : S = univ := Finset.eq_univ_of_forall no
  rw [k,card_univ,Fintype.card_fin] at h
  omega

lemma liveMark (F : Pos n) {S : Finset (Item n)} (h : S.card ≤ 6) : Live (mark F S) := by
  obtain ⟨j,hj⟩ := fresh S h
  exact ⟨j, by simp [mark,hj]⟩

lemma mark_shift (g : Col) (F : Pos n) (S : Finset (Item n)) :
    mark (move g ∘ F) S = shift g (mark F S) := by
  funext i
  by_cases hi : i ∈ S <;> simp [mark,shift,hi]

lemma mark_update (F : Pos n) (i : Item n) (S : Finset (Item n)) (h : i ∈ S) (x : Col) :
    mark (Function.update F i x) S = mark F S := by
  funext j
  by_cases hj : j = i
  · subst j; simp [mark,h]
  simp [mark,hj]

def pin (i : Item n) (h : Pos n → Bit) := ∑ F, if F i = 0 then h F else 0

lemma repin (i j : Item n) (h : Pos n → Bit) (hs : ∀ g F, h (move g ∘ F) = h F) :
    pin i h = pin j h := by
  let T : Pos n → Pos n := fun F => move (move (F i) (F j)) ∘ F
  have h1 : ∀ a b : Col, move (move a b) b = a := by decide +kernel
  have h2 : ∀ a b : Col, move (move a b) a = b := by decide +kernel
  have h3 : ∀ a b c : Col, move (move b a) (move (move a b) c) = c := by decide +kernel
  have inv : Function.Involutive T := by
    intro F
    funext k
    simp only [T,Function.comp_apply,h2,h1,h3]
  change _ = ∑ F, if F j = 0 then h F else 0
  rw [← Equiv.sum_comp inv.toPerm (fun F => if F j = 0 then h F else 0)]
  change pin i h = ∑ F, if T F j = 0 then h (T F) else 0
  simp only [pin,T,Function.comp_apply,h1,hs]

lemma lineCancel (i : Item n) (h : Pos n → Bit)
    (hl : ∀ F, ∑ x : Col, h (Function.update F i x) = 0) : ∑ F, h F = 0 := by
  have fiber (x : Col) : (∑ F, if F i = x then h F else 0) =
      ∑ F, if F i = 0 then h (Function.update F i x) else 0 := by
    let T : Pos n → Pos n := fun F => Function.update F i (move x (F i))
    have inv : Function.Involutive T := by
      intro F
      simp only [T,Function.update_self,invol,Function.update_idem,Function.update_eq_self]
    rw [← Equiv.sum_comp inv.toPerm (fun F => if F i = x then h F else 0)]
    apply sum_congr rfl
    intro F _
    have k : ∀ a b : Col, move a b = a ↔ b = 0 := by decide +kernel
    change (if T F i = x then h (T F) else 0) = _
    by_cases e : F i = 0
    · simp [T,e,stepZero]
    simp only [T,Function.update_self,k,if_neg e]
  calc
    _ = ∑ F, ∑ x, if F i = x then h F else 0 := by simp
    _ = 0 := by
      rw [sum_comm]
      simp only [fiber]
      rw [sum_comm]
      simp only [sum_ite_irrel,hl,sum_const_zero,ite_self]

def weight (F : Pos n) (T : Finset (Item n)) :=
  if T.card = 6 then coeff F T else 0

lemma weight_shift (F : Pos n) (g : Col) (T : Finset (Item n)) :
    weight (move g ∘ F) T = weight F T := by simp only [weight,translate]

lemma weight_line (F : Pos n) (T : Finset (Item n)) (i : Item n) (h : i ∈ T) :
    ∑ x, weight (Function.update F i x) T = 0 := by
  simp only [weight,sum_ite_irrel,lineSum F T i h,sum_const_zero,ite_self]

lemma weight_five (F : Pos n) (a b c d e : Item n) : weight F {a,b,c,d,e} = 0 := by
  exact if_neg (Nat.ne_of_lt (Nat.lt_succ_of_le card_le_five))

lemma weight_tail (F : Pos n) (T : Finset (Item n)) (h : T.card ≤ 5) :
    ∑ f, weight F (insert f T) = 0 := by
  by_cases h5 : T.card = 5
  · have eq := tailSum F T
    rw [show univ \ T = univ.filter fun i => i ∉ T by ext; simp, sum_filter] at eq
    refine Eq.trans (sum_congr rfl ?_) eq
    intro i _
    by_cases hi : i ∈ T
    · simp [weight,hi,h5]
    simp [weight,hi,h5]
  apply sum_eq_zero
  intro f _
  have k := card_insert_le f T
  exact if_neg (by omega)

def slot (H : Seven (B n)) (a b c d e f : Item n) (F : Pos n) :=
  H (mark F ∅) (mark F {a}) (mark F {b,a}) (mark F {c,b,a})
    (mark F {d,c,b,a}) (mark F {e,d,c,b,a}) (mark F {f,e,d,c,b,a}) *
    weight F {f,e,d,c,b,a}

def mass (H : Seven (B n)) (a b c d e f : Item n) := pin 0 (slot H a b c d e f)
def total (H : Seven (B n)) := ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, mass H a b c d e f

lemma splitIte (p : Prop) [Decidable p] (x y : Bit) :
    (if p then x+y else 0) = (if p then x else 0) + (if p then y else 0) := by
  split <;> simp

lemma total_add (H K : Seven (B n)) : total (H+K) = total H + total K := by
  simp only [total,mass,pin,slot,Pi.add_apply,add_mul,splitIte,sum_add_distrib]

lemma swapSum (h : Item n → Item n → Bit) (e : ∀ a b, h a b = h b a)
    (z : ∀ a, h a a = 0) : ∑ a, ∑ b, h a b = 0 := by
  let u := fun a b => if a < b then h a b else 0
  have k (a b) : h a b = u a b + u b a := by
    rcases lt_trichotomy a b with l|l|l
    · simp [u,l,not_lt.mpr l.le]
    · subst b; simp [u,z]
    simp [u,l,not_lt.mpr l.le,e a b]
  calc
    _ = ∑ a, ∑ b, (u a b + u b a) := by exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => k a b
    _ = 0 := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun a b => u b a),twice]

def drop0 {α : Type} (h : Six α) : Seven α := fun _ b c d e f g => h b c d e f g
def drop1 {α : Type} (h : Six α) : Seven α := fun a _ c d e f g => h a c d e f g
def drop2 {α : Type} (h : Six α) : Seven α := fun a b _ d e f g => h a b d e f g
def drop3 {α : Type} (h : Six α) : Seven α := fun a b c _ e f g => h a b c e f g
def drop4 {α : Type} (h : Six α) : Seven α := fun a b c d _ f g => h a b c d f g
def drop5 {α : Type} (h : Six α) : Seven α := fun a b c d e _ g => h a b c d e g
def drop6 {α : Type} (h : Six α) : Seven α := fun a b c d e f _ => h a b c d e f
def boundary {α : Type} (h : Six α) : Seven α :=
  drop0 h + drop1 h + drop2 h + drop3 h + drop4 h + drop5 h + drop6 h

lemma firstZero (h : Six (B n)) (hs : Stable h) : total (drop0 h) = 0 := by
  unfold total
  apply sum_eq_zero; intro a _
  apply sum_eq_zero; intro b _
  apply sum_eq_zero; intro c _
  apply sum_eq_zero; intro d _
  apply sum_eq_zero; intro e _
  apply sum_eq_zero; intro f _
  obtain ⟨j,hj⟩ := fresh ({f,e,d,c,b,a} : Finset (Item n)) card_le_six
  have ja : j ≠ a := by intro eq; subst j; simp at hj
  have st : ∀ g F, slot (drop0 h) a b c d e f (move g ∘ F) = slot (drop0 h) a b c d e f F := by
    intro g F
    simp only [slot,drop0,mark_shift,weight_shift]
    apply congrArg (fun x => x * weight F {f,e,d,c,b,a})
    apply hs
    · exact liveMark F (by simp)
    · exact liveMark F (card_le_two.trans (by decide))
    · exact liveMark F (card_le_three.trans (by decide))
    · exact liveMark F (card_le_four.trans (by decide))
    · exact liveMark F (card_le_five.trans (by decide))
    · exact liveMark F card_le_six
  unfold mass
  rw [repin 0 j _ st,pin]
  apply lineCancel a
  intro F
  simp only [slot,drop0,Function.update_of_ne ja,
    mark_update F a {a} (by simp),mark_update F a {b,a} (by simp),
    mark_update F a {c,b,a} (by simp),mark_update F a {d,c,b,a} (by simp),
    mark_update F a {e,d,c,b,a} (by simp),mark_update F a {f,e,d,c,b,a} (by simp),
    sum_ite_irrel,← mul_sum,weight_line F {f,e,d,c,b,a} a (by simp),mul_zero,sum_const_zero,ite_self]

lemma lastZero (h : Six (B n)) : total (drop6 h) = 0 := by
  unfold total
  apply sum_eq_zero; intro a _
  apply sum_eq_zero; intro b _
  apply sum_eq_zero; intro c _
  apply sum_eq_zero; intro d _
  apply sum_eq_zero; intro e _
  unfold mass pin
  rw [sum_comm]
  simp only [slot,drop6,sum_ite_irrel,← mul_sum,weight_tail _ {e,d,c,b,a} card_le_five,
    mul_zero,sum_const_zero,ite_self]

lemma swap1 (h : Six (B n)) : total (drop1 h) = 0 := by
  unfold total
  apply swapSum
  · intro a b
    simp only [mass,pin,slot,drop1,pair_comm b a]
  intro a
  simp only [mass,pin,slot,pair_eq_singleton,weight_five,mul_zero,ite_self,sum_const_zero]

lemma swap2 (h : Six (B n)) : total (drop2 h) = 0 := by
  unfold total
  apply sum_eq_zero; intro a _
  apply swapSum
  · intro b c
    simp only [mass,pin,slot,drop2,insert_comm c b]
  intro b
  simp only [mass,pin,slot,insert_idem,weight_five,mul_zero,ite_self,sum_const_zero]

lemma swap3 (h : Six (B n)) : total (drop3 h) = 0 := by
  unfold total
  apply sum_eq_zero; intro a _
  apply sum_eq_zero; intro b _
  apply swapSum
  · intro c d
    simp only [mass,pin,slot,drop3,insert_comm d c]
  intro c
  simp only [mass,pin,slot,insert_idem,weight_five,mul_zero,ite_self,sum_const_zero]

lemma swap4 (h : Six (B n)) : total (drop4 h) = 0 := by
  unfold total
  apply sum_eq_zero; intro a _
  apply sum_eq_zero; intro b _
  apply sum_eq_zero; intro c _
  apply swapSum
  · intro d e
    simp only [mass,pin,slot,drop4,insert_comm e d]
  intro d
  simp only [mass,pin,slot,insert_idem,weight_five,mul_zero,ite_self,sum_const_zero]

lemma swap5 (h : Six (B n)) : total (drop5 h) = 0 := by
  unfold total
  apply sum_eq_zero; intro a _
  apply sum_eq_zero; intro b _
  apply sum_eq_zero; intro c _
  apply sum_eq_zero; intro d _
  apply swapSum
  · intro e f
    simp only [mass,pin,slot,drop5,insert_comm f e]
  intro e
  simp only [mass,pin,slot,insert_idem,weight_five,mul_zero,ite_self,sum_const_zero]

theorem cancelBoundary (h : Six (B n)) (hs : Stable h) : total (boundary h) = 0 := by
  simp only [boundary,total_add,firstZero h hs,swap1,swap2,swap3,swap4,swap5,lastZero,add_zero]

end EfTests


namespace EfTests
open EfCycle EfBox Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000

variable {α : Type} {n : ℕ}

def R (L : α → Col) (a b c d : α) := full (L a) (L b) (L c) (L d)
def P (L K : α → Col) (a b c : α) := prism (L a,K a) (L b,K b) (L c,K c)
def both (L U : α → Col) : Seven α :=
  fun a b c d e f g => R L a b c d * R U d e f g

lemma closeR (L : α → Col) (a b c d e : α) :
    R L b c d e + R L a c d e + R L a b d e + R L a b c e = R L a b c d := by
  let t := fun a b c => hit (L a) (L b) (L c)
  let v := t a b e + t a c e + t a d e + t b c e + t b d e + t c d e
  calc
    _ = R L a b c d + (v+v) := by
      simp only [R,full_faces,v,t]
      abel
    _ = _ := by rw [twice,add_zero]

lemma reform (a b c : Duo) : prism a b c =
    hit a.1 b.1 c.1 + hit a.2 b.2 c.2 + cobound bridge a b c := by
  rw [prism_faces,add_assoc,twice,add_zero]

lemma changeP (L K : α → Col) (a b c d : α) :
    P L K b c d + P L K a c d + P L K a b d + P L K a b c =
      R L a b c d + R K a b c d := by
  let t := fun a b => bridge (L a,K a) (L b,K b)
  let v := t a b + t a c + t a d + t b c + t b d + t c d
  calc
    _ = R L a b c d + R K a b c d + (v+v) := by
      simp only [R,P,reform,full_faces,cobound,v,t]
      abel
    _ = _ := by rw [twice,add_zero]

def leftP (L K U : α → Col) : Six α :=
  fun a b c d e f => P L K a b c * R U c d e f
def rightP (L U V : α → Col) : Six α :=
  fun a b c d e f => R L a b c d * P U V d e f

lemma leftChange (L K U : α → Col) :
    boundary (leftP L K U) = both L U + both K U := by
  funext a b c d e f g
  simp only [boundary,drop0,drop1,drop2,drop3,drop4,drop5,drop6,leftP,both,Pi.add_apply]
  calc
    _ = (P L K b c d + P L K a c d + P L K a b d) * R U d e f g +
        P L K a b c * (R U c e f g + R U c d f g + R U c d e g + R U c d e f) := by
          simp only [add_mul,mul_add,add_assoc]
    _ = _ := by
      have q : R U c e f g + R U c d f g + R U c d e g + R U c d e f = R U d e f g := by
        rw [← closeR U c d e f g]
        let v := R U c e f g + R U c d f g + R U c d e g
        calc
          _ = R U d e f g + (v+v) := by unfold v; abel
          _ = _ := by rw [twice,add_zero]
      rw [q,← add_mul,changeP,add_mul]

lemma rightChange (L U V : α → Col) :
    boundary (rightP L U V) = both L U + both L V := by
  funext a b c d e f g
  simp only [boundary,drop0,drop1,drop2,drop3,drop4,drop5,drop6,rightP,both,Pi.add_apply]
  rw [← add_mul,← add_mul,← add_mul,closeR,← mul_add,← mul_add,← mul_add,changeP,mul_add]

lemma stayR {L : B n → Col} (h : Paints L) (g : Col) {a b c d : B n}
    (ha : Live a) (hb : Live b) (hc : Live c) (hd : Live d) :
    R L (shift g a) (shift g b) (shift g c) (shift g d) = R L a b c d := by
  simp only [R,h g _ ha,h g _ hb,h g _ hc,h g _ hd,full_map (move g) (perm g).injective]

lemma stayP {L K : B n → Col} (h : Paints L) (k : Paints K) (g : Col) {a b c : B n}
    (ha : Live a) (hb : Live b) (hc : Live c) :
    P L K (shift g a) (shift g b) (shift g c) = P L K a b c := by
  rw [P,h g _ ha,h g _ hb,h g _ hc,k g _ ha,k g _ hb,k g _ hc]
  exact prism_map (move g) (perm g).injective (L a,K a) (L b,K b) (L c,K c)

lemma eqZero {x y : Bit} (h : x+y = 0) : x = y := by
  have k := congrArg (fun b => b+y) h
  simpa only [add_assoc,twice,add_zero,zero_add] using k

theorem invariant {L K U V : B n → Col} (l : Paints L) (k : Paints K)
    (u : Paints U) (v : Paints V) : total (both L U) = total (both K V) := by
  trans total (both K U)
  · apply eqZero
    rw [← total_add,← leftChange]
    apply cancelBoundary
    intro g a b c d e f ha hb hc hd he hf
    simp only [leftP,stayP l k g ha hb hc,stayR u g hc hd he hf]
  apply eqZero
  rw [← total_add,← rightChange]
  apply cancelBoundary
  intro g a b c d e f ha hb hc hd he hf
  simp only [rightP,stayR k g ha hb hc hd,stayP u v g hd he hf]


def active (p : B n) := univ.filter fun i => p i ≠ none
def refColor (p : B n) : Col :=
  if h : (active p).Nonempty then (p ((active p).min' h)).getD 0 else 0

lemma ref_eq (p : B n) (i : Item n) (x : Col) (hi : p i = some x)
    (early : ∀ j < i, p j = none) : refColor p = x := by
  have hi' : i ∈ active p := by simp [active,hi]
  have h : (active p).Nonempty := ⟨i,hi'⟩
  have eq : (active p).min' h = i := by
    apply le_antisymm (min'_le _ _ hi')
    by_contra! lt
    have k := (mem_filter.mp (min'_mem _ h)).2
    exact k (early _ lt)
  rw [refColor,dif_pos h,eq,hi]
  rfl

theorem refPaints : Paints (refColor (n:=n)) := by
  intro g p hp
  obtain ⟨j,hj⟩ := hp
  have h : (active p).Nonempty := ⟨j,by simp [active,hj]⟩
  let i := (active p).min' h
  have early (k : Item n) (lt : k < i) : p k = none := by
    by_contra ne
    exact (not_le.mpr lt) (min'_le (active p) k (by simp [active,ne]))
  have hi : p i ≠ none := (mem_filter.mp (min'_mem _ h)).2
  obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp hi
  rw [ref_eq p i x hx early]
  apply ref_eq _ i
  · simp [shift,hx]
  intro k hk
  simp [shift,early _ hk]

def IsNext (S : Finset (Item n)) (i : Item n) := i ∉ S ∧ ∀ j < i, j ∈ S

lemma nextColor (F : Pos n) (S : Finset (Item n)) (i : Item n) (hi : IsNext S i) :
    refColor (mark F S) = F i := by
  apply ref_eq _ i
  · simp [mark,hi.1]
  intro k hk
  simp [mark,hi.2 k hk]

lemma forced {F : Pos n} {S : Finset (Item n)} {a : Item n} (i : Item n)
    (hi : IsNext S i) (ne : refColor (mark F S) ≠ refColor (mark F (insert a S))) :
    a = i := by
  by_contra na
  have hi' : IsNext (insert a S) i :=
    ⟨by simp [Ne.symm na,hi.1],fun j hj => mem_insert_of_mem (hi.2 j hj)⟩
  exact ne ((nextColor F S i hi).trans (nextColor F _ i hi').symm)

def ix (n : ℕ) (i : Fin 7) : Item n := ⟨i, by omega⟩
lemma nxt0 (n : ℕ) : IsNext ∅ (ix n 0) := by simp [IsNext,ix]
lemma nxt1 (n : ℕ) : IsNext {ix n 0} (ix n 1) := by
  simp only [IsNext,ix,mem_insert,mem_singleton,Fin.ext_iff,Fin.lt_def]
  constructor <;> intros <;> omega
lemma nxt2 (n : ℕ) : IsNext {ix n 1,ix n 0} (ix n 2) := by
  simp only [IsNext,ix,mem_insert,mem_singleton,Fin.ext_iff,Fin.lt_def]
  constructor <;> intros <;> omega
lemma nxt3 (n : ℕ) : IsNext {ix n 2,ix n 1,ix n 0} (ix n 3) := by
  simp only [IsNext,ix,mem_insert,mem_singleton,Fin.ext_iff,Fin.lt_def]
  constructor <;> intros <;> omega
lemma nxt4 (n : ℕ) : IsNext {ix n 3,ix n 2,ix n 1,ix n 0} (ix n 4) := by
  simp only [IsNext,ix,mem_insert,mem_singleton,Fin.ext_iff,Fin.lt_def]
  constructor <;> intros <;> omega
lemma nxt5 (n : ℕ) : IsNext {ix n 4,ix n 3,ix n 2,ix n 1,ix n 0} (ix n 5) := by
  simp only [IsNext,ix,mem_insert,mem_singleton,Fin.ext_iff,Fin.lt_def]
  constructor <;> intros <;> omega
lemma nxt6 (n : ℕ) : IsNext {ix n 5,ix n 4,ix n 3,ix n 2,ix n 1,ix n 0} (ix n 6) := by
  simp only [IsNext,ix,mem_insert,mem_singleton,Fin.ext_iff,Fin.lt_def]
  constructor <;> intros <;> omega

lemma needed (a b c d e f : Item n) (F : Pos n)
    (h : slot (both refColor refColor) a b c d e f F ≠ 0) :
    a = ix n 0 ∧ b = ix n 1 ∧ c = ix n 2 ∧ d = ix n 3 ∧ e = ix n 4 ∧ f = ix n 5 := by
  unfold slot both R at h
  obtain ⟨t,_⟩ := mul_ne_zero_iff.mp h
  obtain ⟨l,u⟩ := mul_ne_zero_iff.mp t
  obtain ⟨_,p,q,r⟩ := one_of_full _ _ _ _ l
  obtain ⟨_,s,t',v⟩ := one_of_full _ _ _ _ u
  have ma : a = ix n 0 := forced _ (nxt0 n) p
  subst a
  have mb : b = ix n 1 := forced _ (nxt1 n) q
  subst b
  have mc : c = ix n 2 := forced _ (nxt2 n) r
  subst c
  have md : d = ix n 3 := forced _ (nxt3 n) s
  subst d
  have me : e = ix n 4 := forced _ (nxt4 n) t'
  subst e
  have mf : f = ix n 5 := forced _ (nxt5 n) v
  exact ⟨rfl,rfl,rfl,rfl,rfl,mf⟩

lemma baseMass (a b c d e f : Item n) :
    mass (both refColor refColor) a b c d e f =
      if a = ix n 0 ∧ b = ix n 1 ∧ c = ix n 2 ∧ d = ix n 3 ∧ e = ix n 4 ∧ f = ix n 5
      then 1 else 0 := by
  split
  · rename_i eq
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := eq
    let S : Finset (Item n) := {ix n 5,ix n 4,ix n 3,ix n 2,ix n 1,ix n 0}
    have card : S.card = 6 := by simp [S,ix,Fin.ext_iff]
    have eqS : S = initial 6 (n+7) := by
      ext j
      simp only [S,initial,ix,mem_insert,mem_singleton,mem_filter,mem_univ,true_and,Fin.ext_iff]
      omega
    have k (F : Pos n) :
        slot (both refColor refColor) (ix n 0) (ix n 1) (ix n 2) (ix n 3) (ix n 4) (ix n 5) F =
          test F * coeff F (initial 6 (n+7)) := by
      unfold slot both R
      rw [nextColor F _ _ (nxt0 n), nextColor F _ _ (nxt1 n), nextColor F _ _ (nxt2 n),
        nextColor F _ _ (nxt3 n), nextColor F _ _ (nxt4 n), nextColor F _ _ (nxt5 n),
        nextColor F _ _ (nxt6 n),weight,if_pos card,← eqS]
      rfl
    simp only [mass,pin,k]
    exact detect n
  rename_i no
  have k (F : Pos n) : slot (both refColor refColor) a b c d e f F = 0 := by
    by_contra h
    exact no (needed _ _ _ _ _ _ _ h)
  simp only [mass,pin,k,ite_self,sum_const_zero]

lemma totalRef (n : ℕ) : total (both (refColor (n:=n)) refColor) = 1 := by
  simp only [total,baseMass,ite_and,sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,if_true]

theorem evaluate {L U : B n → Col} (l : Paints L) (u : Paints U) :
    total (both L U) = 1 := by
  rw [invariant l refPaints u refPaints,totalRef]

end EfTests


namespace EfTests
open EfCycle EfBox Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000

variable {n : ℕ} {α : Type}

/-- Count all six erasure orders of a fixed triple. -/
def orders (h : Triple α) (a b c : α) : Bit :=
  h a b c + h a c b + h b a c + h b c a + h c a b + h c b a

lemma groupOrders (h : Triple (Item n))
    (ha : ∀ a b, h a a b = 0) (hb : ∀ a b, h a b a = 0) (hc : ∀ a b, h b a a = 0)
    (tot : ∑ a, ∑ b, ∑ c, h a b c ≠ 0) : ∃ a b c, orders h a b c ≠ 0 := by
  let rot := fun a b c => h a b c + h b c a + h c a b
  have eq : ∑ a, ∑ b, ∑ c, rot a b c = ∑ a, ∑ b, ∑ c, h a b c := by
    simp only [rot,sum_add_distrib]
    rw [← sum_comm_cycle (f:=h),sum_comm_cycle (f:=fun a b c => h c a b),twice,zero_add]
  by_contra! no
  apply tot
  rw [← eq]
  apply swapSum
  · intro a b
    apply sum_congr rfl
    intro c _
    apply eqZero
    calc
      _ = orders h a b c := by unfold rot orders; abel
      _ = 0 := no a b c
  intro a
  simp only [rot,ha,hb,hc,add_zero,sum_const_zero]

lemma expand (i : Item n) (h : Pos n → Bit) :
    ∑ F, h F = ∑ F, if F i = 0 then ∑ x, h (Function.update F i x) else 0 := by
  apply eqZero
  rw [← sum_add_distrib]
  apply lineCancel i
  intro F
  simp only [sum_add_distrib,Function.update_self,Function.update_idem,
    sum_ite_eq',mem_univ,if_true,twice]

def fill (F : Pos n) (a b c : Item n) (x y z : Col) : Pos n :=
  Function.update (Function.update (Function.update F a x) b y) c z

lemma fiber (h : Pos n → Bit) (a b c : Item n) (ab : b ≠ a) (ac : c ≠ a) (bc : c ≠ b)
    (hn : ∑ F, h F ≠ 0) : ∃ F, ∑ x, ∑ y, ∑ z, h (fill F a b c x y z) ≠ 0 := by
  by_contra! no
  unfold fill at no
  apply hn
  rw [expand c,expand b,expand a]
  simp only [Function.update_of_ne ab,Function.update_of_ne ac,Function.update_of_ne bc,
    sum_ite_irrel,no,ite_self,sum_const_zero]

def lowerStep (L : B n → Col) (F : Pos n) (a b c : Item n) :=
  R L (mark F ∅) (mark F {a}) (mark F {b,a}) (mark F {c,b,a})
def lower (L : B n → Col) (F : Pos n) (a b c : Item n) := orders (lowerStep L F) a b c
def upper (U : B n → Col) (F : Pos n) (a b c d e f : Item n) :=
  R U (mark F {c,b,a}) (mark F {d,c,b,a}) (mark F {e,d,c,b,a}) (mark F {f,e,d,c,b,a})
def group (L U : B n → Col) (a b c d e f : Item n) (F : Pos n) :=
  lower L F a b c * upper U F a b c d e f * weight F {f,e,d,c,b,a}

lemma grouped (L U : B n → Col) (a b c d e f : Item n) :
    orders (fun i j k => mass (both L U) i j k d e f) a b c =
      pin 0 (group L U a b c d e f) := by
  have h1 : ({b,c,a} : Finset (Item n)) = {c,b,a} := by ext; simp; tauto
  have h2 : ({c,a,b} : Finset (Item n)) = {c,b,a} := by ext; simp; tauto
  have h3 : ({a,c,b} : Finset (Item n)) = {c,b,a} := by ext; simp; tauto
  have h4 : ({b,a,c} : Finset (Item n)) = {c,b,a} := by ext; simp; tauto
  have h5 : ({a,b,c} : Finset (Item n)) = {c,b,a} := by ext; simp; tauto
  simp only [orders,mass,pin,slot,both,group,lower,lowerStep,upper,h1,h2,h3,h4,h5,
    add_mul,splitIte,sum_add_distrib]

lemma grouped_ne {L U : B n → Col} (l : Paints L) (u : Paints U) :
    ∃ a b c d e f, pin 0 (group L U a b c d e f) ≠ 0 := by
  let h := fun a b c => ∑ d, ∑ e, ∑ f, mass (both L U) a b c d e f
  have ha (a b) : h a a b = 0 := by
    simp only [h,mass,pin,slot,pair_eq_singleton,weight_five,mul_zero,ite_self,sum_const_zero]
  have hb (a b) : h a b a = 0 := by
    have eq : ({a,b,a} : Finset (Item n)) = {a,b} := by ext; simp; tauto
    simp only [h,mass,pin,slot,eq,weight_five,mul_zero,ite_self,sum_const_zero]
  have hc (a b) : h b a a = 0 := by
    simp only [h,mass,pin,slot,insert_idem,weight_five,mul_zero,ite_self,sum_const_zero]
  have hn : ∑ a, ∑ b, ∑ c, h a b c ≠ 0 := by
    change total (both L U) ≠ 0
    rw [evaluate l u]
    exact one_ne_zero
  obtain ⟨a,b,c,k⟩ := groupOrders h ha hb hc hn
  have good : ∑ d, ∑ e, ∑ f, pin 0 (group L U a b c d e f) ≠ 0 := by
    simpa only [← grouped,orders,sum_add_distrib,h] using k
  obtain ⟨d,_,kd⟩ := exists_ne_zero_of_sum_ne_zero good
  obtain ⟨e,_,ke⟩ := exists_ne_zero_of_sum_ne_zero kd
  obtain ⟨f,_,kf⟩ := exists_ne_zero_of_sum_ne_zero ke
  exact ⟨a,b,c,d,e,f,kf⟩

lemma step_shift {L : B n → Col} (l : Paints L) (g : Col) (F : Pos n) (a b c : Item n) :
    lowerStep L (move g ∘ F) a b c = lowerStep L F a b c := by
  simp only [lowerStep,mark_shift]
  apply stayR l
  · exact liveMark F (by simp)
  · exact liveMark F (by simp)
  · exact liveMark F (card_le_two.trans (by decide))
  exact liveMark F (card_le_three.trans (by decide))

lemma upper_shift {U : B n → Col} (u : Paints U) (g : Col) (F : Pos n)
    (a b c d e f : Item n) : upper U (move g ∘ F) a b c d e f = upper U F a b c d e f := by
  simp only [upper,mark_shift]
  apply stayR u
  · exact liveMark F (card_le_three.trans (by decide))
  · exact liveMark F (card_le_four.trans (by decide))
  · exact liveMark F (card_le_five.trans (by decide))
  exact liveMark F card_le_six

lemma group_shift {L U : B n → Col} (l : Paints L) (u : Paints U) (a b c d e f : Item n)
    (g : Col) (F : Pos n) :
    group L U a b c d e f (move g ∘ F) = group L U a b c d e f F := by
  simp only [group,lower,orders,step_shift l,upper_shift u,weight_shift]

lemma mark_fill (F : Pos n) (a b c : Item n) (S : Finset (Item n))
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (x y z : Col) :
    mark (fill F a b c x y z) S = mark F S := by
  rw [fill,mark_update _ c S hc,mark_update _ b S hb,mark_update _ a S ha]

lemma upper_fill (U : B n → Col) (F : Pos n) (a b c d e f : Item n) (x y z : Col) :
    upper U (fill F a b c x y z) a b c d e f = upper U F a b c d e f := by
  simp only [upper,mark_fill F a b c {c,b,a} (by simp) (by simp) (by simp),
    mark_fill F a b c {d,c,b,a} (by simp) (by simp) (by simp),
    mark_fill F a b c {e,d,c,b,a} (by simp) (by simp) (by simp),
    mark_fill F a b c {f,e,d,c,b,a} (by simp) (by simp) (by simp)]

lemma fill_fill (F : Pos n) (a b c : Item n) (x y z s t u : Col) :
    fill (fill F a b c x y z) a b c s t u = fill F a b c s t u := by
  funext i
  simp only [fill,Function.update_apply]
  split_ifs <;> rfl

lemma lowerDistinct {a b c d e f : Item n}
    (card : ({f,e,d,c,b,a} : Finset (Item n)).card = 6) :
    c ≠ b ∧ c ≠ a ∧ b ≠ a := by
  apply card_triple_eq_three_iff.mp
  have h1 := card_insert_le f ({e,d,c,b,a} : Finset (Item n))
  have h2 := card_insert_le e ({d,c,b,a} : Finset (Item n))
  have h3 := card_insert_le d ({c,b,a} : Finset (Item n))
  have h4 : ({c,b,a} : Finset (Item n)).card ≤ 3 := card_le_three
  omega

def C (F : Pos n) (a b c d e f : Item n) (x y z : Col) :=
  coeff (fill F a b c x y z) {f,e,d,c,b,a}

lemma lines (F : Pos n) (a b c d e f : Item n)
    (card : ({f,e,d,c,b,a} : Finset (Item n)).card = 6) :
    (∀ y z, ∑ x, C F a b c d e f x y z = 0) ∧
    (∀ x z, ∑ y, C F a b c d e f x y z = 0) ∧
    (∀ x y, ∑ z, C F a b c d e f x y z = 0) := by
  obtain ⟨cb,ca,ba⟩ := lowerDistinct card
  refine ⟨?_,?_,?_⟩
  · intro y z
    have moveX (x : Col) : fill F a b c x y z = Function.update (Function.update (Function.update F b y) c z) a x := by
      rw [fill,Function.update_comm ba.symm,Function.update_comm ca.symm]
    simp only [C,moveX]
    exact lineSum _ _ a (by simp)
  · intro x z
    have moveY (y : Col) : fill F a b c x y z = Function.update (Function.update (Function.update F a x) c z) b y := by
      rw [fill,Function.update_comm cb.symm]
    simp only [C,moveY]
    exact lineSum _ _ b (by simp)
  intro x y
  exact lineSum (Function.update (Function.update F a x) b y) {f,e,d,c,b,a} c (by simp)

def oddLower (L : B n → Col) (F : Pos n) (a b c d e f : Item n) :=
  ∑ x, ∑ y, ∑ z, C F a b c d e f x y z * lower L (fill F a b c x y z) a b c

lemma liftOdd (L : B n → Col) (F : Pos n) (a b c d e f : Item n)
    (h : oddLower L F a b c d e f ≠ 0) :
    ∃ x y z, coeff (fill F a b c x y z) {f,e,d,c,b,a} ≠ 0 ∧
      oddLower L (fill F a b c x y z) a b c d e f ≠ 0 := by
  have t := h
  unfold oddLower at t
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero t
  obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero hy
  refine ⟨x,y,z,(mul_ne_zero_iff.mp hz).1,?_⟩
  simpa only [oddLower,C,fill_fill] using h

lemma factor (L U : B n → Col) (F : Pos n) (a b c d e f : Item n)
    (card : ({f,e,d,c,b,a} : Finset (Item n)).card = 6) :
    ∑ x, ∑ y, ∑ z, group L U a b c d e f (fill F a b c x y z) =
      oddLower L F a b c d e f * upper U F a b c d e f := by
  simp only [group,upper_fill,weight,if_pos card,oddLower,C,sum_mul]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  apply sum_congr rfl; intro z _
  rw [mul_comm _ (coeff _ _),← mul_assoc]

/-- Equivariant colorings on consecutive three-step blocks admit a common
joining board. The upper erasure flag is rainbow and the lower placement
count, over all six orders with coefficients even on each axis line, is odd. -/
theorem simultaneous {L U : B n → Col} (l : Paints L) (u : Paints U) :
    ∃ (a b c d e f : Item n) (F : Pos n),
      ({f,e,d,c,b,a} : Finset (Item n)).card = 6 ∧
      coeff F {f,e,d,c,b,a} ≠ 0 ∧
      upper U F a b c d e f = 1 ∧
      oddLower L F a b c d e f ≠ 0 := by
  obtain ⟨a,b,c,d,e,f,h⟩ := grouped_ne l u
  have card : ({f,e,d,c,b,a} : Finset (Item n)).card = 6 := by
    by_contra no
    apply h
    simp only [pin,group,weight,if_neg no,mul_zero,ite_self,sum_const_zero]
  obtain ⟨cb,ca,ba⟩ := lowerDistinct card
  obtain ⟨j,hj⟩ := fresh ({f,e,d,c,b,a} : Finset (Item n)) card.le
  have ja : j ≠ a := by intro eq; subst j; simp at hj
  have jb : j ≠ b := by intro eq; subst j; simp at hj
  have jc : j ≠ c := by intro eq; subst j; simp at hj
  rw [repin 0 j _ (group_shift l u a b c d e f),pin] at h
  obtain ⟨F,hF⟩ := fiber _ a b c ba ca cb h
  have pinEq (x y z : Col) : fill F a b c x y z j = F j := by
    simp only [fill,Function.update_of_ne ja,Function.update_of_ne jb,Function.update_of_ne jc]
  simp only [pinEq,sum_ite_irrel,sum_const_zero,factor L U F a b c d e f card] at hF
  have ne : oddLower L F a b c d e f * upper U F a b c d e f ≠ 0 := by
    split at hF
    · exact hF
    exact (hF rfl).elim
  obtain ⟨lo,up⟩ := mul_ne_zero_iff.mp ne
  obtain ⟨x,y,z,ok,k⟩ := liftOdd L F a b c d e f lo
  refine ⟨a,b,c,d,e,f,fill F a b c x y z,card,ok,?_,k⟩
  rw [upper_fill]
  unfold upper R at up ⊢
  exact (one_of_full _ _ _ _ up).1

end EfTests

open EfBox EfCycle EfTests Finset

theorem ef1_four_two_erasure_flags (n : ℕ) (L U : B n → Col)
    (l : Paints L) (u : Paints U) :
    ∃ (a b c d e f : Item n) (F : Pos n),
      ({f,e,d,c,b,a} : Finset (Item n)).card = 6 ∧
      coeff F {f,e,d,c,b,a} ≠ 0 ∧
      upper U F a b c d e f = 1 ∧
      oddLower L F a b c d e f ≠ 0 := by
  exact simultaneous l u
