import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440PinnedTourParity
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.M

/-!
# op3440_link_signature_exchange

Topic: graphs   Node: 814e746f8479

Provenance: helper lemma. OP-3440 campaign, arXiv:2612.14683, Section 2. Link constraints on complementary tours for op3440_detour_cummerbund_common_vertices. Uses the incident-edge parity result in Cycles and edge colourings, Theorem 2.1, https://www.dpmms.cam.ac.uk/~agt2/HC.pdf.

Take a finite incidence system with two edges per vertex on average in the sense that there are twice as many edges as vertices, each edge having two distinct endpoints, and at least two vertices. Pin two edges at a root to their respective Boolean colors. A pair means a coloring with two edges of each color per vertex, respecting the pins, such that the map reading both pinned bits and all nonroot per-color incident sums of edge bits is injective over the two-element field. Suppose a pair D is uniquely specified among such pairs by the answers to a finite family of questions asking whether two edges have equal colors. Then there is a nonempty subfamily with the following property. For each selected question insert a new vertex at which both edges are subdivided. In any such refinement with the stipulated incidence and projection conditions there is a pinned pair changing color across at least one subdivision. Concretely, the refined edges project onto the old edges, bijectively on incidences at each old vertex, with the pins preserved. The four incidences of each new vertex project twice each to its two distinct queried edges, and any binary labeling constant across every such subdivision descends to the original edges. Each refined edge has two endpoints and the number of refined edges is twice the new vertex count.
-/

set_option maxHeartbeats 3000000
namespace OP3440.Shade
open Finset
variable {V E L : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    [DecidableEq L] {I : V → Finset E} {r : V} {p : Bool → E}

def divides (a b : L → E) (S : Finset L) (A : E → Bool) : Prop :=
  ∀ l ∈ S, A (a l) ≠ A (b l)

open scoped Classical in
noncomputable def mass (I : V → Finset E) (r : V) (p : Bool → E) (a b : L → E)
    (S : Finset L) : ZMod 2 :=
  ∑ A : E → Bool, if Shade.pair I r p A ∧ divides a b S A then 1 else 0

def agree (a b : L → E) (U : Finset L) (A D : E → Bool) : Prop :=
  ∀ l ∈ U, (A (a l) = A (b l) ↔ D (a l) = D (b l))

lemma isolate (a b : L → E) (U : Finset L) (D : E → Bool)
    (hp : Shade.pair I r p D)
    (hu : ∀ A, Shade.pair I r p A → agree a b U A D → A = D) :
    ∃ S ⊆ U, mass I r p a b S = 1 := by
  classical
  let ok (S T : Finset L) (A : E → Bool) :=
    Shade.pair I r p A ∧ divides a b S A ∧ agree a b T A D
  let weight (S T : Finset L) := ∑ A, if ok S T A then (1 : ZMod 2) else 0
  have move (T : Finset L) (hT : T ⊆ U) :
      ∀ S ⊆ U, weight S T = 1 → ∃ S ⊆ U, mass I r p a b S = 1 := by
    induction T using Finset.induction_on with
    | empty =>
      intro S hs hw
      exact ⟨S,hs,by simpa [weight,mass,ok,agree] using hw⟩
    | @insert x T hx ih =>
      intro S hs hw
      have ins := insert_subset_iff.mp hT
      have hn : insert x S ⊆ U := insert_subset_iff.mpr ⟨ins.1,hs⟩
      by_cases he : D (a x) = D (b x)
      · have eq : weight S (insert x T) + weight (insert x S) T = weight S T := by
          unfold weight
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro A _
          by_cases h : A (a x) = A (b x) <;> simp [ok,divides,agree,he,h,and_assoc] <;> congr 1
        rw [hw] at eq
        rcases (by decide : ∀ w : ZMod 2, w = 0 ∨ w = 1) (weight (insert x S) T) with h|h
        · rw [h,add_zero] at eq
          exact ih ins.2 S hs eq.symm
        exact ih ins.2 _ hn h
      have eq : weight S (insert x T) = weight (insert x S) T := by
        unfold weight
        apply sum_congr rfl
        intro A _
        by_cases h : A (a x) = A (b x) <;> simp [ok,divides,agree,he,h,and_assoc] <;> congr 1
      exact ih ins.2 _ hn (eq.symm.trans hw)
  apply move U (Subset.refl _) ∅ (empty_subset _)
  unfold weight
  rw [sum_eq_single_of_mem D (mem_univ _)]
  · simp [ok,hp,divides,agree]
  intro A _ hn
  exact if_neg (fun h => hn (hu A h.1 h.2.2))
end OP3440.Shade

namespace OP3440.Shade
open Finset
variable {V E L F : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]
  {I : V → Finset E} {J : V ⊕ L → Finset F}
  {r : V} {p : Bool → E} {q : Bool → F} {a b : L → E} {π : F → E}

structure Divide (I : V → Finset E) (J : V ⊕ L → Finset F)
    (p : Bool → E) (q : Bool → F) (a b : L → E) (π : F → E) : Prop where
  pin : ∀ d, π (q d) = p d
  onto : Function.Surjective π
  image : ∀ v, (J (.inl v)).image π = I v
  inj : ∀ v, Set.InjOn π ↑(J (.inl v))
  diff : ∀ l, a l ≠ b l
  four : ∀ l, (J (.inr l)).card = 4
  double : ∀ l e, e = a l ∨ e = b l → ((J (.inr l)).filter fun z => π z = e).card = 2
  labels : ∀ l, ∀ z ∈ J (.inr l), π z = a l ∨ π z = b l
  chain : ∀ B : F → ZMod 2, (∀ l, ∀ x ∈ J (.inr l), ∀ y ∈ J (.inr l),
      π x = π y → B x = B y) → ∃ C : E → ZMod 2, B = C ∘ π

lemma orig (h : Divide I J p q a b π) (A : E → Bool) (v : V) (d : Bool) :
    (atColor J (A ∘ π) (.inl v) d).image π = atColor I A v d := by
  rw [atColor,atColor,← h.image v,filter_image]
  rfl

lemma orig_count (h : Divide I J p q a b π) (A : E → Bool) (v : V) (d : Bool) :
    (atColor J (A ∘ π) (.inl v) d).card = (atColor I A v d).card := by
  rw [← orig h A v d,card_image_of_injOn]
  exact (h.inj v).mono (show (atColor J (A ∘ π) (.inl v) d : Set F) ⊆ ↑(J (.inl v))
    from fun _ hx => (mem_filter.mp hx).1)

lemma new_part (h : Divide I J p q a b π) {A : E → Bool} (ha : divides a b univ A)
    (l : L) (d : Bool) :
    ∃ e, (e = a l ∨ e = b l) ∧ atColor J (A ∘ π) (.inr l) d =
      (J (.inr l)).filter fun z => π z = e := by
  have hd := ha l (mem_univ _)
  by_cases he : A (a l) = d
  · refine ⟨a l,.inl rfl,?_⟩
    apply filter_congr
    intro z hz
    have hn : A (b l) ≠ d := hd.symm.trans_eq he
    rcases h.labels _ _ hz with h1|h1 <;> simp [h1,he,hn,(h.diff l).symm]
  have hn : A (b l) = d := (by decide : ∀ x y d : Bool, x ≠ y → x ≠ d → y = d) _ _ _ hd he
  refine ⟨b l,.inr rfl,?_⟩
  apply filter_congr
  intro z hz
  rcases h.labels _ _ hz with h1|h1 <;> simp [h1,he,hn,h.diff l]
end OP3440.Shade

namespace OP3440.Shade
open Finset
variable {V E L F : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]
  {I : V → Finset E} {J : V ⊕ L → Finset F}
  {r : V} {p : Bool → E} {q : Bool → F} {a b : L → E} {π : F → E}

lemma good_lift (h : Divide I J p q a b π) (A : E → Bool) :
    balanced J q (A ∘ π) ↔ balanced I p A ∧ divides a b univ A := by
  constructor
  · rintro ⟨hk,hc⟩
    refine ⟨⟨fun d => by rw [← h.pin d]; exact hk d,fun v d => ?_⟩,?_⟩
    · rw [← orig_count h]
      exact hc _ _
    intro l _ he
    have hall : atColor J (A ∘ π) (.inr l) (A (a l)) = J (.inr l) := by
      apply filter_eq_self.mpr
      intro e he'
      rcases h.labels _ _ he' with hz|hz <;> simp [hz,he]
    have hh := hc (.inr l) (A (a l))
    rw [hall,h.four] at hh
    contradiction
  rintro ⟨⟨hk,hc⟩,hs⟩
  refine ⟨fun d => by simp [h.pin,hk],?_⟩
  rintro (v|l) d
  · rw [orig_count h]; exact hc _ _
  obtain ⟨e,he,he'⟩ := new_part h hs l d
  rw [he']
  exact h.double _ _ he

lemma zero_eq (I : V → Finset E) (r : V) (p : Bool → E) (A : E → Bool) (B : E → ZMod 2) :
    matrix I r p A B = 0 ↔
    (∀ v, v ≠ r → ∀ d, (∑ e ∈ atColor I A v d, B e) = 0) ∧ (∀ d, B (p d) = 0) := by
  constructor
  · exact fun h => ⟨fun v hv d => congrFun h (.inl (⟨v,hv⟩,d)),fun d => congrFun h (.inr d)⟩
  rintro ⟨h,h'⟩
  funext i
  rcases i with ⟨v,d⟩|d
  · exact h _ v.2 d
  exact h' d

lemma kernel (I : V → Finset E) (r : V) (p : Bool → E) (A : E → Bool) :
    Function.Injective (matrix I r p A) ↔ ∀ B, matrix I r p A B = 0 → B = 0 := by
  constructor
  · intro h B hB
    apply h
    rw [hB]
    exact ((zero_eq _ _ _ _ _).mpr ⟨by simp,by simp⟩).symm
  intro h B D hBD
  have he : B+D = 0 := by
    apply h
    rw [mat_sum,hBD]
    exact funext (fun _ => two_add _)
  exact add_right_cancel (show B+D=D+D from he.trans (funext (fun _ => two_add _)).symm)

lemma lift_zero (h : Divide I J p q a b π) {A : E → Bool} (ha : divides a b univ A)
    (B : E → ZMod 2) :
    matrix J (.inl r) q (A ∘ π) (B ∘ π) = 0 ↔ matrix I r p A B = 0 := by
  have orig_sum (v : V) (d : Bool) :
      (∑ z ∈ atColor J (A ∘ π) (.inl v) d, (B ∘ π) z) = ∑ e ∈ atColor I A v d, B e := by
    rw [← orig h A v d,sum_image]
    · rfl
    exact (h.inj v).mono (show (atColor J (A ∘ π) (.inl v) d : Set F) ⊆ ↑(J (.inl v))
      from fun _ hx => (mem_filter.mp hx).1)
  rw [zero_eq,zero_eq]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨fun v hv d => (orig_sum v d).symm.trans (h1 _ (by simpa using hv) d),
      fun d => by rw [← h.pin d]; exact h2 d⟩
  rintro ⟨h1,h2⟩
  refine ⟨?_,fun d => by simp [h.pin,h2]⟩
  rintro (v|l) hn d
  · rw [orig_sum]
    exact h1 v (by simpa using hn) d
  obtain ⟨e,he,hz⟩ := new_part h ha l d
  rw [hz]
  have eq (z : F) (hz : z ∈ (J (.inr l)).filter fun w => π w = e) : (B ∘ π) z = B e :=
    congrArg B (mem_filter.mp hz).2
  rw [sum_congr rfl eq,sum_const,h.double _ _ he,two_nsmul,two_add]

lemma pull_zero (h : Divide I J p q a b π) {A : E → Bool} (ha : balanced J q (A ∘ π))
    {B : F → ZMod 2} (hb : matrix J (.inl r) q (A ∘ π) B = 0) :
    ∃ C, B = C ∘ π := by
  apply h.chain
  intro l x hx y hy he
  by_cases hxy : x = y
  · rw [hxy]
  let d := A (π x)
  have hs : atColor J (A ∘ π) (.inr l) d = {x,y} := by
    symm
    apply eq_of_subset_of_card_le
    · rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_filter.mpr ⟨hx,rfl⟩,mem_filter.mpr ⟨hy,congrArg A he.symm⟩⟩
    rw [ha.2,card_pair hxy]
  have hu := ((zero_eq _ _ _ _ _).mp hb).1 (.inr l) (by simp) d
  rw [hs,sum_pair hxy] at hu
  exact add_right_cancel (hu.trans (two_add _).symm)

lemma project (h : Divide I J p q a b π) (A : E → Bool) :
    Shade.pair J (.inl r) q (A ∘ π) ↔ Shade.pair I r p A ∧ divides a b univ A := by
  constructor
  · rintro ⟨ha,hb⟩
    obtain ⟨hc,hd⟩ := (good_lift h A).mp ha
    refine ⟨⟨hc,(kernel _ _ _ _).mpr ?_⟩,hd⟩
    intro B hB
    have hz := (kernel _ _ _ _).mp hb _ ((lift_zero h hd B).mpr hB)
    funext e
    obtain ⟨x,rfl⟩ := h.onto e
    exact congrFun hz x
  rintro ⟨⟨ha,hb⟩,hd⟩
  have he := (good_lift h A).mpr ⟨ha,hd⟩
  refine ⟨he,(kernel _ _ _ _).mpr ?_⟩
  intro B hB
  obtain ⟨C,rfl⟩ := pull_zero h he hB
  have hz := (kernel _ _ _ _).mp hb C ((lift_zero h hd C).mp hB)
  rw [hz]; rfl

end OP3440.Shade

namespace OP3440.Shade
open Finset
variable {V E L F : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]
  {I : V → Finset E} {J : V ⊕ L → Finset F}
  {r : V} {p : Bool → E} {q : Bool → F} {a b : L → E} {π : F → E}

def linked (I : V → Finset E) (r : V) (p : Bool → E) (A : E → Bool) :=
  ∀ B : E → ZMod 2, (∀ v, v ≠ r → ∀ x ∈ I v, ∀ y ∈ I v, A x = A y → B x = B y) →
    ∀ e, B e = B (p (A e))

lemma tied_iff {A : E → Bool} (h : balanced I p A) : Function.Injective (matrix I r p A) ↔ linked I r p A := by
  rw [kernel]
  constructor
  · intro hin B he e
    let M (x) := B x + B (p (A x))
    have hzero : matrix I r p A M = 0 := by
      rw [zero_eq]
      refine ⟨?_,fun d => by simp only [M,h.1,two_add]⟩
      intro v hv d
      obtain ⟨x,y,hxy,hset⟩ := card_eq_two.mp (h.2 v d)
      have hx := mem_filter.mp (show x ∈ atColor I A v d by rw [hset]; simp)
      have hy := mem_filter.mp (show y ∈ atColor I A v d by rw [hset]; simp)
      have hm : M x = M y := by
        unfold M
        rw [he v hv _ hx.1 _ hy.1 (hx.2.trans hy.2.symm),hx.2,hy.2]
      rw [hset,sum_pair hxy,hm,two_add]
    have hm : B e + B (p (A e)) = 0 := congrFun (hin _ hzero) e
    exact add_right_cancel (hm.trans (two_add _).symm)
  intro hl B hB
  rw [zero_eq] at hB
  have eq (v) (hv : v ≠ r) (x) (hx : x ∈ I v) (y) (hy : y ∈ I v)
      (hc : A x = A y) : B x = B y := by
    by_cases hn : x = y
    · rw [hn]
    have hs : atColor I A v (A y) = {x,y} := by
      symm
      apply eq_of_subset_of_card_le
      · rw [insert_subset_iff,singleton_subset_iff]
        exact ⟨mem_filter.mpr ⟨hx,hc⟩,mem_filter.mpr ⟨hy,rfl⟩⟩
      rw [h.2,card_pair hn]
    have hz := hB.1 _ hv (A y)
    rw [hs,sum_pair hn] at hz
    exact add_right_cancel (hz.trans (two_add _).symm)
  exact funext (fun e => (hl _ eq e).trans (hB.2 _))

end OP3440.Shade

open Finset OP3440.Shade in
theorem op3440_link_signature_exchange {V E L : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] [DecidableEq L] (hV : 2 ≤ Fintype.card V)
    (hc : Fintype.card E = 2 * Fintype.card V)
    (I : V → Finset E) (hI : ∀ e, (univ.filter (fun v => e ∈ I v)).card = 2)
    (r : V) (p : Bool → E) (hp : ∀ b, p b ∈ I r)
    (a b : L → E) (U : Finset L) (D : E → Bool)
    (hD : OP3440.Shade.pair I r p D)
    (hu : ∀ A, OP3440.Shade.pair I r p A → agree a b U A D → A = D) :
    ∃ S ⊆ U, S.Nonempty ∧ ∀ (F : Type*) [Fintype F] [DecidableEq F]
      (J : V ⊕ ↥S → Finset F) (q : Bool → F) (π : F → E),
      Divide I J p q (fun l => a l.val) (fun l => b l.val) π →
      Fintype.card F = 2 * Fintype.card (V ⊕ ↥S) →
      (∀ e, (univ.filter (fun v => e ∈ J v)).card = 2) →
      (∀ d, q d ∈ J (.inl r)) →
      ∃ B : F → Bool, OP3440.Shade.pair J (.inl r) q B ∧
        ∃ l, ∃ x ∈ J (.inr l), ∃ y ∈ J (.inr l), π x = π y ∧ B x ≠ B y := by
  classical
  obtain ⟨S,hS,hw⟩ := isolate a b U D hD hu
  have hne : S.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at hw
    simp only [mass,divides,notMem_empty,false_implies,implies_true,and_true] at hw
    exact zero_ne_one ((op3440_pinned_tour_parity hV hc I hI r p hp).symm.trans hw)
  refine ⟨S,hS,hne,?_⟩
  intro F inst inst' J q π h hc' hI' hp'
  have hV' : 2 ≤ Fintype.card (V ⊕ ↥S) := by rw [Fintype.card_sum]; omega
  have hz := op3440_pinned_tour_parity hV' hc' J hI' (.inl r) q hp'
  by_contra! hno
  let T (A : E → Bool) := A ∘ π
  have hinj : Function.Injective T := fun A B hAB => by
    funext e
    obtain ⟨f,rfl⟩ := h.onto e
    exact congrFun hAB f
  have straight (B : F → Bool) (hb : OP3440.Shade.pair J (.inl r) q B) :
      B ∈ univ.image T := by
    let g (d : Bool) : ZMod 2 := if d then 1 else 0
    obtain ⟨C,hC⟩ := h.chain (g ∘ B) (fun l x hx y hy he =>
      congrArg g (hno B hb l x hx y hy he))
    refine mem_image.mpr ⟨fun e => decide (C e = 1),mem_univ _,?_⟩
    funext f
    have he : g (B f) = C (π f) := congrFun hC f
    change decide (C (π f) = 1) = B f
    rw [← he]
    cases B f <;> decide
  have hl (A : E → Bool) :
      OP3440.Shade.pair J (.inl r) q (T A) ↔ OP3440.Shade.pair I r p A ∧ divides a b S A := by
    rw [show T A = A ∘ π from rfl,project h]
    simp [divides]
  let m (B : F → Bool) : ZMod 2 := if OP3440.Shade.pair J (.inl r) q B then 1 else 0
  have equal : (∑ B, m B) = mass I r p a b S := by
    calc
      _ = ∑ B ∈ univ.image T, m B := by
        symm
        exact sum_subset (subset_univ _) (fun B _ hn => if_neg (fun hb => hn (straight B hb)))
      _ = _ := by
        rw [sum_image hinj.injOn]
        unfold mass
        apply sum_congr rfl
        intro A _
        simp only [m,hl]
  exact zero_ne_one (hz.symm.trans (equal.trans hw))
