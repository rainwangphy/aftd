import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourFourErasureFlags
import AFTD.Kb.GameTheoryEconomics.Ef1FourTwoErasureFlags
import AFTD.Kb.GameTheoryEconomics.Ef1FourCycleWeights
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity

/-!
# ef1_four_marker_swap_parity

Topic: fair_division   Node: 38e5a9abdec9

Provenance: helper lemma. Open Question 1 in Section 8 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. Four-slot parity approach and local tests from the AFTD campaign on ef1_arbitrary_valuations_four_agents, state/campaigns/ef1_arbitrary_valuations_four_agents/four-erasure-test.md.

On partial words of length n+7 with four letters take any two colorings equivariant under the Klein four translations on nonempty partial words. There are six distinct marker positions and a word of nonzero trace weight where the following two rules cannot both hold. Consider all ways of filling the first four positions and all orders of inserting their markers, keeping the other letters and last two erasures fixed. Count a flag if each of the two four-color tests in EfTests.lowerStep and EfTests.upper succeeds. For a counted flag whose four physical destinations repeat, the first destination must recur and exchanging the identities of the first two markers going there must preserve the count indicator. For a counted flag with all distinct destinations, any adjacent exchange of marker identities with fixed destination sequence must preserve that indicator.
-/

namespace EfCoverSum
open EfBox EfCycle EfTests Finset
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n : ℕ}

/-- The four items in I are listed in insertion order. -/
def term (L U : B n → Col) (e f : Item n) (G : Pos n) (I : Col → Item n) : Bit :=
  lowerStep L G (I 3) (I 2) (I 1) * upper U G (I 3) (I 2) (I 1) (I 0) e f

/-- The next insertion into the first slot, with 0 indicating that there is none. -/
def again (D : Col → Col) : Col :=
  if D 1 = D 0 then 1 else if D 2 = D 0 then 2 else if D 3 = D 0 then 3 else 0

def adj (i : Fin 3) : Equiv.Perm Col := Equiv.swap i.castSucc i.succ

/-- The two consequences required of the local tests with four pending items.
All other labels and the last two deletions are fixed. -/
structure SwapLaw (L U : B n → Col) (e f : Item n) (F : Pos n)
    (S : Finset (Item n)) : Prop where
  repeated : ∀ (G : Pos n) (I : Col → Item n),
    mark G S = mark F S → Function.Injective I → univ.image I = S →
    term L U e f G I ≠ 0 → ¬ Function.Injective (physical G ∘ I) →
    again (physical G ∘ I) ≠ 0 ∧
    term L U e f G (I ∘ Equiv.swap 0 (again (physical G ∘ I))) ≠ 0
  adjacent : ∀ (G : Pos n) (I : Col → Item n),
    mark G S = mark F S → Function.Injective I → univ.image I = S →
    term L U e f G I ≠ 0 → Function.Injective (physical G ∘ I) →
    ∀ (i : Fin 3) (H : Pos n), mark H S = mark F S →
    physical H ∘ (I ∘ adj i) = physical G ∘ I →
    term L U e f H (I ∘ adj i) ≠ 0

private def p4 (u v w : Col) : Equiv.Perm Col :=
  Equiv.swap 0 u * Equiv.swap 1 v * Equiv.swap 2 w

private def perms4 : List (Equiv.Perm Col) :=
  [p4 3 2 2, p4 3 1 2, p4 3 2 3, p4 3 3 2, p4 3 1 3, p4 3 3 3,
   p4 2 3 3, p4 2 1 3, p4 2 3 2, p4 2 2 3, p4 2 1 2, p4 2 2 2,
   p4 1 3 2, p4 1 2 3, p4 1 3 3, p4 1 1 3, p4 1 2 2, p4 1 1 2,
   p4 0 3 2, p4 0 2 3, p4 0 3 3, p4 0 1 3, p4 0 2 2, p4 0 1 2]

private lemma perms4_nd : perms4.Nodup := by
  apply List.Nodup.of_map (fun p : Equiv.Perm Col => (p 0, p 1, p 2, p 3))
  decide +kernel

private lemma perms4_all : perms4.toFinset = univ := by
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [List.toFinset_card_of_nodup perms4_nd, card_univ, Fintype.card_perm]
  decide +kernel

private lemma sum24 (k : Col → Col → Col → Col → Bit) :
    (∑ p : Equiv.Perm Col, k (p 0) (p 1) (p 2) (p 3)) =
      orders (fun i j l => k 3 l j i) 0 1 2 +
      orders (fun i j l => k 2 l j i) 0 1 3 +
      orders (fun i j l => k 1 l j i) 0 2 3 +
      orders (fun i j l => k 0 l j i) 1 2 3 := by
  rw [← perms4_all, List.sum_toFinset _ perms4_nd]
  simp only [perms4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    orders, add_assoc]
  rfl

lemma score_sum (L U : B n → Col) (e f : Item n) (G : Pos n) (I : Col → Item n) :
    fourScore L U (I 0) (I 1) (I 2) (I 3) e f G =
      ∑ p : Equiv.Perm Col, term L U e f G (I ∘ p) := by
  let k := fun w x y z => lowerStep L G (I z) (I y) (I x) *
    upper U G (I z) (I y) (I x) (I w) e f
  have eq (w x y z : Col) :
      orders (fun i j l => k w l j i) x y z =
      lower L G (I x) (I y) (I z) * upper U G (I x) (I y) (I z) (I w) e f := by
    have h1 : ({I y,I z,I x} : Finset (Item n)) = {I z,I y,I x} := by ext; simp; tauto
    have h2 : ({I z,I x,I y} : Finset (Item n)) = {I z,I y,I x} := by ext; simp; tauto
    have h3 : ({I x,I z,I y} : Finset (Item n)) = {I z,I y,I x} := by ext; simp; tauto
    have h4 : ({I y,I x,I z} : Finset (Item n)) = {I z,I y,I x} := by ext; simp; tauto
    have h5 : ({I x,I y,I z} : Finset (Item n)) = {I z,I y,I x} := by ext; simp; tauto
    simp only [orders, k, lower, upper, add_mul, h1,h2,h3,h4,h5]
  change _ = ∑ p : Equiv.Perm Col, k (p 0) (p 1) (p 2) (p 3)
  rw [sum24,eq,eq,eq,eq]
  rfl

private lemma bit_eq : ∀ a b : Bit, a ≠ 0 → b ≠ 0 → a = b := by decide +kernel

private lemma swap_again (D : Col → Col) : D ∘ Equiv.swap 0 (again D) = D := by
  have hit : D (again D) = D 0 := by
    unfold again
    split_ifs <;> first | assumption | rfl
  funext i
  by_cases z : i = 0
  · rw [Function.comp_apply,z,Equiv.swap_apply_left,hit]
  by_cases h : i = again D
  · rw [Function.comp_apply,h,Equiv.swap_apply_right,hit]
  rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne z h]

private lemma same_set {I : Col → Item n} {S : Finset (Item n)} (h : univ.image I = S)
    (p : Equiv.Perm Col) : univ.image (I ∘ p) = S := by
  rw [← image_image, image_univ_equiv, h]

variable {L U : B n → Col} {e f : Item n} {F : Pos n} {S : Finset (Item n)}
  {I : Col → Item n}

lemma repeat_zero (sw : SwapLaw L U e f F S) (hi : Function.Injective I)
    (hs : univ.image I = S) (G : Pos n) (hg : mark G S = mark F S)
    (hd : ¬ Function.Injective (physical G ∘ I)) :
    (∑ p : Equiv.Perm Col, term L U e f G (I ∘ p)) = 0 := by
  let D (p : Equiv.Perm Col) := physical G ∘ (I ∘ p)
  let k (p : Equiv.Perm Col) := term L U e f G (I ∘ p)
  let t (p : Equiv.Perm Col) := p * Equiv.swap 0 (again (D p))
  have inv (p : Equiv.Perm Col) : t (t p) = p := by
    have stay : D (t p) = D p := swap_again (D p)
    change t p * Equiv.swap 0 (again (D (t p))) = p
    rw [stay]
    exact Equiv.mul_swap_mul_self _ _ _
  have pair (p : Equiv.Perm Col) (h : k p ≠ 0) : t p ≠ p ∧ k (t p) ≠ 0 := by
    have bad : ¬ Function.Injective (D p) := by
      intro good
      apply hd
      intro a b hab
      obtain ⟨x,rfl⟩ := p.surjective a
      obtain ⟨y,rfl⟩ := p.surjective b
      have xy : x = y := good hab
      exact congrArg p xy
    obtain ⟨ne,wt⟩ := sw.repeated G (I ∘ p) hg (hi.comp p.injective) (same_set hs p) h bad
    exact ⟨fun eq => ne (Equiv.mul_swap_eq_iff.mp eq).symm, wt⟩
  change ∑ p, k p = 0
  refine sum_ninvolution t ?_ (fun p h => (pair p h).1) (fun _ => mem_univ _) inv
  intro p
  by_cases h : k p = 0
  · have z : k (t p) = 0 := by
      by_contra ne
      have hx := (pair _ ne).2
      rw [inv] at hx
      exact hx h
    rw [h,z,zero_add]
  rw [bit_eq _ _ h (pair p h).2, twice]

private lemma adj_constant (k : Equiv.Perm Col → Bit)
    (step : ∀ p i, k p ≠ 0 → k (p * adj i) ≠ 0) (p q : Equiv.Perm Col) :
    k p = k q := by
  let M : Submonoid (Equiv.Perm Col) :=
    { carrier := {σ | ∀ r, k r ≠ 0 → k (r * σ) ≠ 0}
      one_mem' := by intro r h; rwa [mul_one]
      mul_mem' := by
        intro a b ha hb r h
        rw [← mul_assoc]
        exact hb _ (ha _ h) }
  have top : ⊤ ≤ M := by
    rw [← Equiv.Perm.mclosure_swap_castSucc_succ 3]
    apply Submonoid.closure_le.mpr
    rintro _ ⟨i,rfl⟩
    exact fun r h => step r i h
  have reach (a b : Equiv.Perm Col) (ha : k a ≠ 0) : k b ≠ 0 := by
    have h : a⁻¹ * b ∈ M := top (Submonoid.mem_top _)
    have h' : k (a * (a⁻¹ * b)) ≠ 0 := h a ha
    simpa using h'
  by_cases h : k p = 0
  · have z : k q = 0 := by by_contra ne; exact reach q p ne h
    exact h.trans z.symm
  exact bit_eq _ _ h (reach _ _ h)

private lemma realize (F : Pos n) (hi : Function.Injective I)
    (hs : univ.image I = S) (D : Col → Col) :
    ∃ G : Pos n, mark G S = mark F S ∧ physical G ∘ I = D := by
  let G : Pos n := fun x => if x ∈ S then
    move (D (Function.invFun I x)) ⟨x.val % 4,Nat.mod_lt _ (by decide)⟩ else F x
  refine ⟨G,?_,?_⟩
  · funext x
    by_cases hx : x ∈ S <;> simp [mark,hx,G]
  funext i
  have h : I i ∈ S := hs ▸ mem_image_of_mem I (mem_univ i)
  have undo : ∀ a b : Col, move (move a b) b = a := by decide +kernel
  simp only [Function.comp_apply,physical,G,if_pos h,Function.leftInverse_invFun hi i,undo]

private lemma determined (hs : univ.image I = S) {G H : Pos n}
    (hg : mark G S = mark H S) (hd : physical G ∘ I = physical H ∘ I) : G = H := by
  funext x
  by_cases hx : x ∈ S
  · rw [← hs] at hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have undo : ∀ a b c : Col, move a c = move b c → a = b := by decide +kernel
    exact undo _ _ _ (congrFun hd i)
  simpa [mark,hx] using congrFun hg x

lemma distinct_eq (sw : SwapLaw L U e f F S) (hi : Function.Injective I)
    (hs : univ.image I = S) (G H : Pos n) (hg : mark G S = mark F S)
    (hh : mark H S = mark F S) (p q : Equiv.Perm Col)
    (hin : Function.Injective (physical G ∘ (I ∘ p)))
    (hd : physical G ∘ (I ∘ p) = physical H ∘ (I ∘ q)) :
    term L U e f G (I ∘ p) = term L U e f H (I ∘ q) := by
  let D := physical G ∘ (I ∘ p)
  have ex (r : Equiv.Perm Col) : ∃ J : Pos n,
      mark J S = mark F S ∧ physical J ∘ (I ∘ r) = D :=
    realize F (hi.comp r.injective) (same_set hs r) D
  choose J ext dst using ex
  let k (r : Equiv.Perm Col) := term L U e f (J r) (I ∘ r)
  have step (r : Equiv.Perm Col) (i : Fin 3) (h : k r ≠ 0) : k (r * adj i) ≠ 0 := by
    have inj : Function.Injective (physical (J r) ∘ (I ∘ r)) := by
      rw [dst]
      exact hin
    exact sw.adjacent _ _ (ext r) (hi.comp r.injective) (same_set hs r) h inj i
      (J (r * adj i)) (ext _) ((dst (r * adj i)).trans (dst r).symm)
  have gp : G = J p :=
    determined (same_set hs p) (hg.trans (ext p).symm) (dst p).symm
  have hq : H = J q :=
    determined (same_set hs q) (hh.trans (ext q).symm) (hd.symm.trans (dst q).symm)
  rw [gp,hq]
  exact adj_constant k step p q

private lemma not_full (D : Col → Col) (hd : ¬ Function.Injective D) :
    full (D 0) (D 1) (D 2) (D 3) = 0 := by
  rw [full,if_neg]
  intro h
  apply hd
  intro i j eq
  obtain ⟨a,b,c,d,e,f⟩ := h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact False.elim (a eq)
    | exact False.elim (a eq.symm)
    | exact False.elim (b eq)
    | exact False.elim (b eq.symm)
    | exact False.elim (c eq)
    | exact False.elim (c eq.symm)
    | exact False.elim (d eq)
    | exact False.elim (d eq.symm)
    | exact False.elim (e eq)
    | exact False.elim (e eq.symm)
    | exact False.elim (f eq)
    | exact False.elim (f eq.symm)

/-- A fixed point free pairing kills nonbijective placements. On bijective
placements the sum is independent of the placement. -/
lemma factor (sw : SwapLaw L U e f F S) (hi : Function.Injective I)
    (hs : univ.image I = S) :
    ∃ q : Bit, ∀ G : Pos n, mark G S = mark F S →
      fourScore L U (I 0) (I 1) (I 2) (I 3) e f G =
      q * full (physical G (I 0)) (physical G (I 1))
        (physical G (I 2)) (physical G (I 3)) := by
  obtain ⟨H,hh,dh⟩ := realize F hi hs id
  refine ⟨∑ p : Equiv.Perm Col, term L U e f H (I ∘ p), fun G hg => ?_⟩
  rw [score_sum]
  by_cases hin : Function.Injective (physical G ∘ I)
  · have one : full (physical G (I 0)) (physical G (I 1))
        (physical G (I 2)) (physical G (I 3)) = 1 :=
      (full_map _ hin 0 1 2 3).trans (by decide +kernel)
    rw [one,mul_one]
    let t : Equiv.Perm Col := Equiv.ofBijective (physical G ∘ I)
      (Finite.injective_iff_bijective.mp hin)
    refine Fintype.sum_bijective (t * ·) (Group.mulLeft_bijective t) _ _ fun p =>
      distinct_eq sw hi hs G H hg hh p (t*p) (hin.comp p.injective) ?_
    funext i
    exact (congrFun dh (t (p i))).symm
  have zero : full (physical G (I 0)) (physical G (I 1))
      (physical G (I 2)) (physical G (I 3)) = 0 := not_full _ hin
  rw [zero,mul_zero]
  exact repeat_zero sw hi hs G hg hin

private lemma four_injective {a b c d e f : Item n} (I : Col → Item n)
    (hs : univ.image I = {d,c,b,a}) (hc : ({f,e,d,c,b,a} : Finset (Item n)).card = 6) :
    Function.Injective I := by
  have h0 : (univ.image I).card = (univ : Finset Col).card := by
    rw [hs,card_univ,Fintype.card_fin]
    have h1 := card_insert_le e ({d,c,b,a} : Finset (Item n))
    have h2 := card_insert_le f ({e,d,c,b,a} : Finset (Item n))
    have h3 : ({d,c,b,a} : Finset (Item n)).card ≤ 4 := card_le_four
    omega
  intro i j eq
  exact card_image_iff.mp h0 (mem_univ i) (mem_univ j) eq

set_option maxHeartbeats 6000000 in
/-- Every pair of equivariant colorings violates a local swap rule at a board
with nonzero trace coefficient. -/
theorem violation (L U : B n → Col) (l : Paints L) (u : Paints U) :
    ∃ (a b c d e f : Item n) (F : Pos n),
      ({f,e,d,c,b,a} : Finset (Item n)).card = 6 ∧
      coeff F {f,e,d,c,b,a} ≠ 0 ∧ ¬ SwapLaw L U e f F {d,c,b,a} := by
  obtain ⟨a,b,c,d,e,f,G,hc,hg,bad⟩ := ef1_four_four_erasure_flags n L U l u
  refine ⟨a,b,c,d,e,f,G,hc,hg,fun sw => bad ?_⟩
  let I : Col → Item n := ![a,b,c,d]
  have h0 : I 0 = a := rfl
  have h1 : I 1 = b := rfl
  have h2 : I 2 = c := rfl
  have h3 : I 3 = d := rfl
  have hs : univ.image I = {d,c,b,a} := by
    rw [show (univ : Finset Col) = {3,2,1,0} by decide +kernel]
    simp only [image_insert,image_singleton,h0,h1,h2,h3]
  have result := factor sw (four_injective I hs hc) hs
  rw [h0,h1,h2,h3] at result
  exact result
end EfCoverSum

open EfBox EfCycle EfTests in
theorem ef1_four_marker_swap_parity {n : ℕ} (L U : B n → Col) (l : Paints L) (u : Paints U) :
    ∃ (a b c d e f : Item n) (F : Pos n),
      ({f,e,d,c,b,a} : Finset (Item n)).card = 6 ∧
      coeff F {f,e,d,c,b,a} ≠ 0 ∧ ¬ EfCoverSum.SwapLaw L U e f F {d,c,b,a} := EfCoverSum.violation L U l u
