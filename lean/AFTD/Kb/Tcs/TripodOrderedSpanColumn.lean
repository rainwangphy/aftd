import AFTD.Prelude

/-!
# tripod_ordered_span_column

Topic: graphs   Node: 9d38c74edd52

Provenance: helper lemma. Four-token rank analysis for OP-2803; compare the full-law spider reconstruction in arXiv:2612.02091v1, Appendix L.1.

On the four labelled tokens of a tripod with arms a,b,c and an extra point r short of the a terminal, assign each order the first-pair distance and three-point span given by the explicit tripod coordinate tables. The sum of any test over all 24 orders equals twice the explicit four-triple column.
-/

open Finset

def tripodThree (Q : ℕ → ℕ → ℚ) (s i j k : ℕ) : ℚ := Q s i+Q s j+Q s k

/- Half of the ordered four-token prefix histogram: the first argument of a
test is the three-point span in edges, the second is the first-pair distance.
The extra site is r edges short of the terminal on the arm of length a. -/
def tripodArmColumn (a b c r : ℕ) (Q : ℕ → ℕ → ℚ) : ℚ :=
  tripodThree Q (a+b+c) (a+b) (a+c) (b+c) +
  tripodThree Q (a+b) (a+b) r (a-r+b) +
  tripodThree Q (a+c) (a+c) r (a-r+c) +
  tripodThree Q (a+b+c-r) (b+c) (a-r+b) (a-r+c)

def tripodRegularTest (S e : ℕ) (T : ℕ → ℚ) (h d : ℕ) : ℚ :=
  if S-h=e then T (h-d) else 0

def tripodDuplicateTest (T : ℕ → ℚ) (h d : ℕ) : ℚ := if d=0 then T h else 0

theorem tripod_regular_column_formula (a b c r e : ℕ) (hr : r ≤ a) (he : 0<e)
    (ha : e≠a) (hb : e≠b) (hc : e≠c) (T : ℕ → ℚ) :
    tripodArmColumn a b c r (tripodRegularTest (a+b+c) e T) =
    if r=e then T (a-r)+T b+T c else 0 := by
  have h1 : a+b+c-(a+b)=c := by omega
  have h2 : a+b+c-(a+c)=b := by omega
  have h3 : a+b+c-(a+b+c-r)=r := by omega
  have d1 : a+b+c-r-(b+c)=a-r := by omega
  have d2 : a+b+c-r-(a-r+b)=c := by omega
  have d3 : a+b+c-r-(a-r+c)=b := by omega
  simp only [tripodArmColumn,tripodThree,tripodRegularTest,Nat.sub_self,h1,h2,h3,d1,d2,d3,
    if_neg (Ne.symm hb),if_neg (Ne.symm hc),if_neg (show 0≠e by omega),zero_add,add_zero]
  split <;> simp_all only [if_pos,if_neg,zero_add,add_zero] <;> ring

theorem tripod_duplicate_column_formula (a b c r : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (T : ℕ → ℚ) :
    tripodArmColumn a b c r (tripodDuplicateTest T) = if r=0 then T (a+b)+T (a+c) else 0 := by
  simp only [tripodArmColumn,tripodThree,tripodDuplicateTest,
    if_neg (show a+b≠0 by omega),if_neg (show a+c≠0 by omega),if_neg (show b+c≠0 by omega),
    if_neg (show a-r+b≠0 by omega),if_neg (show a-r+c≠0 by omega),zero_add,add_zero]
  split <;> simp_all

theorem tripod_distance_column_formula (a b c r : ℕ) (T : ℕ → ℚ) :
    tripodArmColumn a b c r (fun _ d => T d) =
      2*((T (a+b)+T (a+c)+T (b+c))+(T r+T (a-r+b)+T (a-r+c))) := by
  simp [tripodArmColumn,tripodThree]; ring
open Finset
def tripodCode (p : Fin 4 → Fin 4) : Fin 4 × Fin 4 × Fin 4 := (p 3,min (p 0) (p 1),max (p 0) (p 1))

def tripodOrders : Finset (Fin 4 → Fin 4) := univ.filter fun p => Function.Injective p

def tripodOmittedPairs : Multiset (Fin 4 × Fin 4 × Fin 4) :=
  ([(3,0,1),(3,0,2),(3,1,2),(2,0,1),(2,0,3),(2,1,3),
    (1,0,2),(1,0,3),(1,2,3),(0,1,2),(0,1,3),(0,2,3)] : List (Fin 4 × Fin 4 × Fin 4))

theorem tripod_four_permutation_codes :
    tripodOrders.val.map tripodCode=tripodOmittedPairs+tripodOmittedPairs := by decide +kernel

theorem tripod_four_permutation_sum (F : Fin 4 × Fin 4 × Fin 4 → ℚ) :
    (∑ p : Equiv.Perm (Fin 4), F (tripodCode p))=2*(tripodOmittedPairs.map F).sum := by
  classical
  have h : univ.image (fun p : Equiv.Perm (Fin 4) => (p : Fin 4 → Fin 4))=tripodOrders := by
    ext p
    simp only [mem_image,mem_univ,true_and,tripodOrders,mem_filter]
    constructor
    · rintro ⟨e,rfl⟩; exact e.injective
    · intro hp; exact ⟨Equiv.ofBijective p ⟨hp,Finite.injective_iff_surjective.mp hp⟩,rfl⟩
  have hs : (∑ p ∈ tripodOrders,F (tripodCode p)) = ∑ p : Equiv.Perm (Fin 4), F (tripodCode p) := by
    rw [←h,sum_image (fun _ _ _ _ h => Equiv.ext (congrFun h))]
  rw [←hs]
  change (tripodOrders.val.map (F ∘ tripodCode)).sum=_
  rw [←Multiset.map_map,tripod_four_permutation_codes,Multiset.map_add,Multiset.sum_add,two_mul]

def tripodOmissionSpan (a b c r : ℕ) : Fin 4 → ℕ := ![a+b+c-r,a+c,a+b,a+b+c]
def tripodTokenPairDistance (a b c r : ℕ) : Fin 4 → Fin 4 → ℕ :=
  ![![0,a+b,a+c,r],![a+b,0,b+c,a-r+b],![a+c,b+c,0,a-r+c],![r,a-r+b,a-r+c,0]]

def tripodFourRecord (a b c r : ℕ) (p : Equiv.Perm (Fin 4)) : ℕ × ℕ :=
  (tripodOmissionSpan a b c r (p 3),tripodTokenPairDistance a b c r (p 0) (p 1))

open Finset SimpleGraph in
theorem tripod_ordered_span_column (a b c r : ℕ) (Q : ℕ → ℕ → ℚ) :
    (∑ p : Equiv.Perm (Fin 4), Q (tripodFourRecord a b c r p).1 (tripodFourRecord a b c r p).2)
      =2*tripodArmColumn a b c r Q := by
  let d := tripodTokenPairDistance a b c r
  let F := fun z : Fin 4 × Fin 4 × Fin 4 => Q (tripodOmissionSpan a b c r z.1) (d z.2.1 z.2.2)
  have hd (i j : Fin 4) : d (min i j) (max i j)=d i j := by
    fin_cases i <;> fin_cases j <;> rfl
  have hp (p : Equiv.Perm (Fin 4)) : Q (tripodFourRecord a b c r p).1 (tripodFourRecord a b c r p).2=F (tripodCode p) := by
    change _=Q _ (d (min (p 0) (p 1)) (max (p 0) (p 1)))
    rw [hd]; rfl
  simp_rw [hp]
  rw [tripod_four_permutation_sum]
  congr 1
  simp [F,d,tripodOmittedPairs,tripodOmissionSpan,tripodTokenPairDistance,tripodArmColumn,tripodThree] <;> ring
