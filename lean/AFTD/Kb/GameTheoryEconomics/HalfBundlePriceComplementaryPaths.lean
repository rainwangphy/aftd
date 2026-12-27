import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceMarkedCover
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceBandReserve
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceTrackLabels
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceTrackReserve
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceForestDecomposition

/-!
# half_bundle_price_complementary_paths

Topic: fair_division   Node: a56bdb500fa0

Provenance: helper lemma. OP-4146, two exceptional request menus. Extension of the laminar matching reserve argument to different row degrees.

Fix a finite row set and good set and data C with 1/3 ≤ z ≤ 7/15, real row prices, nonnegative good prices and a relation of allowed incidences. Suppose the multiset pair P of rows and goods has a closed forest derivation Grove C none P r. This builds components with shared goods and private goods, three or four incidences per row counting a private good twice. It budgets U plus the unmarked row charge N at each trivalent row and V for each of two designated pairs at every four-incidence row, allowing extra budget. Then there is a list of alternating paths of one to three rows, each marked at one of its rows, with exactly the multiset totals P, all incidences allowed, and total marked-path penalty at most r/2.
-/

section
noncomputable section
namespace HalfTwin
open HalfBand HalfTree HalfForest
set_option maxHeartbeats 2200000
variable {n m : ℕ}
abbrev Bag (n m : ℕ) := Multiset (Fin n) × Multiset (Fin m)

structure Cost (n m : ℕ) where
  z : ℝ
  a : Fin n → ℝ
  b : Fin m → ℝ
  ok : Fin n → Fin m → Prop
  lo : 1/3 ≤ z
  up : z ≤ 7/15
  pos : ∀ x, 0 ≤ b x

def row (i : Fin n) : Bag n m := ({i},0)
def good (x : Fin m) : Bag n m := (0,{x})

namespace Cost
variable (C : Cost n m)
def A := HalfBand.unit C.z
def E := excess C.z
def N (i : Fin n) := 2*(groupFee C.z-pairFee C.z)*C.a i
def U (x y w : Fin m) := C.A*(C.b x+C.b y+C.b w)
def V (x y : Fin m) := C.E*(C.b x+C.b y) + (3*C.A-C.E)*min (C.b x) (C.b y)
lemma nn : 0 ≤ C.E := HalfBand.e C.lo C.up
lemma le : C.E ≤ C.A := ae C.lo C.up
lemma an : 0 ≤ C.A := C.nn.trans C.le
lemma eq₁ : HalfBand.one C.z = 3*C.A+C.E := by unfold A HalfBand.unit E excess; ring
lemma eq₂ : HalfBand.two C.z = 3*C.A := by unfold A HalfBand.unit; ring
lemma nn₃ : 0 ≤ HalfBand.three C.z := p3 C.lo C.up
lemma le₃ : HalfBand.three C.z ≤ 2*C.A := local0 C.lo C.up
lemma l₃ : HalfBand.three C.z + 2*C.E ≤ 3*C.A + C.E := by linarith only [C.le,C.le₃]
end Cost

variable {C : Cost n m} {P Q R S : Bag n m} {r s : ℝ}
  {i j k : Fin n} {x y z w : Fin m}

def Paid (C : Cost n m) (Q : Bag n m) (r : ℝ) :=
  ∃ L : List (Mark n m), (L.map parts).sum = Q ∧ (∀ t ∈ L, aligned C.ok t) ∧
    (L.map (penalty C.z C.a C.b)).sum ≤ r

def Joint (C : Cost n m) (P Q : Bag n m) (r : ℝ) :=
  ∃ t, Paid C P t ∧ Paid C Q (r-t)

lemma Paid.nil : Paid C 0 0 := ⟨[],by simp,by simp,by simp⟩

lemma Paid.mono (h : Paid C P r) (e : r ≤ s) : Paid C P s := by
  obtain ⟨L,hL,ok,hs⟩ := h
  exact ⟨L,hL,ok,hs.trans e⟩

lemma Paid.add (h : Paid C P r) (g : Paid C Q s) : Paid C (P+Q) (r+s) := by
  obtain ⟨L,hL,ok,hs⟩ := h
  obtain ⟨T,hT,ok',ht⟩ := g
  refine ⟨L++T,by simp [hL,hT],List.forall_mem_append.mpr ⟨ok,ok'⟩,?_⟩
  simpa only [List.map_append,List.sum_append] using add_le_add hs ht

lemma Paid.join (h : Paid C P r) (g : Paid C Q s) : Joint C P Q (r+s) :=
  ⟨r,h,g.mono (by linarith)⟩

lemma Paid.left (h : Paid C P r) : Joint C P 0 r := ⟨r,h,by rw [sub_self]; exact Paid.nil⟩

lemma Joint.symm (h : Joint C P Q r) : Joint C Q P r := by
  obtain ⟨t,a,b⟩ := h
  exact ⟨r-t,b,a.mono (by linarith)⟩

lemma Joint.fit {P' Q' : Bag n m} (h : Joint C P Q r) (e : P = P') (g : Q = Q')
    (l : r ≤ s) : Joint C P' Q' s := by
  subst P' Q'
  obtain ⟨t,a,b⟩ := h
  exact ⟨t,a,b.mono (by linarith)⟩

lemma Joint.add (h : Joint C P Q r) (g : Joint C R S s) : Joint C (P+R) (Q+S) (r+s) := by
  obtain ⟨t,a,b⟩ := h
  obtain ⟨u,c,d⟩ := g
  exact ⟨t+u,a.add c,(b.add d).mono (by linarith)⟩

lemma Joint.pick (h : Joint C P P r) : Paid C P (r/2) := by
  obtain ⟨t,a,b⟩ := h
  rcases le_total t (r/2) with l|l
  · exact a.mono l
  exact b.mono (by linarith)

lemma Paid.single (hx : C.ok i x) (hy : C.ok i y) :
    Paid C (row i+good x+good y) ((3*C.A+C.E)*min (C.b x) (C.b y)) := by
  refine ⟨[(i,.one i x y)],?_,?_,?_⟩
  · apply Prod.ext <;> simp [parts,items,row,good,Multiset.insert_eq_cons,Multiset.singleton_add]
  · simp [aligned,parts,items,legal,hx,hy,Multiset.insert_eq_cons]
  simp [penalty,parts,items,floorCost,C.eq₁]

lemma Paid.double (hx : C.ok i x) (hy : C.ok i y) (hj : C.ok j y) (hz : C.ok j z) :
    Paid C (row i+row j+good x+good y+good z)
      (3*C.A*min (min (C.b x) (C.b y)) (C.b z) + C.N j) := by
  refine ⟨[(i,.two i j x y z)],?_,?_,?_⟩
  · apply Prod.ext <;> simp [parts,items,row,good,Multiset.insert_eq_cons,← Multiset.singleton_add] <;> ac_rfl
  · simp [aligned,parts,items,legal,hx,hy,hj,hz,Multiset.insert_eq_cons]
  simp [penalty,parts,items,floorCost,C.eq₂,Multiset.insert_eq_cons,Cost.N]

lemma Paid.triple (hx : C.ok i x) (hy : C.ok i y) (hj : C.ok j y) (hz : C.ok j z)
    (hk : C.ok k z) (hw : C.ok k w) (d : Fin n) (hd : d = i ∨ d = j) :
    Paid C (row i+row j+row k+good x+good y+good z+good w)
      (HalfBand.three C.z * min (min (C.b x) (C.b y)) (min (C.b z) (C.b w)) +
        (C.N i+C.N j+C.N k-C.N d)) := by
  refine ⟨[(d,.three i j k x y z w)],?_,?_,?_⟩
  · apply Prod.ext <;> simp [parts,items,row,good,Multiset.insert_eq_cons,← Multiset.singleton_add] <;> ac_rfl
  · rcases hd with rfl|rfl <;>
      simp [aligned,parts,items,legal,hx,hy,hj,hz,hk,hw,Multiset.insert_eq_cons]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    penalty,parts,items,floorCost,Multiset.insert_eq_cons,Multiset.map_cons,
    Multiset.map_singleton,Multiset.sum_cons,Multiset.sum_singleton,Cost.N]
  exact le_of_eq (by ring)

def Absorb (C : Cost n m) (x : Fin m) (P : Bag n m) (r : ℝ) :=
  Joint C (P+good x) P r ∧
  ∀ j y, C.ok j x → C.ok j y →
    Joint C (P+good x+row j+good y) P (r-C.E*C.b x+C.N j)

def Loose (C : Cost n m) (x : Fin m) (P : Bag n m) (r : ℝ) (i : Fin n) (a b : Fin m) :=
  C.ok i x ∧ C.ok i a ∧ C.ok i b ∧ ∃ Q R : Bag n m,
    Q+row i+good a = P ∧ R+row i+good b = P ∧ Joint C Q R (r-C.U x a b-C.N i)

lemma Loose.flip (h : Loose C x P r i y z) : Loose C x P r i z y := by
  obtain ⟨hx,hy,hz,Q,R,hQ,hR,hh⟩ := h
  exact ⟨hx,hz,hy,R,Q,hR,hQ,hh.symm.fit rfl rfl (by unfold Cost.U; exact le_of_eq (by ring))⟩

def Ready (C : Cost n m) (x : Fin m) (P : Bag n m) (r : ℝ) :=
  Absorb C x P r ∨ ∃ i y z, Loose C x P r i y z ∧ C.b y ≤ C.b z

lemma Loose.ready (h : Loose C x P r i y z) : Ready C x P r := by
  rcases le_total (C.b y) (C.b z) with l|l
  · exact Or.inr ⟨_,_,_,h,l⟩
  exact Or.inr ⟨_,_,_,h.flip,l⟩
end HalfTwin
end
open HalfTwin
theorem half_bundle_price_twin_leaf {n m : ℕ} (C : Cost n m) (i : Fin n) (x y : Fin m)
    (hx : C.ok i x) (hy : C.ok i y) :
    Ready C x (row i+good y) (C.U x y y+C.N i) := by
  apply Loose.ready (i:=i) (y:=y) (z:=y)
  exact ⟨hx,hy,hy,0,0,by simp,by simp,
    Paid.nil.left.fit rfl rfl (by linarith)⟩
end

section
noncomputable section
namespace HalfTwin
open HalfBand HalfTree HalfForest
set_option maxHeartbeats 2000000
variable {n m : ℕ} {C : Cost n m} {P Q R S : Bag n m} {r s : ℝ}
  {i j k : Fin n} {x y z w a b c d : Fin m}

lemma absorb_from (hx : C.ok i x) (hy : C.ok i y) (hj : C.ok j y) (hb : C.ok j b)
    (h : Joint C P Q r) (he : P+row j+row i+good b+good y = Q)
    (hl : r+C.N i+C.A*(C.b x+2*min (C.b b) (C.b y)) ≤ s) :
    Absorb C x Q s := by
  have av := C.an
  have hv := le_min (C.pos b) (C.pos y)
  constructor
  · apply (h.add (Paid.double hb hj hy hx).left).fit
    · conv_rhs => rw [← he]
      ac_rfl
    · simp
    have gt := mul_le_mul_of_nonneg_left
      (min_le_left (min (C.b b) (C.b y)) (C.b x)) av
    have gt' := mul_le_mul_of_nonneg_left
      (min_le_right (min (C.b b) (C.b y)) (C.b x)) av
    linarith only [hl,gt,gt']
  intro l t hlx hlt
  apply (h.add (Paid.triple hb hj hy hx hlx hlt j (Or.inl rfl)).left).fit
  · conv_rhs => rw [← he]
    ac_rfl
  · simp
  have gt := (mul_le_mul_of_nonneg_left
    (min_le_left (min (C.b b) (C.b y)) (min (C.b x) (C.b t))) C.nn₃).trans
      (mul_le_mul_of_nonneg_right C.le₃ hv)
  linarith only [hl,gt,mul_le_mul_of_nonneg_right C.le (C.pos x)]

lemma both_absorb (hx : C.ok i x) (hy : C.ok i y) (hz : C.ok i z)
    (h : Absorb C y P r) (g : Absorb C z Q s) :
    Ready C x (row i+good y+good z+P+Q) (C.U x y z+C.N i+r+s) := by
  apply Loose.ready (i:=i) (y:=y) (z:=z)
  exact ⟨hx,hy,hz,P+(Q+good z),P+good y+Q,by ac_rfl,by ac_rfl,
    (h.1.symm.add g.1).fit rfl rfl (by linarith)⟩

lemma one_loose (hx : C.ok i x) (hy : C.ok i y) (hz : C.ok i z)
    (h : Loose C y P r j a b) (hab : C.b a ≤ C.b b) (g : Absorb C z Q s) :
    Ready C x (row i+good y+good z+P+Q) (C.U x y z+C.N i+r+s) := by
  obtain ⟨hj,ha,hb,P₁,P₂,h1,h2,H⟩ := h
  have F := (H.symm.add g.1).add (Paid.double hz hy hj ha).left.symm
  refine Or.inl (absorb_from hx hy hj hb (F.fit rfl ?_ le_rfl) ?_ ?_)
  · conv_rhs => rw [← h1]
    ac_rfl
  · conv_rhs => rw [← h2]
    simp only [add_zero]
    ac_rfl
  let t := min (min (C.b z) (C.b y)) (C.b a)
  let v := min (C.b b) (C.b y)
  have ht : t ≤ C.b a := min_le_right _ _
  have hty : t ≤ C.b y := (min_le_left _ _).trans (min_le_right _ _)
  have htz : t ≤ C.b z := (min_le_left _ _).trans (min_le_left _ _)
  have tv : t ≤ v := le_min (ht.trans hab) hty
  have hh : 3*t+2*v ≤ 2*C.b y+C.b a+C.b b+C.b z := by
    linarith only [ht,htz,tv,show v ≤ C.b b from min_le_left _ _,show v ≤ C.b y from min_le_right _ _]
  unfold Cost.U
  dsimp only [t,v] at hh
  linarith only [mul_le_mul_of_nonneg_left hh C.an]

lemma two_loose (hx : C.ok i x) (hy : C.ok i y) (hz : C.ok i z)
    (h : Loose C y P r j a b) (hab : C.b a ≤ C.b b)
    (g : Loose C z Q s k c d) (hcd : C.b c ≤ C.b d)
    (hord : min (C.b a) (C.b y) ≤ min (C.b c) (C.b z)) :
    Ready C x (row i+good y+good z+P+Q) (C.U x y z+C.N i+r+s) := by
  obtain ⟨hj,ha,hb,P₁,P₂,h1,h2,H⟩ := h
  obtain ⟨hk,hc,hd,Q₁,Q₂,g1,g2,G⟩ := g
  have F := (H.add G.symm).add ((Paid.single ha hj).join
    (Paid.triple hb hj hy hz hk hc i (Or.inr rfl)))
  refine Or.inl (absorb_from hx hz hk hd (F.fit rfl ?_ le_rfl) ?_ ?_)
  · conv_rhs => rw [← h2,← g1]
    ac_rfl
  · conv_rhs => rw [← h1,← g2]
    ac_rfl
  let u := min (C.b a) (C.b y)
  let t := min (min (C.b b) (C.b y)) (min (C.b z) (C.b c))
  let v := min (C.b d) (C.b z)
  have hua : u ≤ C.b a := min_le_left _ _
  have huy : u ≤ C.b y := min_le_right _ _
  have huc : u ≤ C.b c := hord.trans (min_le_left _ _)
  have huz : u ≤ C.b z := hord.trans (min_le_right _ _)
  have v1 : v ≤ C.b d := min_le_left _ _
  have v2 : v ≤ C.b z := min_le_right _ _
  have t1 : t ≤ C.b b := (min_le_left _ _).trans (min_le_left _ _)
  have t2 : t ≤ C.b y := (min_le_left _ _).trans (min_le_right _ _)
  have h0 : 0 ≤ u := le_min (C.pos a) (C.pos y)
  have ht : 0 ≤ t := le_min (le_min (C.pos b) (C.pos y)) (le_min (C.pos z) (C.pos c))
  have hh : 4*u+2*t+2*v ≤ 2*C.b y+C.b a+C.b b+2*C.b z+C.b c+C.b d := by
    linarith only [hua,huy,huc,huz,hcd,v1,v2,t1,t2]
  have g0 := mul_le_mul_of_nonneg_left hh C.an
  have g3 := mul_le_mul_of_nonneg_right C.le₃ ht
  have g4 := mul_le_mul_of_nonneg_right C.le h0
  unfold Cost.U
  dsimp only [t,u,v] at g0 g3 g4
  linarith only [g0,g3,g4]
end HalfTwin
end
open HalfTwin
set_option maxHeartbeats 1600000
theorem half_bundle_price_twin_fork {n m : ℕ} (C : Cost n m)
    (i : Fin n) (x y z : Fin m) (P Q : Bag n m) (r s : ℝ)
    (hx : C.ok i x) (hy : C.ok i y) (hz : C.ok i z)
    (h : Ready C y P r) (g : Ready C z Q s) :
    Ready C x (row i+good y+good z+P+Q) (C.U x y z+C.N i+r+s) := by
  have eq : row i+good z+good y+Q+P = row i+good y+good z+P+Q := by ac_rfl
  have eq' : C.U x z y+C.N i+s+r = C.U x y z+C.N i+r+s := by unfold Cost.U; ring
  rcases h with h|⟨j,a,b,h,hab⟩ <;> rcases g with g|⟨k,c,d,g,hcd⟩
  · exact both_absorb hx hy hz h g
  · rw [← eq,← eq']
    exact one_loose hx hz hy g hcd h
  · exact one_loose hx hy hz h hab g
  rcases le_total (min (C.b a) (C.b y)) (min (C.b c) (C.b z)) with l|l
  · exact two_loose hx hy hz h hab g hcd l
  rw [← eq,← eq']
  exact two_loose hx hz hy g hcd h hab l
end

section
noncomputable section
namespace HalfTwin
open HalfBand HalfTree HalfForest
set_option maxHeartbeats 2200000
variable {n m : ℕ} {C : Cost n m} {P Q R S : Bag n m} {r s : ℝ}
  {i j k : Fin n} {x y z w a b : Fin m}

def Port (C : Cost n m) (x : Fin m) (P Q : Bag n m) (r : ℝ) :=
  (∃ R, R+good x = P ∧ Joint C R Q r) ∨
  ∃ j a R, C.ok j x ∧ C.ok j a ∧ R+good x+row j+good a = P ∧
    Joint C R Q (r+C.E*C.b x-C.N j)

lemma bare (C : Cost n m) (x : Fin m) : Port C x (good x) 0 0 :=
  Or.inl ⟨0,by simp,Paid.nil.left⟩

lemma borrow (hx : C.ok i x) (hy : C.ok i y) :
    Port C x (good x+row i+good y) 0 (C.N i-C.E*C.b x) :=
  Or.inr ⟨i,y,0,hx,hy,by simp,Paid.nil.left.fit rfl rfl (by linarith)⟩

lemma deficit (C : Cost n m) (x a b : Fin m) (hab : C.b a ≤ C.b b) :
    (3*C.A+C.E)*min (C.b a) (C.b x) ≤ C.U x a b+C.E*C.b x := by
  have t : 3*min (C.b a) (C.b x) ≤ C.b x+C.b a+C.b b := by
    linarith only [hab,min_le_left (C.b a) (C.b x),min_le_right (C.b a) (C.b x)]
  unfold Cost.U
  linarith only [mul_le_mul_of_nonneg_left t C.an,
    mul_le_mul_of_nonneg_left (min_le_right (C.b a) (C.b x)) C.nn]

lemma Ready.port (h : Ready C x P r) : Port C x (P+good x) (P+good x) r := by
  rcases h with h|⟨i,a,b,⟨hx,ha,hb,Q,R,hq,hr,hh⟩,hab⟩
  · exact Or.inl ⟨P,rfl,h.1.symm⟩
  refine Or.inr ⟨i,b,R,hx,hb,?_,?_⟩
  · conv_rhs => rw [← hr]
    ac_rfl
  apply (hh.symm.add (Paid.single ha hx).left.symm).fit
  · simp
  · conv_rhs => rw [← hq]
    ac_rfl
  linarith only [deficit C x a b hab]

lemma no_attach (C : Cost n m) (x y : Fin m) :
    (3*C.A+C.E)*min (C.b x) (C.b y) ≤ C.V x y := by
  have l : 2*min (C.b x) (C.b y) ≤ C.b x+C.b y := by
    linarith only [min_le_left (C.b x) (C.b y),min_le_right (C.b x) (C.b y)]
  unfold Cost.V
  linarith only [mul_le_mul_of_nonneg_left l C.nn]

lemma one_attach (C : Cost n m) (x y z : Fin m) :
    3*C.A*min (min (C.b x) (C.b y)) (C.b z) + C.E*C.b y ≤ C.V x y := by
  unfold Cost.V
  linarith only [mul_le_mul_of_nonneg_left
    (min_le_left (min (C.b x) (C.b y)) (C.b z)) C.an,
    mul_le_mul_of_nonneg_left (min_le_left (C.b x) (C.b y)) C.nn]

lemma two_attach (C : Cost n m) (x y a b : Fin m) :
    HalfBand.three C.z*min (min (C.b a) (C.b x)) (min (C.b y) (C.b b)) +
      C.E*(C.b x+C.b y) ≤ C.V x y := by
  have l : min (min (C.b a) (C.b x)) (min (C.b y) (C.b b)) ≤ min (C.b x) (C.b y) :=
    le_min ((min_le_left _ _).trans (min_le_right _ _))
      ((min_le_right _ _).trans (min_le_left _ _))
  unfold Cost.V
  linarith only [mul_le_mul_of_nonneg_left l C.nn₃,
    mul_le_mul_of_nonneg_right C.l₃ (le_min (C.pos x) (C.pos y))]

lemma Port.pair (hx : C.ok i x) (hy : C.ok i y) (h : Port C x P Q r) (g : Port C y R S s) :
    Joint C (row i+P+R) (Q+S) (r+s+C.V x y) := by
  rcases h with ⟨U,e,H⟩|⟨j,a,U,hj,ha,e,H⟩ <;>
    rcases g with ⟨T,f,G⟩|⟨k,b,T,hk,hb,f,G⟩
  · apply ((H.add G).add (Paid.single hx hy).left).fit
    · rw [← e,← f]; ac_rfl
    · simp
    linarith only [no_attach C x y]
  · apply ((H.add G).add (Paid.double hx hy hk hb).left).fit
    · rw [← e,← f]; ac_rfl
    · simp
    linarith only [one_attach C x y b]
  · apply ((H.add G).add (Paid.double hy hx hj ha).left).fit
    · rw [← e,← f]; ac_rfl
    · simp
    have v : C.V x y = C.V y x := by unfold Cost.V; rw [min_comm (C.b x),add_comm (C.b x)]
    rw [v]
    linarith only [one_attach C y x a]
  apply ((H.add G).add (Paid.triple ha hj hx hy hk hb i (Or.inr rfl)).left).fit
  · rw [← e,← f]; ac_rfl
  · simp
  linarith only [two_attach C x y a b]

lemma Ready.four {t : ℝ} (hx : C.ok i x) (hy : C.ok i y) (hz : C.ok i z) (hw : C.ok i w)
    (h : Ready C y P r) (g : Ready C z Q s) (f : Ready C w R t) :
    Ready C x (row i+good y+good z+good w+P+Q+R)
      (r+s+t+C.V x y+C.V z w) := by
  have u := (Port.pair hz hw g.port f.port).symm
  apply Or.inl
  constructor
  · exact ((Port.pair hx hy (bare C x) h.port).add u).fit
      (by ac_rfl) (by simp only [zero_add]; ac_rfl) (by linarith)
  intro j a hj ha
  exact ((Port.pair hx hy (borrow hj ha) h.port).add u).fit
    (by ac_rfl) (by simp only [zero_add]; ac_rfl) (by linarith)

lemma Ready.private_pair (hx : C.ok i x) (hy : C.ok i y) (hz : C.ok i z)
    (h : Ready C y P r) :
    Ready C x (row i+good y+good z+P) (r+C.V x z+C.V y z) := by
  have u := (Port.pair hy hz h.port (bare C z)).symm
  apply Or.inl
  constructor
  · exact ((Port.pair hx hz (bare C x) (bare C z)).add u).fit
      (by simp only [add_zero]; ac_rfl) (by simp only [zero_add]; ac_rfl) (by linarith)
  intro j a hj ha
  exact ((Port.pair hx hz (borrow hj ha) (bare C z)).add u).fit
    (by simp only [add_zero]; ac_rfl) (by simp only [zero_add]; ac_rfl) (by linarith)

lemma Ready.close (hx : C.ok i x) (hy : C.ok i y) (h : Ready C x P r) :
    Joint C (P+row i+good x+good y) (P+row i+good x+good y) (r+C.U x y y+C.N i) := by
  rcases h with h|⟨j,a,b,⟨hj,ha,hb,Q,R,hq,hr,H⟩,_⟩
  · apply ((h.2 i y hx hy).add (Paid.single hy hx).left.symm).fit
    · simp only [add_zero]; ac_rfl
    · ac_rfl
    linarith only [deficit C x y y le_rfl]
  apply (H.add ((Paid.double ha hj hx hy).join (Paid.double hy hx hj hb))).fit
  · conv_rhs => rw [← hq]
    ac_rfl
  · conv_rhs => rw [← hr]
    ac_rfl
  have sum3 (u v w : ℝ) : 3*min (min u v) w ≤ u+v+w := by
    linarith only [min_le_left (min u v) w,min_le_right (min u v) w,
      min_le_left u v,min_le_right u v]
  unfold Cost.U
  linarith only [mul_le_mul_of_nonneg_left (sum3 (C.b a) (C.b x) (C.b y)) C.an,
    mul_le_mul_of_nonneg_left (sum3 (C.b y) (C.b x) (C.b b)) C.an]
end HalfTwin
end

open HalfTwin
theorem half_bundle_price_twin_pairs {n m : ℕ} (C : Cost n m)
    (i : Fin n) (x y z w : Fin m) (P Q R : Bag n m) (r s t : ℝ)
    (hx : C.ok i x) (hy : C.ok i y) (hz : C.ok i z) (hw : C.ok i w)
    (h : Ready C y P r) (g : Ready C z Q s) (f : Ready C w R t) :
    Ready C x (row i+good y+good z+good w+P+Q+R)
      (r+s+t+C.V x y+C.V z w) :=
  by
    exact Ready.four hx hy hz hw h g f
end

noncomputable section
namespace HalfTwin
open HalfTree
set_option maxHeartbeats 1800000
variable {n m : ℕ} {C : Cost n m} {P Q R S : Bag n m} {r s : ℝ}
  {i j k : Fin n} {x y z w a b : Fin m}

lemma Ready.add (h : Ready C x P r) (g : Joint C Q Q s) : Ready C x (P+Q) (r+s) := by
  rcases h with h|⟨i,a,b,⟨hx,ha,hb,U,T,e,f,H⟩,hab⟩
  · apply Or.inl
    constructor
    · exact (h.1.add g).fit (by ac_rfl) rfl le_rfl
    intro j y hj hy
    exact ((h.2 j y hj hy).add g).fit (by ac_rfl) rfl (by linarith)
  exact Or.inr ⟨i,a,b,⟨hx,ha,hb,U+Q,T+Q,by rw [← e]; ac_rfl,by rw [← f]; ac_rfl,
    (H.add g).fit rfl rfl (by linarith)⟩,hab⟩

lemma Ready.mono (h : Ready C x P r) (l : r ≤ s) : Ready C x P s := by
  rcases h with h|⟨i,a,b,⟨hx,ha,hb,U,T,e,f,H⟩,hab⟩
  · exact Or.inl ⟨h.1.fit rfl rfl l,fun j y hj hy => (h.2 j y hj hy).fit rfl rfl (by linarith)⟩
  exact Or.inr ⟨i,a,b,⟨hx,ha,hb,U,T,e,f,H.fit rfl rfl (by linarith)⟩,hab⟩

inductive Grove (C : Cost n m) : Option (Fin m) → Bag n m → ℝ → Prop where
  | nil : Grove C none 0 0
  | add {u : Option (Fin m)} {P : Bag n m} {Q : Bag n m} {r : ℝ} {s : ℝ} : Grove C u P r → Grove C none Q s → Grove C u (P+Q) (r+s)
  | leaf {i : Fin n} {x : Fin m} {y : Fin m} : C.ok i x → C.ok i y →
      Grove C (some x) (row i+good y) (C.U x y y+C.N i)
  | endcap {i : Fin n} {x : Fin m} {y : Fin m} {P : Bag n m} {r : ℝ} : C.ok i x → C.ok i y → Grove C (some x) P r →
      Grove C none (P+row i+good x+good y) (r+C.U x y y+C.N i)
  | isolated {i : Fin n} {x : Fin m} {y : Fin m} : C.ok i x → C.ok i y → Grove C none (row i+good x+good y) (2*C.V x y)
  | fork {i : Fin n} {x : Fin m} {y : Fin m} {z : Fin m} {P : Bag n m} {Q : Bag n m} {r : ℝ} {s : ℝ} : C.ok i x → C.ok i y → C.ok i z →
      Grove C (some y) P r → Grove C (some z) Q s →
      Grove C (some x) (row i+good y+good z+P+Q) (C.U x y z+C.N i+r+s)
  | short {i : Fin n} {x : Fin m} {y : Fin m} {z : Fin m} {P : Bag n m} {r : ℝ} : C.ok i x → C.ok i y → C.ok i z →
      Grove C (some y) P r →
      Grove C (some x) (row i+good y+good z+P) (r+C.V x z+C.V y z)
  | four {i : Fin n} {x : Fin m} {y : Fin m} {z : Fin m} {w : Fin m} {P : Bag n m} {Q : Bag n m} {R : Bag n m} {r : ℝ} {s : ℝ} {t : ℝ} : C.ok i x → C.ok i y → C.ok i z → C.ok i w →
      Grove C (some y) P r → Grove C (some z) Q s → Grove C (some w) R t →
      Grove C (some x) (row i+good y+good z+good w+P+Q+R) (r+s+t+C.V x y+C.V z w)
  | relax {u : Option (Fin m)} {P : Bag n m} {r : ℝ} {s : ℝ} : Grove C u P r → r ≤ s → Grove C u P s

def passes (C : Cost n m) (u : Option (Fin m)) (P : Bag n m) (r : ℝ) :=
  match u with
  | none => Joint C P P r
  | some x => Ready C x P r

lemma Grove.pass {u : Option (Fin m)} (h : Grove C u P r) : passes C u P r := by
  induction h with
  | nil => exact Paid.nil.left
  | @add u P Q r s _ _ h g =>
    cases u with
    | none => exact Joint.add h g
    | some x => exact Ready.add h g
  | leaf hx hy => exact half_bundle_price_twin_leaf _ _ _ _ hx hy
  | endcap hx hy _ h => exact Ready.close hx hy h
  | isolated hx hy =>
    have H := (Paid.single hx hy).mono (no_attach _ _ _)
    exact (H.join H).fit rfl rfl (by linarith)
  | fork hx hy hz _ _ h g => exact half_bundle_price_twin_fork _ _ _ _ _ _ _ _ _ hx hy hz h g
  | short hx hy hz _ h => exact Ready.private_pair hx hy hz h
  | four hx hy hz hw _ _ _ h g f =>
    exact half_bundle_price_twin_pairs _ _ _ _ _ _ _ _ _ _ _ _ hx hy hz hw h g f
  | @relax u P r s _ l h =>
    cases u with
    | none => exact Joint.fit h rfl rfl l
    | some x => exact Ready.mono h l
end HalfTwin
end

open HalfTwin HalfTree

theorem half_bundle_price_complementary_paths {n m : ℕ}
    (C : Cost n m) (P : Bag n m) (r : ℝ) (h : Grove C none P r) :
    ∃ L : List (Mark n m), (L.map parts).sum = P ∧ (∀ t ∈ L, aligned C.ok t) ∧
      (L.map (penalty C.z C.a C.b)).sum ≤ r/2 := by
  exact Joint.pick (show Joint C P P r from h.pass)
