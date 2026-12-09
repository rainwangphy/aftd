import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.RecamanFloorAreaCharge
import AFTD.Kb.Tcs.RecamanLevelArea
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.CslibURMStateExt
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.M

/-!
# recaman_height_band_certificate_implies_capacity

Topic: combinatorics   Node: 5b32a47ff572

Provenance: helper lemma. OP-2872, arXiv:2612.03291, Conjecture 7.3. AFTD reduction using physical moments of excursions below the band.

For a positive band width k, suppose that at every first-crossing height from 1 to k the finite search starting from its empty state certifies safety for some finite depth. Then in every finite sign walk and every translate of the band, the witnessed rises from its k interior levels are at most the descents in those levels and their two neighboring levels. The search tests physically necessary joint moments of excursions below the band.
-/

namespace RecamanExcursionBand
structure Walk (N : Nat) where
  h : Nat → Int
  a : Nat → Nat → Int
  good : Nat → Bool
  edge : ∀ i, i < N → h (i+1)=h i+1 ∨ h (i+1)=h i-1
  areaStep : ∀ i, i < N → ∀ r : Nat, a (i+1) r=a i r + (h i-r)
  witness : ∀ i, i < N → good i=true → h (i+1)=h i+1 ∧
    ∀ r : Nat, h i=(r:Int)+1 → ∃ l < i,h l=r ∧ a l r=a i r+1

def vertex {N : Nat} (i : Nat) : Fin (N+1) := ⟨min i N,by omega⟩

noncomputable def fromWalk {N : Nat} (u : Fin (N+1) → Int) (hu : finite_walk N u)
    (b : Int) : Walk N := by
  classical
  refine {h:=fun i => u (vertex i)-b, a:=fun i r => recaman_level_area u (b+r) (vertex i),
          good:=fun i => if hi:i < N then decide ((⟨i,hi⟩:Fin N) ∈ finite_walk_witnessed_up_steps u) else false,
          edge:=?_,areaStep:=?_,witness:=?_}
  · intro i hi
    let t : Fin N := ⟨i,hi⟩
    have e : vertex (N:=N) i=t.castSucc := Fin.ext (Nat.min_eq_left (by omega))
    have f : vertex (N:=N) (i+1)=t.succ := Fin.ext (Nat.min_eq_left (by omega))
    rw [e,f]
    rcases hu t with h|h <;> omega
  · intro i hi r
    let t : Fin N := ⟨i,hi⟩
    have e : vertex (N:=N) i=t.castSucc := Fin.ext (Nat.min_eq_left (by omega))
    have f : vertex (N:=N) (i+1)=t.succ := Fin.ext (Nat.min_eq_left (by omega))
    rw [e,f,recaman_level_area_step]; ring
  · intro i hi
    let t : Fin N := ⟨i,hi⟩
    have e : vertex (N:=N) i=t.castSucc := Fin.ext (Nat.min_eq_left (by omega))
    have f : vertex (N:=N) (i+1)=t.succ := Fin.ext (Nat.min_eq_left (by omega))
    simp only [dif_pos hi,decide_eq_true_eq,e,f]
    intro ht
    obtain ⟨up,s,hs⟩ := (Finset.mem_filter.mp ht).2
    change u t.succ = u t.castSucc + 1 at up
    refine ⟨by omega,?_⟩
    intro r hr
    have hsHeight : u t.castSucc = u s + 1 := hs.2.1
    have eq : b+(r:Int)=u s := by omega
    have vs : vertex (N:=N) s.val=s := Fin.ext (Nat.min_eq_left (by have := s.isLt; omega))
    refine ⟨s.val,hs.1,by rw [vs]; omega,?_⟩
    rw [vs,eq,recaman_level_area_difference u (u s) hs.1.le,hs.2.2]; ring

def clip (k : Nat) (h : Int) : Nat := min k (h-1).toNat

def loss {N} (w : Walk N) (k i : Nat) : Nat :=
  if w.h (i+1)=w.h i+1 then
    if 1 ≤ w.h i ∧ w.h i ≤ (k:Int) ∧ w.good i=false then 1 else 0
  else if w.h i=0 ∨ w.h i=1 then 1 else 0

def spent {N} (w : Walk N) (k i : Nat) := ∑ n ∈ Finset.range i,loss w k n

def budget {N} (w : Walk N) (k i : Nat) := clip k (w.h 0)+spent w k i

theorem budget_zero {N} (w : Walk N) (k : Nat) : budget w k 0=clip k (w.h 0) := by
  simp [budget,spent]
theorem budget_succ {N} (w : Walk N) (k i : Nat) :
    budget w k (i+1)=budget w k i+loss w k i := by
  simp [budget,spent,Finset.sum_range_succ,Nat.add_assoc]
theorem budget_mono {N} (w : Walk N) (k : Nat) : Monotone (budget w k) := by
  apply monotone_nat_of_le_succ
  intro n; rw [budget_succ]; omega

def earns {N} (w : Walk N) (k i : Nat) : Nat :=
  if 1 ≤ w.h i ∧ w.h i ≤ (k:Int) ∧ w.good i=true then 1 else 0
def pays {N} (w : Walk N) (k i : Nat) : Nat :=
  if 0 ≤ w.h i ∧ w.h i ≤ (k:Int)+1 ∧ w.h (i+1)=w.h i-1 then 1 else 0

theorem balance_one {N} (w : Walk N) (k i : Nat) (hi : i < N) (hk : 0 < k) :
    earns w k i+clip k (w.h i)+loss w k i=pays w k i+clip k (w.h (i+1)) := by
  have hw := w.witness i hi
  rcases w.edge i hi with up|dn
  · simp only [earns,pays,loss,clip,up,if_pos rfl]
    cases g : w.good i <;> simp only [g,Bool.false_eq_true,Bool.true_eq_false,and_false,
      and_true,if_false,if_true] <;> split_ifs <;> omega
  · have ng : w.good i=false := by
      cases eq : w.good i with
      | false => rfl
      | true => have up := (hw eq).1; omega
    have neq : w.h i - 1 ≠ w.h i + 1 := by omega
    simp only [earns,pays,loss,clip,dn,ng,Bool.false_eq_true,and_false,if_false,if_neg neq, and_true]
    split_ifs <;> simp_all <;> omega

theorem balance {N} (w : Walk N) (k : Nat) (hk : 0 < k) (i : Nat) (hi : i ≤ N) :
    (∑ n ∈ Finset.range i,earns w k n)+budget w k i =
    (∑ n ∈ Finset.range i,pays w k n)+clip k (w.h i) := by
  induction i with
  | zero => simp [budget_zero]
  | succ i ih =>
    have pre:=ih (by omega)
    have one:=balance_one w k i (by omega) hk
    rw [Finset.sum_range_succ,Finset.sum_range_succ,budget_succ]
    omega
end RecamanExcursionBand

namespace RecamanExcursionBand

theorem loss_affine {N} (w : Walk N) {p t : Nat} (pt : p ≤ t) (bound : t ≤ N) (r q : Nat) :
    (w.a p q-w.a t q)-(w.a p r-w.a t r)=((t:Int)-p)*((q:Int)-r) := by
  induction t,pt using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    have pre:=ih (by omega)
    have st:=w.areaStep t (by omega)
    rw [st q,st r,Nat.cast_add,Nat.cast_one]
    linear_combination pre

theorem height_parity {N} (w : Walk N) {p t : Nat} (pt : p ≤ t) (bound : t ≤ N) :
    (w.h t-w.h p)%2=(((t:Int)-p)%2) := by
  induction t,pt using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    have pre:=ih (by omega)
    rcases w.edge t (by omega) with up|dn <;> rw [Nat.cast_add,Nat.cast_one] <;> omega

theorem loss_halflength {N} (w : Walk N) {p t : Nat} (far : p+1 < t) (bound : t ≤ N)
    (back : w.h p=w.h t) :
    ∃ l : Nat,0 < l ∧ t=p+2*l ∧ ∀ r : Nat,
      w.a p r-w.a t r=(w.a p 0-w.a t 0)+2*(l:Int)*r := by
  have par:=height_parity w (show p ≤ t by omega) bound
  rw [back,sub_self] at par
  let l:=(t-p)/2
  have len : t=p+2*l := by dsimp [l]; omega
  refine ⟨l,by omega,len,?_⟩
  intro r
  have eq:=loss_affine w (show p ≤ t by omega) bound 0 r
  have dur : (t:Int)-p=2*(l:Int) := by omega
  rw [dur,Nat.cast_zero,sub_zero] at eq
  linarith

theorem minimum_excursion_area {N} (w : Walk N) {p t l : Nat} (len : t=p+2*l)
    (pos : 0 < l) (bound : t ≤ N) (floor : w.h p=0)
    (between : ∀ z,p < z → z < t → w.h z < 0) :
    3*(l:Int)-2 ≤ w.a p 0-w.a t 0 := by
  have initialStep:=w.areaStep p (by omega) 0
  have initialNeg:=between (p+1) (by omega) (by omega)
  have secondStep:=w.areaStep (p+1) (by omega) 0
  have pieces (m : Nat) (one : 1 ≤ m) (hi : m ≤ l) :
      3*(m:Int)-2 ≤ w.a p 0-w.a (p+2*m) 0 := by
    induction m,one using Nat.le_induction with
    | base =>
      simp only [Nat.cast_one, Nat.mul_one, Int.ofNat_one, Nat.add_assoc, sub_zero] at initialStep secondStep ⊢
      change w.a (p+2) 0 = w.a (p+1) 0 + (w.h (p+1) - (0:Nat)) at secondStep
      omega
    | succ m one ih =>
      have before:=ih (by omega)
      let a:=p+2*m
      have na:=between a (by dsimp [a]; omega) (by dsimp [a]; omega)
      have nb:=between (a+1) (by dsimp [a]; omega) (by dsimp [a]; omega)
      have pp:=height_parity w (show p ≤ a by dsimp [a]; omega) (show a ≤ N by dsimp [a]; omega)
      rw [floor,sub_zero] at pp
      have even : ((a:Int)-p)%2=0 := by dsimp [a]; omega
      rw [even] at pp
      have sa:=w.areaStep a (by dsimp [a]; omega) 0
      have sb:=w.areaStep (a+1) (by dsimp [a]; omega) 0
      have eq : p+2*(m+1)=a+1+1 := by dsimp [a]; omega
      rw [eq]
      change 3*(m:Int)-2 ≤ w.a p 0-w.a a 0 at before
      omega
  simpa [←len] using pieces l pos le_rfl
theorem limit_distance {N} (w : Walk N) {a b : Nat} (ab : a ≤ b) (bound : b ≤ N) :
    -((b:Int)-a) ≤ w.h b-w.h a ∧ w.h b-w.h a ≤ (b:Int)-a := by
  induction b,ab using Nat.le_induction with
  | base => simp
  | succ b ab ih =>
    obtain ⟨lo,hi⟩:=ih (by omega)
    rcases w.edge b (by omega) with up|dn <;> constructor <;> omega

theorem excursion_upper_parity {N} (w : Walk N) {p t l : Nat} (len : t=p+2*l)
    (bound : t ≤ N) (start : w.h p=0) (finish : w.h t=0) :
    w.a p 0-w.a t 0 ≤ (l:Int)^2 ∧ (w.a p 0-w.a t 0)%2=(l:Int)%2 := by
  let A:=fun q => w.a q 0
  let outer:=fun d => A p-A (p+d)+(A (t-d)-A t)
  have pieces (d : Nat) (hd : d ≤ l) : outer d ≤ (d:Int)^2 ∧ (outer d)%2=(d:Int)%2 := by
    induction d with
    | zero => simp [outer]
    | succ d ih =>
      obtain ⟨upper,par⟩:=ih (by omega)
      let a:=p+d
      let b:=t-(d+1)
      have ax : a < t := by dsimp [a]; omega
      have bx : b < t := by dsimp [b]; omega
      have bb : b+1=t-d := by dsimp [b]; omega
      have aa := w.areaStep a (by omega) 0
      have ba := w.areaStep b (by omega) 0
      have step : outer (d+1)=outer d-w.h a-w.h b := by
        change A p-A (p+(d+1))+(A b-A t)=(A p-A a+(A (t-d)-A t))-w.h a-w.h b
        rw [show p+(d+1)=a+1 from rfl,←bb]
        dsimp [A]; omega
      obtain ⟨al,_⟩:=limit_distance w (show p ≤ a by dsimp [a]; omega) (show a ≤ N by omega)
      obtain ⟨_,br⟩:=limit_distance w bx.le bound
      rw [start] at al
      rw [finish] at br
      have ad : (a:Int) = (p:Int)+d := by simp [a]
      have bd : (b:Int) = (t:Int)-((d:Int)+1) := by dsimp [b]; omega
      have lb : -(d:Int) ≤ w.h a := by omega
      have rb : -(d:Int)-1 ≤ w.h b := by omega
      have pa:=height_parity w (show p ≤ a by dsimp [a]; omega) (show a ≤ N by omega)
      have pb:=height_parity w bx.le bound
      rw [start] at pa
      rw [finish] at pb
      have ap : w.h a%2=(d:Int)%2 := by omega
      have bp : w.h b%2=((d:Int)+1)%2 := by omega
      rw [step]
      constructor
      · push_cast; nlinarith
      · omega
  have final:=pieces l le_rfl
  have mid : t-l=p+l := by omega
  simpa [outer,A,mid] using final

end RecamanExcursionBand

namespace RecamanBandMomentsPhys

structure M where
  length : Nat
  area : Nat
  deriving DecidableEq,Repr

def add (x y : M) : M := ⟨x.length+y.length,x.area+y.area⟩

-- For n primitive excursions the actual semilength is n+e and area is n+3e+2a.
def physical (n : Nat) (x : M) : Prop :=
  (n=0 → x.length=0 ∧ x.area=0) ∧ 2*x.area+x.length ≤ x.length*x.length

theorem physical_add {n m : Nat} {x y : M} (hx : physical n x) (hy : physical m y) :
    physical (n+m) (add x y) := by
  obtain ⟨zx,bx⟩:=hx
  obtain ⟨zy,by'⟩:=hy
  constructor
  · intro zero
    obtain ⟨a,b⟩:=zx (by omega)
    obtain ⟨c,d⟩:=zy (by omega)
    simp [add,a,b,c,d]
  · dsimp [add]
    nlinarith [Nat.zero_le (x.length*y.length)]

theorem physical_small {n : Nat} {x : M} (ok : physical n x) (small : x.length ≤ 1) : x.area=0 := by
  obtain ⟨_,bound⟩:=ok
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp small with eq|eq <;> rw [eq] at bound <;> omega

def light (n : Nat) (x : M) : Bool :=
  decide ((n=0 → x.length=0 ∧ x.area=0) ∧ (x.length ≤ 1 → x.area=0))

theorem light_physical {n : Nat} {x : M} (ok : physical n x) : light n x=true :=
  decide_eq_true ⟨ok.1,physical_small ok⟩

def loss (r n : Nat) (x : M) := (1+2*r)*n+(3+2*r)*x.length+2*x.area

theorem loss_add (r n m : Nat) (x y : M) :
    loss r (n+m) (add x y)=loss r n x+loss r m y := by dsimp [loss,add]; ring

def fits (r n d : Nat) (x : M) := decide (loss r n x=d) && light n x

def choices (r n d : Nat) : List M :=
  (List.range (d+1)).filterMap fun e =>
    let x : M:=⟨e,(d-((1+2*r)*n+(3+2*r)*e))/2⟩
    if fits r n d x then some x else none

theorem mem_choices {r n d : Nat} {x : M} (ok : physical n x) (eq : loss r n x=d) :
    x ∈ choices r n d := by
  apply List.mem_filterMap.mpr
  have hd : x.length ≤ d := by dsimp [loss] at eq; nlinarith
  refine ⟨x.length,List.mem_range.mpr (by omega),?_⟩
  have h : d-((1+2*r)*n+(3+2*r)*x.length)=2*x.area := by dsimp [loss] at eq; omega
  rw [h,show 2*x.area/2=x.area by omega]
  cases x with
  | mk e a =>
    simp only [fits,eq,decide_true,light_physical ok,Bool.true_and,if_true]

-- x and y are the total moments of two intervals.  Choose moments on their intersection.
def allowsCommon (nx ny nz : Nat) (x y : M) (e a : Nat) : Bool :=
  decide (e ≤ x.length ∧ e ≤ y.length ∧ a ≤ x.area ∧ a ≤ y.area) &&
    light nx ⟨x.length-e,x.area-a⟩ && light ny ⟨y.length-e,y.area-a⟩ &&
    light nz ⟨e,a⟩

def pair (nx ny nz : Nat) (x y : M) : Bool :=
  (List.range (min x.length y.length+1)).any fun e =>
    [0,x.area,y.area].any fun a => allowsCommon nx ny nz x y e a

theorem pair_sound (nx ny nz : Nat) (p q z : M)
    (hp : physical nx p) (hq : physical ny q) (hz : physical nz z) :
    pair nx ny nz (add p z) (add q z)=true := by
  apply List.any_eq_true.mpr
  refine ⟨z.length,List.mem_range.mpr (by dsimp [add]; omega),?_⟩
  apply List.any_eq_true.mpr
  have actual : allowsCommon nx ny nz (add p z) (add q z) z.length z.area=true := by
    simpa [allowsCommon,add] using
      (show (light nx p && light ny q && light nz z)=true by
        rw [light_physical hp,light_physical hq,light_physical hz]; rfl)
  by_cases pa : p.length ≤ 1
  · refine ⟨(add p z).area,by simp,?_⟩
    simpa only [show (add p z).area=z.area by simp [add,physical_small hp pa]] using actual
  · by_cases qa : q.length ≤ 1
    · refine ⟨(add q z).area,by simp,?_⟩
      simpa only [show (add q z).area=z.area by simp [add,physical_small hq qa]] using actual
    · refine ⟨0,by simp,?_⟩
      have px : nx ≠ 0 := by intro h; have := (hp.1 h).1; omega
      have qx : ny ≠ 0 := by intro h; have := (hq.1 h).1; omega
      have zx : nz=0 → z.length=0 := fun h => (hz.1 h).1
      simp [allowsCommon,add,light,pa,qa,px,qx]
      exact or_iff_not_imp_left.mpr (fun h => zx (by simpa using h))

def joint (rx ry nx ny nz dx dy : Nat) : Bool :=
  (choices rx (nx+nz) dx).any fun x =>
    (choices ry (ny+nz) dy).any fun y => pair nx ny nz x y

theorem joint_sound (rx ry nx ny nz dx dy : Nat) (p q z : M)
    (hp : physical nx p) (hq : physical ny q) (hz : physical nz z)
    (ex : loss rx (nx+nz) (add p z)=dx) (ey : loss ry (ny+nz) (add q z)=dy) :
    joint rx ry nx ny nz dx dy=true := by
  apply List.any_eq_true.mpr
  refine ⟨add p z,mem_choices (physical_add hp hz) ex,?_⟩
  exact List.any_eq_true.mpr ⟨add q z,mem_choices (physical_add hq hz) ey,pair_sound nx ny nz p q z hp hq hz⟩

end RecamanBandMomentsPhys

namespace RecamanExcursionBand
structure Span where
  left : Nat
  right : Nat
  value : Int
  deriving Repr, DecidableEq
namespace Span
def rev (s : Span) : Span := ⟨s.right,s.left,-s.value⟩
def before (x y : Span) : Bool :=
  decide (y.left ≤ x.left → x.right ≤ y.right → x.value ≤ y.value)
def together (x y z : Span) : Bool :=
  decide (z.left ≤ x.left → x.right ≤ y.left → y.right ≤ z.right → x.value+y.value ≤ z.value)
def check (edges : List Span) (candidate : Span) : Bool :=
  [candidate,candidate.rev].all fun z =>
    edges.all fun x => before x z && edges.all (fun y => together x y z)
def Fits (G : Nat → Int) (x : Span) := x.value=G x.right-G x.left
theorem rev_fits {G x} (h : Fits G x) : Fits G (rev x) := by
  dsimp [Fits,rev] at h ⊢; omega
theorem check_fits {G} (incr : Monotone G) (edges : List Span) (x : Span)
    (hx : Fits G x) (he : ∀ a ∈ edges,Fits G a) : check edges x=true := by
  apply List.all_eq_true.mpr
  intro c hc
  have vc : Fits G c := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    · exact hx
    · exact rev_fits hx
  apply List.all_eq_true.mpr
  intro a ha
  have va:=he a ha
  apply Bool.and_eq_true_iff.mpr
  refine ⟨?_,?_⟩
  · apply decide_eq_true
    intro l r
    have u:=incr l
    have v:=incr r
    dsimp [Fits] at va vc
    omega
  · apply List.all_eq_true.mpr
    intro b hb
    apply decide_eq_true
    intro l m r
    have vb:=he b hb
    have u:=incr l
    have v:=incr m
    have w:=incr r
    dsimp [Fits] at va vb vc
    omega
end Span
end RecamanExcursionBand

namespace RecamanExcursionBand
structure Visit where
  height : Nat
  epoch : Nat
  key : Int
  deriving DecidableEq, Repr

structure Loss where
  level : Nat
  old : Nat
  now : Nat
  value : Int
  deriving DecidableEq, Repr

structure State where
  h : Nat := 0
  t : Nat := 0
  area : Int := 0
  epoch : Nat := 0
  hist : List Visit := []
  bindings : List Loss := []
  cost : Nat := 0
  deriving Repr

def key (s : State) (r : Nat) := s.area - (r:Int)*s.t
def observe (s : State) : Visit := ⟨s.h,s.epoch,key s s.h⟩
def step (s : State) (next debt : Nat) (bs : List Loss) : State :=
  { s with h:=next, t:=s.t+1, area:=s.area+s.h, hist:=observe s::s.hist, bindings:=bs, cost:=s.cost+debt }
def descend (s : State) : State :=
  if s.h=0 then { s with epoch:=s.epoch+1, hist:=observe s::s.hist, cost:=s.cost+1 }
  else step s (s.h-1) (if s.h=1 then 1 else 0) s.bindings

def normalized (b : Loss) : Span :=
  ⟨b.old,b.now,b.value-((b.now:Int)-b.old)*(1+2*(b.level:Int))⟩

def constraints (r : Nat) (bs : List Loss) : List Span :=
  bs.flatMap fun b => if b.level=r then [normalized b,(normalized b).rev] else []

def compatible (bs : List Loss) (x : Loss) : Bool :=
  Span.check (constraints x.level bs) (normalized x)

def credit (s : State) (v : Visit) : Option (List Loss) :=
  let r:=s.h-1
  let diff:=key s r+1-v.key
  if v.height != r then none
  else if v.epoch=s.epoch then if diff=0 then some s.bindings else none
  else
    let x : Loss := ⟨r,v.epoch,s.epoch,diff⟩
    if v.epoch < s.epoch && decide (((s.epoch-v.epoch:Nat):Int)*(1+2*(r:Int)) ≤ diff) &&
        compatible s.bindings x then some (x::s.bindings)
    else none

def debtRise (s : State) := step s (s.h+1) (if s.h=0 then 0 else 1) s.bindings

def credits (s : State) : List (List Loss) :=
  if s.h=0 then [] else s.hist.filterMap (credit s)

def children (s : State) : List State :=
  descend s :: debtRise s :: (credits s).map (step s (s.h+1) 0)

def check (j : Nat) : Nat → State → Bool
  | 0,s => decide (j ≤ s.cost)
  | fuel+1,s => if j ≤ s.cost then true else decide (s.h ≤ j) &&
      (children s).all (check j fuel)

theorem certify {j f : Nat} {s : State} (cheap : ¬j ≤ s.cost) (bounded : s.h ≤ j)
    (kids : (children s).all (check j f)=true) : check j (f+1) s=true := by
  simpa only [check,if_neg cheap,decide_eq_true bounded,Bool.true_and] using kids

def Safe (j : Nat) (s : State) := ∃ f,check j f s=true

theorem safe_height {j s} (hf : Safe j s) (low : s.cost < j) : s.h ≤ j := by
  obtain ⟨f,hf⟩ := hf
  cases f with
  | zero => simp [check,Nat.not_le.mpr low] at hf
  | succ f => exact of_decide_eq_true (Bool.and_eq_true_iff.mp
      (by simpa only [check,if_neg (Nat.not_le.mpr low)] using hf)).1

theorem safe_child {j s q} (hf : Safe j s) (low : s.cost < j) (hq : q ∈ children s) : Safe j q := by
  obtain ⟨f,hf⟩ := hf
  cases f with
  | zero => simp [check,Nat.not_le.mpr low] at hf
  | succ f =>
    simp only [check,if_neg (Nat.not_le.mpr low),Bool.and_eq_true_iff,List.all_eq_true] at hf
    exact ⟨f,hf.2 q hq⟩

theorem down_child (s : State) : descend s ∈ children s := List.mem_cons_self
theorem debt_child (s : State) : debtRise s ∈ children s := List.mem_cons_of_mem _ (List.mem_cons_self)
theorem free_child (s : State) (pos : 0 < s.h) {v bs} (hv : v ∈ s.hist)
    (hc : credit s v=some bs) : step s (s.h+1) 0 bs ∈ children s := by
  apply List.mem_cons_of_mem
  apply List.mem_cons_of_mem
  apply List.mem_map.mpr
  exact ⟨bs,by simpa [credits,Nat.ne_of_gt pos] using List.mem_filterMap.mpr ⟨v,hv,hc⟩,rfl⟩

end RecamanExcursionBand

open Classical in
noncomputable def RecamanExcursionBand.capacityStatement (k : Nat) : Prop :=
  ∀ (N : Nat) (u : Fin (N+1) → Int), finite_walk N u → ∀ b : Int,
    ((finite_walk_witnessed_up_steps u).filter (fun t => b+1 ≤ u t.castSucc ∧ u t.castSucc ≤ b+k)).card ≤ ((finite_walk_down_steps u).filter (fun t => b ≤ u t.castSucc ∧ u t.castSucc ≤ b+k+1)).card

namespace RecamanExcursionBand.Phys
open RecamanBandMomentsPhys
def overlap (x y : Loss) := min x.now y.now-max x.old y.old

def pairOK (x y : Loss) : Bool :=
  if x.now < x.old ∨ y.now < y.old ∨ x=y ∨ x.now ≤ y.old ∨ y.now ≤ x.old then true else
  let k:=overlap x y
  joint x.level y.level (x.now-x.old-k) (y.now-y.old-k) k x.value.toNat y.value.toNat

def singleOK (x : Loss) : Bool :=
  if x.now < x.old then true else !(choices x.level (x.now-x.old) x.value.toNat).isEmpty

def audit : List Loss → Bool
  | [] => true
  | x::xs => singleOK x && xs.all (pairOK x) && audit xs


end RecamanExcursionBand.Phys

namespace RecamanExcursionBand.Phys
open RecamanBandMomentsPhys

/-- Extra semilength and half the excess area of a single primitive floor excursion. -/
theorem excursionMoment {N} (w : Walk N) {p t : Nat} (far : p+1 < t) (bound : t ≤ N)
    (start : w.h p=0) (finish : w.h t=0) (gap : ∀ z,p < z → z < t → w.h z < 0) :
    ∃ x : M,physical 1 x ∧ ∀ r : Nat,w.a p r-w.a t r=(RecamanBandMomentsPhys.loss r 1 x : Int) := by
  obtain ⟨q,qp,qn,aff⟩ := loss_halflength w far bound (start.trans finish.symm)
  have lower := minimum_excursion_area w qn qp bound start gap
  obtain ⟨upper,par⟩ := excursion_upper_parity w qn bound start finish
  let b := w.a p 0-w.a t 0
  let e := q-1
  let a := ((b-(3*(q:Int)-2))/2).toNat
  have ee : (e:Int)=(q:Int)-1 := by dsimp [e];omega
  have aa : 2*(a:Int)=b-(3*(q:Int)-2) := by dsimp [a,b];omega
  refine ⟨⟨e,a⟩,⟨by omega,?_⟩,?_⟩
  · change 2*a+e ≤ e*e
    apply (Nat.cast_le (α:=Int)).mp
    push_cast
    dsimp [b] at aa
    nlinarith only [aa,ee,upper]
  · intro r
    have h := aff r
    change w.a p r-w.a t r=(((1+2*r)*1+(3+2*r)*e+2*a:Nat):Int)
    push_cast
    dsimp [b] at aa
    nlinarith only [aa,ee,h,congrArg (fun z:Int => z*(r:Int)) ee]

structure Clock (off : Nat → Nat → Int) (epoch : Nat) where
  data : Nat → M
  physicallyPossible : ∀ i < epoch,physical 1 (data i)
  tick : ∀ i < epoch,∀ r : Nat,off (i+1) r-off i r=(RecamanBandMomentsPhys.loss r 1 (data i):Int)

def bump (off : Nat → Nat → Int) (n : Nat) (delta : Nat → Int) (i r : Nat) :=
  if i=n+1 then off n r+delta r else off i r

def Clock.initial (off : Nat → Nat → Int) : Clock off 0 where
  data := fun _ => ⟨0,0⟩
  physicallyPossible := by intro i hi;omega
  tick := by intro i hi;omega

def Clock.next {off n} (c : Clock off n) (delta : Nat → Int) (x : M)
    (hx : physical 1 x) (eq : ∀ r : Nat,delta r=(RecamanBandMomentsPhys.loss r 1 x:Int)) : Clock (bump off n delta) (n+1) where
  data := fun i => if i=n then x else c.data i
  physicallyPossible := by
    intro i hi;by_cases h : i=n
    · simpa only [if_pos h] using hx
    · simpa only [if_neg h] using c.physicallyPossible i (by omega)
  tick := by
    intro i hi r;by_cases h : i=n
    · subst i;simp [bump,eq]
    · have lt : i < n := by omega
      simpa [bump,show i+1 ≠ n+1 by omega,show i ≠ n+1 by omega,h] using c.tick i lt r

def portion (f : Nat → M) (start : Nat) : Nat → M
  | 0 => ⟨0,0⟩
  | size+1 => add (portion f start size) (f (start+size))

theorem Clock.range {off n} (c : Clock off n) (a len : Nat) (within : a+len ≤ n) (r : Nat) :
    physical len (portion c.data a len) ∧
    off (a+len) r-off a r=(RecamanBandMomentsPhys.loss r len (portion c.data a len):Int) := by
  induction len with
  | zero => simp [portion,physical,RecamanBandMomentsPhys.loss]
  | succ len ih =>
    obtain ⟨ok,eq⟩ := ih (by omega)
    exact ⟨physical_add ok (c.physicallyPossible _ (by omega)),by
      rw [portion,loss_add,Nat.cast_add]
      have next := c.tick (a+len) (by omega) r
      change off (a+len+1) r-off a r=_
      linarith only [eq,next]⟩

def mass (f : Nat → M) (s : Finset Nat) : M :=
  ⟨∑ i ∈ s,(f i).length,∑ i ∈ s,(f i).area⟩

theorem mass_physical {off n} (c : Clock off n) (s : Finset Nat) (valid : ∀ i ∈ s,i < n) :
    physical s.card (mass c.data s) := by
  induction s using Finset.induction_on with
  | empty => simp [physical,mass]
  | insert i s hi ih =>
    have tail := ih (fun j hj => valid j (Finset.mem_insert_of_mem hj))
    have head := c.physicallyPossible i (valid i (Finset.mem_insert_self ..))
    rw [Finset.card_insert_of_notMem hi]
    convert physical_add tail head using 1
    simp [mass,add,hi,Nat.add_comm]

theorem mass_split (f : Nat → M) (s t : Finset Nat) :
    mass f s=add (mass f (s \ t)) (mass f (s ∩ t)) := by
  have h (F : Nat → Nat) : (∑ i ∈ s,F i) = (∑ i ∈ s \ t,F i)+(∑ i ∈ s ∩ t,F i) := by
    simpa only [Finset.sdiff_union_inter] using Finset.sum_union (f:=F) (Finset.disjoint_sdiff_inter s t)
  exact congrArg₂ M.mk (h (fun i => (f i).length)) (h (fun i => (f i).area))

theorem mass_portion (f : Nat → M) (a k : Nat) :
    mass f (Finset.Ico a (a+k))=portion f a k := by
  induction k with
  | zero => simp [mass,portion]
  | succ k ih =>
    rw [Nat.add_succ,Nat.Ico_succ_right_eq_insert_Ico (by omega),portion,←ih]
    have fresh : a+k ∉ Finset.Ico a (a+k) := by simp
    simp only [mass,add,Finset.sum_insert fresh,Nat.add_comm]

theorem Clock.singleOK_of_fit {off n} (c : Clock off n) (x : Loss)
    (xe : x.now ≤ n) (xx : x.value=off x.now x.level-off x.old x.level) : singleOK x=true := by
  unfold singleOK
  split
  · rfl
  · have endEq : x.old+(x.now-x.old)=x.now := by omega
    obtain ⟨ok,val⟩:=c.range x.old (x.now-x.old) (by omega) x.level
    rw [endEq,←xx] at val
    have eq : RecamanBandMomentsPhys.loss x.level (x.now-x.old) (portion c.data x.old (x.now-x.old))=x.value.toNat := by simpa using congrArg Int.toNat val.symm
    have existsChoice:=mem_choices ok eq
    cases h : choices x.level (x.now-x.old) x.value.toNat with
    | nil => rw [h] at existsChoice;exact False.elim (List.not_mem_nil existsChoice)
    | cons a l => rfl

theorem Clock.pairOK_of_fit {off n} (c : Clock off n) (x y : Loss)
    (xe : x.now ≤ n) (ye : y.now ≤ n)
    (xx : x.value=off x.now x.level-off x.old x.level)
    (yy : y.value=off y.now y.level-off y.old y.level) : pairOK x y=true := by
  unfold pairOK
  split
  · rfl
  · rename_i valid
    let I:=Finset.Ico x.old x.now
    let J:=Finset.Ico y.old y.now
    let P:=I \ J
    let Q:=J \ I
    let Z:=I ∩ J
    have boundedI (i) (hi : i ∈ I) := lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 xe
    have boundedJ (i) (hi : i ∈ J) := lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 ye
    have pc := mass_physical c P (fun i h => boundedI i (Finset.mem_sdiff.mp h).1)
    have qc := mass_physical c Q (fun i h => boundedJ i (Finset.mem_sdiff.mp h).1)
    have zc := mass_physical c Z (fun i h => boundedI i (Finset.mem_inter.mp h).1)
    have val (b : Loss) (ok : b.now ≤ n) (order : b.old ≤ b.now)
        (eq : b.value=off b.now b.level-off b.old b.level) :
        RecamanBandMomentsPhys.loss b.level (Finset.Ico b.old b.now).card (mass c.data (Finset.Ico b.old b.now))=b.value.toNat := by
      have ed : b.old+(b.now-b.old)=b.now := by omega
      obtain ⟨_,h⟩ := c.range b.old (b.now-b.old) (by omega) b.level
      rw [←mass_portion,ed,←eq] at h
      rw [h,Int.toNat_natCast,Nat.card_Ico]
    have ex := val x xe (by omega) xx
    have ey := val y ye (by omega) yy
    have cnt (s t : Finset Nat) : s.card=(s \ t).card+(s ∩ t).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter s t),Finset.sdiff_union_inter]
    change RecamanBandMomentsPhys.loss x.level I.card (mass c.data I)=_ at ex
    change RecamanBandMomentsPhys.loss y.level J.card (mass c.data J)=_ at ey
    rw [cnt I J,mass_split c.data I J] at ex
    rw [cnt J I,mass_split c.data J I,Finset.inter_comm J I] at ey
    have both : I ∩ J=Finset.Ico (max x.old y.old) (min x.now y.now) := by
      ext t
      simp [I,J,Finset.mem_Ico,max_le_iff,lt_min_iff,and_assoc,and_left_comm,and_comm]
    have iz : (I ∩ J).card=overlap x y := by rw [both,Nat.card_Ico];rfl
    have ic : I.card=x.now-x.old := Nat.card_Ico ..
    have jc : J.card=y.now-y.old := Nat.card_Ico ..
    have left : (I \ J).card=x.now-x.old-overlap x y := by have h:=cnt I J;omega
    have right : (J \ I).card=y.now-y.old-overlap x y := by
      have h:=cnt J I;rw [Finset.inter_comm J I] at h;omega
    dsimp only
    rw [←left,←right,←iz]
    exact joint_sound _ _ _ _ _ _ _ _ _ _ pc qc zc ex ey

theorem Clock.audit_fit {off n} (c : Clock off n) (bs : List Loss)
    (fits : ∀ b ∈ bs,b.old ≤ n ∧ b.now ≤ n ∧ b.value=off b.now b.level-off b.old b.level) :
    audit bs=true := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    have fx:=fits x List.mem_cons_self
    have tail (y : Loss) (mem : y ∈ xs) := fits y (List.mem_cons_of_mem _ mem)
    have one:=c.singleOK_of_fit x fx.2.1 fx.2.2
    have two : xs.all (pairOK x)=true := List.all_eq_true.mpr fun y mem =>
      c.pairOK_of_fit x y fx.2.1 (tail y mem).2.1 fx.2.2 (tail y mem).2.2
    simp only [audit,one,two,ih tail,Bool.true_and]

end RecamanExcursionBand.Phys

namespace RecamanExcursionBand.Phys

/-- The parent already checked its readings. A child usually changes none and can add only one. -/
def newReadings (bs cs : List Loss) : Bool :=
  if cs=bs then true else
  match cs with
  | [] => true
  | x::xs => if xs=bs then singleOK x && xs.all (pairOK x) else audit (x::xs)

theorem newReadings_eq (bs cs : List Loss) (ok : audit bs=true) : newReadings bs cs=audit cs := by
  by_cases eq : cs=bs
  · subst cs;simp [newReadings,ok]
  · cases cs with
    | nil => simp [newReadings,audit]
    | cons x xs =>
      by_cases e : xs=bs
      · subst xs;simp [newReadings,eq,audit,ok]
      · simp [newReadings,eq,e]

def explore (j : Nat) : Nat → State → Bool
  | 0,s => decide (j ≤ s.cost)
  | f+1,s => if j ≤ s.cost then true else decide (s.h ≤ j) &&
      (children s).all (fun q => !(newReadings s.bindings q.bindings) || explore j f q)

def check (j f : Nat) (s : State) : Bool := !(audit s.bindings) || explore j f s

def Safe (j : Nat) (s : State) : Prop := ∃ f,check j f s=true

theorem expansion {j f s} (ok : audit s.bindings=true) (low : ¬j ≤ s.cost) :
    check j (f+1) s= (decide (s.h ≤ j) && (children s).all (check j f)) := by
  simp only [check,ok,Bool.not_true,Bool.false_or,explore,if_neg low,newReadings_eq _ _ ok]
  rfl

theorem safe_height {j s} (root : Safe j s) (low : s.cost < j) (real : audit s.bindings=true) : s.h ≤ j := by
  obtain ⟨n,h⟩:=root
  cases n with
  | zero => simp [check,explore,Nat.not_le_of_gt low,real] at h
  | succ n =>
    rw [expansion real (Nat.not_le_of_gt low)] at h
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

theorem safe_child {j s q} (root : Safe j s) (low : s.cost < j) (real : audit s.bindings=true)
    (hq : q ∈ children s) : Safe j q := by
  obtain ⟨n,h⟩:=root
  cases n with
  | zero => simp [check,explore,Nat.not_le_of_gt low,real] at h
  | succ n =>
    rw [expansion real (Nat.not_le_of_gt low)] at h
    exact ⟨n,List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 q hq⟩

end RecamanExcursionBand.Phys

namespace RecamanExcursionBand.Phys

def Fits (off : Nat → Nat → Int) (e : Nat) (bs : List Loss) := ∀ x ∈ bs,
  x.old ≤ e ∧ x.now ≤ e ∧ x.value=off x.now x.level-off x.old x.level

structure Model {N} (w : Walk N) (t : Nat) (s : State) where
  off : Nat → Nat → Int
  height : w.h t=(s.h:Int)
  current : ∀ r,key s r=w.a t r+off s.epoch r
  past : ∀ z < t, ∀ r : Nat,w.h z=r → ∃ v ∈ s.hist,v.height=r ∧ v.epoch ≤ s.epoch ∧
    v.key=w.a z r+off v.epoch r
  fitted : Fits off s.epoch s.bindings
  increasing : ∀ x y : Nat, x ≤ y → y ≤ s.epoch → ∀ r : Nat,
    ((y-x:Nat):Int)*(1+2*(r:Int)) ≤ off y r-off x r

  clock : Clock off s.epoch

theorem Model.valid {N w t s} (m : @Model N w t s) : audit s.bindings=true := m.clock.audit_fit _ m.fitted

def pad : Nat → State
  | 0 => {}
  | n+1 => debtRise (pad n)

theorem pad_h (n : Nat) : (pad n).h=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pad,debtRise,step,ih]
theorem pad_cost (n : Nat) : (pad n).cost=n-1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pad,debtRise,step,ih,pad_h]; split_ifs <;> omega
theorem pad_epoch (n : Nat) : (pad n).epoch=0 := by induction n with
  | zero => rfl
  | succ n ih => exact ih
theorem pad_bind (n : Nat) : (pad n).bindings=[] := by induction n with
  | zero => rfl
  | succ n ih => exact ih
theorem pad_safe {j} (hj : Safe j {}) (n : Nat) (hn : n-1 < j) : Safe j (pad n) := by
  induction n with
  | zero => exact hj
  | succ n ih => exact safe_child (ih (by omega)) (by rw [pad_cost]; omega) (by simp [pad_bind,audit]) (debt_child _)

def startModel {N} (w : Walk N) (t n : Nat) (eq : w.h t=n)
    (empty : ∀ z < t,w.h z < 0) : Model w t (pad n) where
  off := fun _ r => key (pad n) r-w.a t r
  height := by rw [pad_h,eq]
  current := fun _ => by omega
  past := by intro z hz r hr; have := empty z hz; omega
  clock := by rw [pad_epoch];exact Clock.initial _
  fitted := by simp [Fits,pad_bind]
  increasing := by
    intro x y a b r
    rw [pad_epoch] at b
    have zero : y-x=0 := by omega
    simp [zero]

theorem compatible_of_fit {N} {w : Walk N} {t s} (m : Model w t s) (x : Loss)
    (xo : x.old ≤ s.epoch) (xn : x.now ≤ s.epoch)
    (correct : x.value=m.off x.now x.level-m.off x.old x.level) : compatible s.bindings x=true := by
  let r:=x.level
  let e:=s.epoch
  let G:=fun z : Nat => m.off (min z e) r - ((min z e:Nat):Int)*(1+2*(r:Int))
  have inc : Monotone G := by
    intro a b ab
    have le : min a e ≤ min b e := min_le_min_right e ab
    have h:=m.increasing _ _ le (min_le_right _ _) r
    rw [Nat.cast_sub le,sub_mul] at h
    dsimp [G]; linarith
  have norm (b : Loss) (lv : b.level=r) (bo : b.old ≤ e) (bn : b.now ≤ e)
      (value : b.value=m.off b.now b.level-m.off b.old b.level) : Span.Fits G (normalized b) := by
    dsimp [Span.Fits,normalized,G]
    rw [Nat.min_eq_left bo,Nat.min_eq_left bn,value,lv]; ring
  apply Span.check_fits inc _ _ (norm x rfl xo xn correct)
  intro a ha
  obtain ⟨b,hb,ha⟩ := List.mem_flatMap.mp ha
  change a ∈ (if b.level=r then [normalized b,(normalized b).rev] else []) at ha
  split at ha
  · rename_i eq
    have hh := m.fitted b hb
    have yes := norm b eq hh.1 hh.2.1 hh.2.2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · exact yes
    · exact Span.rev_fits yes
  · simp at ha

theorem real_credit {N} {w : Walk N} {t s} (m : Model w t s) (ht : t < N)
    (marked : w.good t=true) (hp : 0 < s.h) :
    ∃ bs,step s (s.h+1) 0 bs ∈ children s ∧ Fits m.off s.epoch bs := by
  let r:=s.h-1
  have hval : w.h t=(r:Int)+1 := by rw [m.height]; dsimp [r]; omega
  obtain ⟨z,hz,hr,ha⟩ := (w.witness t ht marked).2 r hval
  obtain ⟨v,hv,vr,ve,vk⟩ := m.past z hz r hr
  let diff:= key s r+1-v.key
  have de : diff=m.off s.epoch r-m.off v.epoch r := by
    dsimp [diff]; rw [m.current,vk,ha]; ring
  by_cases same : v.epoch=s.epoch
  · have eq : diff=0 := by rw [de,same]; ring
    refine ⟨s.bindings,free_child s hp hv ?_,m.fitted⟩
    simp [credit,vr,r,same,show key s (s.h-1)+1-v.key=0 from eq]
  · let x : Loss := ⟨r,v.epoch,s.epoch,diff⟩
    have lt : v.epoch < s.epoch := by omega
    have le : ((s.epoch-v.epoch:Nat):Int)*(1+2*(r:Int)) ≤ diff := by
      rw [de]; exact m.increasing _ _ ve le_rfl r
    have fit:=compatible_of_fit m x ve le_rfl de
    refine ⟨x::s.bindings,free_child s hp hv ?_,?_⟩
    · change credit s v=some (x::s.bindings)
      simp only [credit,show s.h-1=r from rfl,vr,bne_self_eq_false,Bool.false_eq_true,if_false,if_neg same,lt,
        decide_true,le,Bool.true_and]
      change (if (decide (((s.epoch-v.epoch:Nat):Int)*(1+2*(r:Int)) ≤ diff) && compatible s.bindings x) then some (x::s.bindings) else none) = _
      simp [le,fit]
    · intro b hb
      rcases List.mem_cons.mp hb with h|h
      · subst b; exact ⟨ve,le_rfl,de⟩
      · exact m.fitted b h

def advance {N} {w : Walk N} {p s} (m : Model w p s) (hp : p < N) (n debt : Nat)
    (bs : List Loss) (fit : Fits m.off s.epoch bs) (eq : w.h (p+1)=n) :
    Model w (p+1) (step s n debt bs) where
  off:=m.off
  clock:=m.clock
  height:=eq
  increasing:=m.increasing
  fitted:=fit
  current:=by
    intro r
    have cur:=m.current r
    rw [w.areaStep p hp r,m.height]
    dsimp [key,step] at cur ⊢
    push_cast; linarith
  past:=by
    intro z hz r hr
    by_cases before : z < p
    · obtain ⟨v,mem,vr,ve,vk⟩ := m.past z before r hr
      exact ⟨v,List.mem_cons_of_mem _ mem,vr,ve,vk⟩
    · have ez : z=p := by omega
      subst z
      have er : s.h=r := by have := m.height; omega
      exact ⟨observe s,List.mem_cons_self,er,le_rfl,by simpa [observe,er] using m.current r⟩

def jumpOff (off : Nat → Nat → Int) (epoch : Nat) (delta : Nat → Int) (i r : Nat) :=
  if i=epoch+1 then off epoch r+delta r else off i r

def excursion {N} {w : Walk N} {p s} (m : Model w p s) (t : Nat) (ht : p < t)
    (floor : s.h=0) (atFloor : w.h t=0) (gap : ∀ z,p < z → z < t → w.h z < 0)
    (lost : ∀ r : Nat,1+2*(r:Int) ≤ w.a p r-w.a t r) (x : RecamanBandMomentsPhys.M)
    (px : RecamanBandMomentsPhys.physical 1 x)
    (exactLoss : ∀ r : Nat,w.a p r-w.a t r=(RecamanBandMomentsPhys.loss r 1 x:Int)) : Model w t (descend s) := by
  let d:=fun r => w.a p r-w.a t r
  let f:=jumpOff m.off s.epoch d
  have old (i : Nat) (le : i ≤ s.epoch) (r : Nat) : f i r=m.off i r := by
    simp [f,jumpOff,show i ≠ s.epoch+1 by omega]
  have new (r : Nat) : f (s.epoch+1) r=m.off s.epoch r+d r := by simp [f,jumpOff]
  simp only [descend,if_pos floor]
  refine ⟨f,by simpa [floor] using atFloor,?_,?_,?_,?_,m.clock.next d x px exactLoss⟩
  · intro r
    change key s r=w.a t r+f (s.epoch+1) r
    rw [new,m.current]; dsimp [d]; ring
  · intro z hz r hr
    by_cases before : z < p
    · obtain ⟨v,hv,vr,ve,vk⟩ := m.past z before r hr
      exact ⟨v,List.mem_cons_of_mem _ hv,vr,ve.trans (Nat.le_succ _),by rw [old _ ve]; exact vk⟩
    · have ez : z=p := by by_contra ne; have := gap z (by omega) hz; omega
      subst z
      have er : s.h=r := by have := m.height; omega
      refine ⟨observe s,List.mem_cons_self,er,by exact Nat.le_succ _,?_⟩
      change key s s.h=w.a p r+f s.epoch r
      rw [er,old _ le_rfl,m.current]
  · intro x hx
    obtain ⟨xo,xn,xv⟩ := m.fitted x hx
    exact ⟨xo.trans (Nat.le_succ _),xn.trans (Nat.le_succ _),by rw [old _ xn,old _ xo]; exact xv⟩
  · intro x y xy ye r
    change y ≤ s.epoch+1 at ye
    by_cases yy : y ≤ s.epoch
    · rw [old _ yy,old _ (xy.trans yy)]; exact m.increasing _ _ xy yy r
    · have ey : y=s.epoch+1 := by omega
      subst y
      by_cases xx : x ≤ s.epoch
      · rw [new,old _ xx]
        have before := m.increasing _ _ xx le_rfl r
        have last := lost r
        have sub : s.epoch+1-x=(s.epoch-x)+1 := by omega
        rw [sub,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
        dsimp [d]; linarith
      · have : x=s.epoch+1 := by omega
        subst x; simp

end RecamanExcursionBand.Phys

namespace RecamanExcursionBand.Phys

theorem excursion_loss {N} (w : Walk N) {p t : Nat} (far : p+1 < t) (bound : t ≤ N)
    (floor : w.h p=0) (gap : ∀ z,p < z → z < t → w.h z < 0) (r : Nat) :
    1+2*(r:Int) ≤ w.a p r-w.a t r := by
  have fst:=w.areaStep p (by omega) r
  have snd:=w.areaStep (p+1) (by omega) r
  have neg:=gap (p+1) (by omega) far
  have mono (k : Nat) (lo : p+2 ≤ k) (hi : k ≤ t) : w.a k r ≤ w.a (p+2) r := by
    induction k,lo using Nat.le_induction with
    | base => exact le_rfl
    | succ k lo ih =>
      have st:=w.areaStep k (by omega) r
      have hh:=gap k (by omega) (by omega)
      have pre:=ih (by omega)
      omega
  change w.a (p+2) r = w.a (p+1) r + (w.h (p+1) - (r:Int)) at snd
  have tail:=mono t (by omega) le_rfl
  omega

def Sim {N} (w : Walk N) (k j t : Nat) := ∃ s : State,
  Nonempty (Model w t s) ∧ Safe j s ∧ s.cost ≤ budget w k t

theorem move {N} {w : Walk N} {k j p} (hj : j ≤ k)
    (small : budget w k p < j) (idx : p < N) (next : 0 ≤ w.h (p+1))
    (sim : Sim w k j p) : Sim w k j (p+1) := by
  obtain ⟨s,⟨m⟩,safe,cost⟩ := sim
  have sc : s.cost < j := by omega
  have bound:=safe_height safe sc m.valid
  have hp:=m.height
  rcases w.edge p idx with up|dn
  · have rise : w.h (p+1)=((s.h+1:Nat):Int) := by push_cast; omega
    by_cases free : 0 < s.h ∧ w.good p=true
    · obtain ⟨bs,child,fit⟩ := real_credit m idx free.2 free.1
      refine ⟨_,⟨advance m idx _ 0 bs fit rise⟩,safe_child safe sc m.valid child,?_⟩
      change s.cost+0 ≤ budget w k (p+1)
      rw [budget_succ]; omega
    · let debt:=if s.h=0 then 0 else 1
      have cover : debt ≤ loss w k p := by
        by_cases zero : s.h=0
        · simp [debt,zero]
        · have lo : 1 ≤ w.h p := by omega
          have hi : w.h p ≤ (k:Int) := by omega
          have ng : w.good p=false := by
            cases h : w.good p with
            | false => rfl
            | true => exact False.elim (free ⟨by omega,h⟩)
          simp [loss,up,debt,zero,lo,hi,ng]
      refine ⟨debtRise s,⟨advance m idx _ debt _ m.fitted rise⟩,safe_child safe sc m.valid (debt_child s),?_⟩
      change s.cost+debt ≤ budget w k (p+1)
      rw [budget_succ]; omega
  · have pos : 0 < s.h := by omega
    have nonz : s.h ≠ 0 := by omega
    have drop : w.h (p+1)=((s.h-1:Nat):Int) := by omega
    let debt:=if s.h=1 then 1 else 0
    have cover : debt ≤ loss w k p := by
      by_cases one : s.h=1
      · have eq : w.h p=1 := by omega
        simp [debt,one,loss,dn,eq]
      · simp [debt,one]
    have child:=down_child s
    rw [descend,if_neg nonz] at child
    refine ⟨_,⟨advance m idx _ debt _ m.fitted drop⟩,safe_child safe sc m.valid child,?_⟩
    change s.cost+debt ≤ budget w k (p+1)
    rw [budget_succ]; omega

theorem simulated {N} (w : Walk N) (k j : Nat) (jk : j ≤ k) (root : Safe j {})
    (t : Nat) (endAt : t ≤ N) (nonneg : 0 ≤ w.h t) (small : budget w k t < j) : Sim w k j t := by
  classical
  induction t using Nat.strong_induction_on with
  | h t ih =>
    let prev:=(Finset.range t).filter (fun p => 0 ≤ w.h p)
    by_cases existsPrev : prev.Nonempty
    · let p:=prev.max' existsPrev
      obtain ⟨pt,pnon⟩ := Finset.mem_filter.mp (Finset.max'_mem prev existsPrev)
      change 0 ≤ w.h p at pnon
      have pt' : p < t := Finset.mem_range.mp pt
      have gap : ∀ z,p < z → z < t → w.h z < 0 := by
        intro z zp zt
        by_contra! good
        exact (not_le_of_gt zp) (Finset.le_max' prev z (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr zt,good⟩))
      have psmall : budget w k p < j := lt_of_le_of_lt (budget_mono w k pt'.le) small
      have sim:=ih p pt' (by omega) pnon psmall
      by_cases near : t=p+1
      · rw [near] at nonneg ⊢
        exact move jk psmall (by omega) nonneg sim
      · obtain ⟨s,⟨m⟩,safe,cost⟩ := sim
        have far : p+1 < t := by omega
        have neg:=gap (p+1) (by omega) far
        have ed:=w.edge p (by omega)
        have atP : w.h p=0 := by rcases ed with h|h <;> omega
        have hh : s.h=0 := by have := m.height; omega
        have pre:=gap (t-1) (by omega) (by omega)
        have ee:=w.edge (t-1) (by omega)
        rw [show t-1+1=t by omega] at ee
        have endFloor : w.h t=0 := by rcases ee with h|h <;> omega
        have delta : loss w k p=1 := by simp [loss,atP,show w.h (p+1) ≠ 1 by omega]
        have spentAt:=budget_mono w k (show p+1 ≤ t by omega)
        rw [budget_succ,delta] at spentAt
        obtain ⟨x,px,dx⟩ := excursionMoment w far endAt atP endFloor gap
        refine ⟨descend s,⟨excursion m t pt' hh endFloor gap (excursion_loss w far endAt atP gap) x px dx⟩,
          safe_child safe (by omega) m.valid (down_child _),?_⟩
        simp [descend,hh]; omega
    · have empty : ∀ z < t,w.h z < 0 := by
        intro z hz; by_contra! good
        exact existsPrev ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz,good⟩⟩
      let n:=(w.h t).toNat
      have hn : w.h t=(n:Int) := by dsimp [n]; omega
      have cost : n-1 ≤ budget w k t := by
        by_cases initial : t=0
        · subst t
          rw [budget_zero] at small ⊢
          dsimp [clip,n] at small ⊢
          omega
        · have pre:=empty (t-1) (by omega)
          have edge:=w.edge (t-1) (by omega)
          rw [show t-1+1=t by omega] at edge
          have : n=0 := by rcases edge with h|h <;> omega
          simp [this]
      exact ⟨pad n,⟨startModel w t n hn empty⟩,pad_safe root n (by omega),by rwa [pad_cost]⟩

theorem capacity {N} (w : Walk N) (k : Nat) (hk : 0 < k)
    (roots : ∀ j, 1 ≤ j → j ≤ k → Safe j {}) :
    (∑ n ∈ Finset.range N,earns w k n) ≤ ∑ n ∈ Finset.range N,pays w k n := by
  have bal:=balance w k hk N le_rfl
  by_contra! bad
  let j:=clip k (w.h N)
  have small : budget w k N < j := by dsimp [j]; omega
  have nonneg : 0 ≤ w.h N := by dsimp [j,clip] at small; omega
  have jk : j ≤ k := min_le_left .. 
  obtain ⟨s,⟨m⟩,safe,cost⟩ := simulated w k j jk (roots j (by omega) jk) N le_rfl nonneg small
  have bound:=safe_height safe (lt_of_le_of_lt cost small) m.valid
  have height:=m.height
  dsimp [j,clip] at small bound
  omega
end RecamanExcursionBand.Phys

namespace RecamanExcursionBand.Phys
theorem actual_band (k : Nat) (hk : 0 < k) (roots : ∀ j,1 ≤ j → j ≤ k → Safe j {}) :
    RecamanExcursionBand.capacityStatement k := by
  classical
  intro N u hu b
  let w:=fromWalk u hu b
  let W:=finite_walk_witnessed_up_steps u
  let D:=finite_walk_down_steps u
  have eqH (i : Fin N) : w.h i.val=u i.castSucc-b := by
    change u (vertex i.val)-b=_
    rw [show vertex (N:=N) i.val=i.castSucc from Fin.ext (Nat.min_eq_left i.isLt.le)]
  have eqNext (i : Fin N) : w.h (i.val+1)=u i.succ-b := by
    change u (vertex (i.val+1))-b=_
    rw [show vertex (N:=N) (i.val+1)=i.succ from Fin.ext (Nat.min_eq_left (by have:=i.isLt; omega))]
  have eqG (i : Fin N) : w.good i.val=true ↔ i ∈ W := by
    change (if hi:i.val < N then decide ((⟨i.val,hi⟩:Fin N) ∈ W) else false)=true ↔ _
    simp [i.isLt]
  have l (i : Fin N) : earns w k i.val=
      if i ∈ W ∧ b+1 ≤ u i.castSucc ∧ u i.castSucc ≤ b+k then 1 else 0 := by
    simp only [earns,eqH]
    have iff : (1 ≤ u i.castSucc-b ∧ u i.castSucc-b ≤ (k:Int) ∧ w.good i.val=true) ↔
        i ∈ W ∧ b+1 ≤ u i.castSucc ∧ u i.castSucc ≤ b+k := by rw [eqG]; constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> exact ⟨by first | assumption | omega,by first | assumption | omega,by first | assumption | omega⟩
    simp only [iff]
  have d (i : Fin N) : pays w k i.val=
      if i ∈ D ∧ b ≤ u i.castSucc ∧ u i.castSucc ≤ b+k+1 then 1 else 0 := by
    simp only [pays,eqH,eqNext]
    have mem : i ∈ D ↔ u i.succ=u i.castSucc-1 := by simp [D,finite_walk_down_steps]
    have iff : (0 ≤ u i.castSucc-b ∧ u i.castSucc-b ≤ (k:Int)+1 ∧ u i.succ-b=u i.castSucc-b-1) ↔
        i ∈ D ∧ b ≤ u i.castSucc ∧ u i.castSucc ≤ b+k+1 := by rw [mem]; omega
    simp only [iff]
  have cap:=capacity w k hk roots
  rw [←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range] at cap
  simp_rw [l,d] at cap
  simp only [Finset.sum_boole] at cap
  have wset : Finset.univ.filter (fun i : Fin N => i ∈ W ∧ b+1 ≤ u i.castSucc ∧ u i.castSucc ≤ b+k)=
      W.filter (fun i => b+1 ≤ u i.castSucc ∧ u i.castSucc ≤ b+k) := by ext; simp
  have dset : Finset.univ.filter (fun i : Fin N => i ∈ D ∧ b ≤ u i.castSucc ∧ u i.castSucc ≤ b+k+1)=
      D.filter (fun i => b ≤ u i.castSucc ∧ u i.castSucc ≤ b+k+1) := by ext; simp
  rwa [wset,dset] at cap
end RecamanExcursionBand.Phys

namespace RecamanExcursionBand.Phys
theorem branchCertificate {j f : Nat} {s : State} (cheap : ¬j ≤ s.cost) (inside : s.h ≤ j)
    (kids : (children s).all (check j f)=true) : check j (f+1) s=true := by
  cases h : audit s.bindings with
  | false => simp [check,h]
  | true => rw [expansion h cheap,decide_eq_true inside,kids];rfl
end RecamanExcursionBand.Phys

theorem recaman_height_band_certificate_implies_capacity (k : Nat) (hk : 0 < k)
    (roots : ∀ j, 1 ≤ j → j ≤ k → ∃ fuel, RecamanExcursionBand.Phys.check j fuel {} = true) :
    ∀ (N : Nat) (u : Fin (N+1) → Int), finite_walk N u → ∀ b : Int,
    ((finite_walk_witnessed_up_steps u).filter (fun t => b+1 ≤ u t.castSucc ∧ u t.castSucc ≤ b+k)).card ≤
    ((finite_walk_down_steps u).filter (fun t => b ≤ u t.castSucc ∧ u t.castSucc ≤ b+k+1)).card := by
  exact RecamanExcursionBand.Phys.actual_band k hk roots
