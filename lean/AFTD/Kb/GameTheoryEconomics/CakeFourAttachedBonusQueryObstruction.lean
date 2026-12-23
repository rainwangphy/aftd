import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeFourConnectedBonusQueryObstruction
import AFTD.Kb.GameTheoryEconomics.CakeFourRationalBonusObstruction
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile

/-!
# cake_four_attached_bonus_query_obstruction

Topic: fair_division   Node: c16f3c1653e8

Provenance: original. Related work: OP-4191 and IN-2644. The four-agent moving-knife procedure in Cake division with minimal cuts (https://www.sciencedirect.com/science/article/pii/S0165489604000502) permits a circular allocation. The finite-protocol impossibility in https://walterstromquist.com/FiniteMethodsDSP.pdf treats connected shares on a line. The present bounded-query lower bound allows a circular allocation or a trimmer to receive an interval plus an attachment, extending cake_four_connected_bonus_query_obstruction. Experiment 75796.

For all natural numbers K and T and every two-type decision tree p of type RwCakeProtocol 2 with rw_cake_queries_le T p, there is a profile μ of two measures satisfying is_cake_profile with the following properties. For every 0 ≤ x ≤ y ≤ 1, the real measure of [x,y] under μ 0 equals y−x and that under μ 1 lies between 100/101 and 101/100 times y−x inclusive. There is a failing run of p, defined recursively below.
At an Eval node for i,x,y use the child at the real measure of [x,y] for μ i. At a Cut node for i,x,r either some y with x ≤ y ≤ 1 and real measure r for [x,y] under μ i has a failing child at some y, or no such y exists and the child at none fails.
At a leaf with fields k,t,owner, ignore k and owner. Take S to consist of 0,1 and the real numbers t(j) for all natural j ≤ K. The leaf fails if for every a,b,c,d,e,f in S with 0 ≤ a ≤ b ≤ c ≤ d ≤ e ≤ f ≤ 1 and every r in Fin 2 satisfying either (b=c and d=e) or (r=0 and a=0 and either b=c or d=e), the following test fails. Put V(x) equal to the pair of four times the real measures of [0,x] under μ 0 and μ 1 in that order. Write U=V(b)−V(a), W=V(d)−V(c), Z=V(f)−V(e). None of the triples (u,v,w)=(U,W,Z),(U,Z,W),(W,Z,U) passes the test. Write subscripts 1 and 2 for the two coordinates. For r=0 passing means u₁=v₁, w₁≤u₁, u₂≤w₂, v₂≤w₂ and u₂+v₂+2w₂=4. For r=1 passing means u₂=v₂, w₂≤u₂, 4−u₂−v₂−w₂≤u₂, u₁≤w₁, v₁≤w₁ and u₁+v₁+2w₁=4.
-/

open MeasureTheory Finset Filter Topology CakeHoles CakeMoving
namespace CakeBands
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 2400

def tie (a b c d : ℝ) := b-a = d-c ∨ c-b = a+4-d ∨ a = c-b+4-d

def Free (P : Graph) :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P,
    a.1 < b.1 → b.1 < c.1 → c.1 < d.1 →
    tie a.1 b.1 c.1 d.1 → tie a.2 b.2 c.2 d.2 → False

def hits (a b c : ℝ) : Finset ℝ :=
  {a+b-c,a-b+c,b+c-a,a+b+c-4,4-a+b-c,4+a-b-c,4-a-b+c,4-a+b+c,4+a-b+c,4+a+b-c,
    a+b-c-4,a-b+c-4,b+c-a-4}

def avoidSet (P : Graph) (f : Pt → ℝ) :=
  (P ×ˢ P ×ˢ P).biUnion (fun q => hits (f q.1) (f q.2.1) (f q.2.2))

lemma expand {P : Graph} {f : Pt → ℝ} {a b c d : Pt} (e : tie (f a) (f b) (f c) (f d))
    (z : Pt) (hz : f z ∉ avoidSet P f)
    (u : (a=z ∧ b ∈ P ∧ c ∈ P ∧ d ∈ P) ∨ (b=z ∧ a ∈ P ∧ c ∈ P ∧ d ∈ P) ∨
      (c=z ∧ a ∈ P ∧ b ∈ P ∧ d ∈ P) ∨ (d=z ∧ a ∈ P ∧ b ∈ P ∧ c ∈ P)) : False := by
  have k (x y w : Pt) (i : x ∈ P) (j : y ∈ P) (l : w ∈ P) : f z ∉ hits (f x) (f y) (f w) :=
    fun h => hz (mem_biUnion.mpr ⟨(x,y,w),by simp [i,j,l],h⟩)
  rcases u with ⟨rfl,i,j,l⟩|⟨rfl,i,j,l⟩|⟨rfl,i,j,l⟩|⟨rfl,i,j,l⟩ <;>
    have m := k _ _ _ i j l <;> simp only [hits,mem_insert,mem_singleton,not_or] at m
  all_goals
    rcases m with ⟨m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,m11,m12,m13⟩
    rcases e with e|e|e
  all_goals first | (apply m1; linarith only [e]) | (apply m2; linarith only [e]) | (apply m3; linarith only [e]) | (apply m4; linarith only [e]) | (apply m5; linarith only [e]) | (apply m7; linarith only [e]) | (apply m10; linarith only [e]) | (apply m13; linarith only [e])

lemma freeIns {P : Graph} (g : Free P) (z : Pt)
    (h : z.1 ∉ avoidSet P Prod.fst ∨ z.2 ∉ avoidSet P Prod.snd) : Free (insert z P) := by
  intro a ha b hb c hc d hd ab bc cd x y
  have ins : (a=z ∧ b ∈ P ∧ c ∈ P ∧ d ∈ P) ∨ (b=z ∧ a ∈ P ∧ c ∈ P ∧ d ∈ P) ∨
      (c=z ∧ a ∈ P ∧ b ∈ P ∧ d ∈ P) ∨ (d=z ∧ a ∈ P ∧ b ∈ P ∧ c ∈ P) := by
    rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb <;>
      rcases mem_insert.mp hc with rfl|hc <;> rcases mem_insert.mp hd with rfl|hd
    all_goals first | linarith only [ab,bc,cd] | tauto | exact (g _ ha _ hb _ hc _ hd ab bc cd x y).elim
  rcases h with p|p
  · exact expand (f:=Prod.fst) (a:=a) (b:=b) (c:=c) (d:=d) x z p ins
  exact expand (f:=Prod.snd) (a:=a) (b:=b) (c:=c) (d:=d) y z p ins

def bit (j : ℤ) : ℝ := (↑(j%2) : ℝ)
def step (j : ℤ) : ℝ := 2 * bit j - j
def liftPt (j : ℤ) (p : Pt) (d : ℝ) : Pt :=
  (p.1-j+j*d,p.2-j-step j*d)

lemma stepInj : Function.Injective step := by
  intro a b e
  unfold step bit at e
  have v : 2*(a%2)-a=2*(b%2)-b := by exact_mod_cast e
  omega

lemma parity (j : ℤ) : bit j = 0 ∨ bit j = 1 := by
  unfold bit
  rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with h|h <;> simp [h]

lemma nxt (j : ℤ) : bit (j+1) = 1-bit j := by
  unfold bit
  exact_mod_cast (show (j+1)%2=1-j%2 by omega)

def Cones (D : ℝ) (P : Graph) (z : Pt → ℤ) (d : ℝ) :=
  D/2 < d ∧ d < D ∧
  (∀ p ∈ P, |(liftPt (z p) p d).2 - (liftPt (z p) p d).1| < D/10) ∧
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
    Edge (liftPt (z p) p d) (liftPt (z q) q d) ∨ Edge (liftPt (z q) q d) (liftPt (z p) p d)

lemma far {D d : ℝ} {P : Graph} {z : Pt → ℤ} (f : Cones D P z d)
    {p : Pt} (m : p ∈ P) :
    |p.2-p.1-2*bit (z p)*d| < D/10 ∧ |p.2-p.1| < 3*D := by
  have k := abs_lt.mp (f.2.2.1 p m)
  simp only [liftPt,step] at k
  have l := f.1
  have u := f.2.1
  constructor
  · exact abs_lt.mpr (by constructor <;> linarith)
  rcases parity (z p) with h|h <;> rw [h] at k <;> exact abs_lt.mpr (by constructor <;> linarith)

lemma monoEdge {p q : Pt} (e : Edge p q) : p.1 < q.1 ∧ p.2 < q.2 := by
  unfold Edge at e
  constructor <;> linarith

lemma openEdge {f g : ℝ → Pt} {d : ℝ} (cf : Continuous f) (cg : Continuous g)
    (h : Edge (f d) (g d)) : ∀ᶠ e in 𝓝 d, Edge (f e) (g e) := by
  exact (below (f:=fun e => 100*((g e).1-(f e).1)) (g:=fun e => 101*((g e).2-(f e).2))
    (by fun_prop) (by fun_prop) h.1).and
    (below (f:=fun e => 100*((g e).2-(f e).2)) (g:=fun e => 101*((g e).1-(f e).1))
      (by fun_prop) (by fun_prop) h.2)

lemma conesOpen {D d : ℝ} {P : Graph} {z : Pt → ℤ} (f : Cones D P z d) :
    ∀ᶠ e in 𝓝 d, Cones D P z e := by
  let g (p : Pt) := liftPt (z p) p
  have cont (p : Pt) : Continuous (g p) := by unfold g liftPt; fun_prop
  apply Filter.Eventually.and (lt_mem_nhds f.1)
  apply Filter.Eventually.and (gt_mem_nhds f.2.1)
  apply Filter.Eventually.and
  · apply (P.eventually_all).mpr
    intro p m
    exact below (f:=fun e => |(g p e).2 - (g p e).1|) (g:=fun _ => D/10)
      (by have := cont p; fun_prop) continuous_const (f.2.2.1 p m)
  apply P.eventually_all.mpr
  intro p m
  apply P.eventually_all.mpr
  intro q n
  by_cases ne : p=q
  · exact Eventually.of_forall (fun _ h => (h ne).elim)
  rcases f.2.2.2 p m q n ne with h|h
  · exact (openEdge (cont p) (cont q) h).mono (fun _ e _ => .inl e)
  exact (openEdge (cont q) (cont p) h).mono (fun _ e _ => .inr e)

lemma fill {P : Graph} {x r : ℝ} (posr : 0 < r) (ne : P.Nonempty)
    (tg : Tight P) (band : ∀ p ∈ P, |p.2-p.1| < r)
    (free : ∀ p ∈ P, p.1 ≠ x) (skip : Finset ℝ) (s : ℝ) :
    ∃ y : ℝ, y+s ∉ skip ∧ |y-x| < r ∧
      ∀ p ∈ P, Edge p (x,y) ∨ Edge (x,y) p := by
  obtain ⟨a,ma,l⟩ := P.exists_max_image (fun p => botY p x) ne
  obtain ⟨b,mb,h⟩ := P.exists_min_image (fun p => topY p x) ne
  have r1 : botY a x < x+r := by
    have k := abs_lt.mp (band _ ma)
    unfold botY
    rcases le_total a.1 x with v|v
    · linarith [min_le_left (100*(x-a.1)/101) (101*(x-a.1)/100)]
    linarith [min_le_right (100*(x-a.1)/101) (101*(x-a.1)/100)]
  have r2 : x-r < topY b x := by
    have k := abs_lt.mp (band _ mb)
    unfold topY
    rcases le_total b.1 x with v|v
    · linarith [le_max_right (100*(x-b.1)/101) (101*(x-b.1)/100)]
    linarith [le_max_left (100*(x-b.1)/101) (101*(x-b.1)/100)]
  have gap : max (botY a x) (x-r) < min (topY b x) (x+r) :=
    max_lt (lt_min (room (tg _ ma _ mb) (free _ ma)) r1) (lt_min r2 (by linarith))
  obtain ⟨q,lo,hi,out⟩ := avoid skip _ _ (add_lt_add_left gap s)
  have lo' := max_lt_iff.mp (show max (botY a x) (x-r) < q-s by linarith)
  have hi' := lt_min_iff.mp (show (q:ℝ)-s < min (topY b x) (x+r) by linarith)
  refine ⟨q-s,by simpa using out,abs_lt.mpr (by constructor <;> linarith),?_⟩
  intro p m
  rcases between ((l p m).trans_lt lo'.1) (hi'.1.trans_le (h p m)) with e|e
  · exact (free p m (congrArg Prod.fst e)).elim
  exact e

def window (b M x : ℝ) (j : ℤ) := b+j+M ≤ x ∧ x ≤ b+j+1-M

lemma shiftWindow (b M x : ℝ) (p : 0 < M) (s : M ≤ 1/16) :
    ∃ c : ℝ, ∃ j : ℤ, |c-b| ≤ 2*M ∧ window c (2*M) x j := by
  let j := ⌊x-b⌋
  have a : (j:ℝ) ≤ x-b := Int.floor_le _
  have v : x-b < j+1 := Int.lt_floor_add_one _
  rcases le_total x (b+j+1/2) with l|l
  · exact ⟨b-2*M,j,abs_le.mpr (by constructor <;> linarith),by unfold window; constructor <;> linarith⟩
  exact ⟨b+2*M,j,abs_le.mpr (by constructor <;> linarith),by unfold window; constructor <;> linarith⟩

structure Chart (D M : ℝ) (P : Graph) : Prop where
  positive : 0 < D
  lower : 1000 * D ≤ M
  upper : M ≤ 1/16
  start : ((0,0) : Pt) ∈ P
  stop : ((4,4) : Pt) ∈ P
  free : Free P
  frame : ∃ (b : ℝ) (z : Pt → ℤ) (d : ℝ), z (0,0) = 0 ∧ z (4,4) = 4 ∧
    (∀ p ∈ P, window b M p.1 (z p)) ∧ Cones D P z d


lemma rankMono {b M x y : ℝ} {j k : ℤ}
    (p : 0 < M) (a : window b M x j) (v : window b M y k) (xy : x ≤ y) : j ≤ k := by
  by_contra! h
  have w : (k:ℝ)+1 ≤ j := by exact_mod_cast h
  linarith [a.1,v.2]

lemma Chart.tight {D M : ℝ} {P : Graph} (g : Chart D M P) : Tight P := by
  obtain ⟨b,z,d,_,_,w,f⟩ := g.frame
  have one (p : Pt) (m : p ∈ P) (q : Pt) (n : q ∈ P) (h : z p < z q) : Edge p q := by
    have v : (z p:ℝ)+1 ≤ z q := by exact_mod_cast h
    have a := abs_lt.mp (far f m).2
    have c := abs_lt.mp (far f n).2
    unfold Edge
    constructor <;> linarith [(w p m).2,(w q n).1,g.lower,g.positive]
  intro p m q n
  rcases eq_or_ne p q with e|ne
  · exact .inl e
  rcases lt_trichotomy (z p) (z q) with l|e|l
  · exact .inr (.inl (one p m q n l))
  · have a := f.2.2.2 p m q n ne
    rw [e] at a
    simp only [Edge,liftPt] at a
    right
    rcases a with k|k
    · left; unfold Edge; constructor <;> linarith
    right; unfold Edge; constructor <;> linarith
  exact .inr (.inr (one q n p m l))

lemma Chart.reduce {D M N : ℝ} {P : Graph} (g : Chart D M P) (l : 1000 * D ≤ N)
    (u : N ≤ M) : Chart D N P := by
  obtain ⟨b,z,d,a,h,w,f⟩ := g.frame
  refine ⟨g.positive,l,u.trans g.upper,g.start,g.stop,g.free,b,z,d,a,h,?_,f⟩
  intro p m
  unfold window
  constructor <;> linarith [(w p m).1,(w p m).2]

lemma init {D M : ℝ} (p : 0 < D) (l : 1000 * D ≤ M) (u : M ≤ 1/16) :
    Chart D M {(0,0),(4,4)} := by
  let z (x : Pt) : ℤ := if x.1=0 then 0 else 4
  refine ⟨p,l,u,by simp,by simp,?_, -1/2,z,3*D/4,by simp [z],by norm_num [z],?_,?_⟩
  · intro a ha b hb c hc d hd ab bc cd
    simp only [mem_insert,mem_singleton] at ha hb hc
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
      simp only at ab bc <;> linarith
  · intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> norm_num [z,window] <;> (try constructor) <;> linarith
  refine ⟨by linarith,by linarith,?_,?_⟩
  · intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> norm_num [z,liftPt,step,bit,abs_lt] <;> linarith
  intro a ha b hb ne
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact (ne rfl).elim
  · left; norm_num [z,liftPt,step,bit,Edge]; linarith
  · right; norm_num [z,liftPt,step,bit,Edge]; linarith
  exact (ne rfl).elim

lemma adjust {P : Graph} {D d : ℝ} {z : Pt → ℤ} (f : Cones D P z d)
    (j : ℤ) (i : Fin 2) (x : ℝ) (old : ∀ p ∈ P, coord i p ≠ x) :
    ∃ e : ℝ, Cones D P z e ∧ ∀ p ∈ P,
      coord i (liftPt (z p) p e) ≠ coord i (liftPt j (x,x) e) := by
  have each (p : Pt) (m : p ∈ P) :
      ∀ᶠ e in 𝓝[>] d, coord i (liftPt (z p) p e) ≠ coord i (liftPt j (x,x) e) := by
    by_cases eq : coord i (liftPt (z p) p d) = coord i (liftPt j (x,x) d)
    · filter_upwards [self_mem_nhdsWithin] with e de
      change d < e at de
      intro h
      have op := old p m
      simp only [coord,liftPt] at h eq op
      split at h <;> rename_i hi <;> simp only [hi, if_true,if_false] at eq op
      · have hh : ((z p:ℝ)-j)*(e-d) = 0 := by linarith
        have k : z p = j := by exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr de.ne'))
        rw [k] at h
        exact op (by linarith)
      have hh : (step (z p)-step j)*(e-d) = 0 := by linarith
      have k := stepInj (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr de.ne')))
      rw [k] at h
      exact op (by linarith)
    have cont (u : Pt) (k : ℤ) : Continuous (fun h => coord i (liftPt k u h)) := by
      unfold coord liftPt; split <;> fun_prop
    exact (show ∀ᶠ e in 𝓝 d, coord i (liftPt (z p) p e) ≠ coord i (liftPt j (x,x) e) from
      (isOpen_ne_fun (cont p (z p)) (cont (x,x) j)).mem_nhds eq).filter_mono nhdsWithin_le_nhds
  exact (((conesOpen f).filter_mono nhdsWithin_le_nhds).and (P.eventually_all.mpr each)).exists


lemma choosePt {P : Graph} {D d : ℝ} {z : Pt → ℤ} (pD : 0 < D)
    (ne : P.Nonempty) (f : Cones D P z d)
    (j : ℤ) (i : Fin 2) (x : ℝ) (old : ∀ p ∈ P,
      coord i (liftPt (z p) p d) ≠ coord i (liftPt j (x,x) d)) :
    ∃ a : Pt, coord i a = x ∧ (a.1 ∉ avoidSet P Prod.fst ∨ a.2 ∉ avoidSet P Prod.snd) ∧
      |(liftPt j a d).2-(liftPt j a d).1| < D/10 ∧
      ∀ p ∈ P, Edge (liftPt (z p) p d) (liftPt j a d) ∨ Edge (liftPt j a d) (liftPt (z p) p d) := by
  let V (p : Pt) := liftPt (z p) p d
  let S := P.image V
  have nt : S.Nonempty := ne.image V
  have tg : Tight S := by
    intro a ma b mb
    obtain ⟨p,m,rfl⟩ := mem_image.mp ma
    obtain ⟨q,n,rfl⟩ := mem_image.mp mb
    rcases eq_or_ne p q with e|k
    · exact .inl (congrArg V e)
    exact .inr (f.2.2.2 p m q n k)
  have band (q : Pt) (n : q ∈ S) : |q.2-q.1| < D/10 := by
    obtain ⟨p,m,rfl⟩ := mem_image.mp n
    exact f.2.2.1 p m
  have free (q : Pt) (n : q ∈ S) : coord i q ≠ coord i (liftPt j (x,x) d) := by
    obtain ⟨p,m,rfl⟩ := mem_image.mp n
    exact old p m
  by_cases hi : i=0
  · have fr (q : Pt) (n : q ∈ S) : q.1 ≠ x-j+j*d := by simpa [coord,hi,liftPt] using free q n
    obtain ⟨y,sk,err,edge⟩ := fill (by linarith : 0 < D/10) nt tg band fr
      (avoidSet P Prod.snd) (j+step j*d)
    let a : Pt := (x,y+(j+step j*d))
    have t : liftPt j a d = (x-j+j*d,y) := by simp [a,liftPt]; ring
    refine ⟨a,by simp [coord,hi,a],.inr sk,?_,?_⟩
    · rw [t]; exact err
    intro p m
    rw [t]
    exact edge (V p) (mem_image_of_mem _ m)
  have fr (q : Pt) (n : q ∈ S.image Prod.swap) : q.1 ≠ x-j-step j*d := by
    obtain ⟨p,m,rfl⟩ := mem_image.mp n
    simpa [coord,hi,liftPt] using free p m
  have rev (q : Pt) (n : q ∈ S.image Prod.swap) : |q.2-q.1| < D/10 := by
    obtain ⟨p,m,rfl⟩ := mem_image.mp n
    simpa [abs_sub_comm] using band p m
  obtain ⟨y,sk,err,edge⟩ := fill (by linarith : 0 < D/10) (nt.image _) (revT tg) rev fr
    (avoidSet P Prod.fst) (j-j*d)
  let a : Pt := (y+(j-j*d),x)
  have t : liftPt j a d = (y,x-j-step j*d) := by simp [a,liftPt]; ring
  refine ⟨a,by simp [coord,hi,a],.inl sk,?_,?_⟩
  · rw [t,abs_sub_comm]; exact err
  intro p m
  rw [t]
  rcases edge (V p).swap (mem_image_of_mem _ (mem_image_of_mem _ m)) with k|k
  · exact .inl k.symm
  exact .inr k.symm

lemma observe {D M : ℝ} {P : Graph} (g : Chart D (4*M) P) (lo : 1000*D ≤ M)
    (i : Fin 2) (x : ℝ) :
    ∃ Q : Graph, Chart D M Q ∧ P ⊆ Q ∧ ∃ a ∈ Q, coord i a = x := by
  have pp := g.positive
  have u := g.upper
  have pm : 0 < M := by linarith
  by_cases old : ∃ a ∈ P, coord i a = x
  · exact ⟨P,g.reduce lo (by linarith),Subset.rfl,old⟩
  push Not at old
  obtain ⟨b,z,d,h0,h4,w,f⟩ := g.frame
  obtain ⟨c,j,shift,wx⟩ := shiftWindow b M x pm (by linarith)
  obtain ⟨e,k,n⟩ := adjust f j i x old
  obtain ⟨a,ax,avoid,err,edge⟩ := choosePt pp ⟨_,g.start⟩ k j i x n
  have fresh (p : Pt) (m : p ∈ P) : p ≠ a := fun h => old p m (h.symm ▸ ax)
  let y := Function.update z a j
  have ya : y a = j := Function.update_self _ _ _
  have yz (p : Pt) (m : p ∈ P) : y p = z p := Function.update_of_ne (fresh _ m) _ _
  have F : Cones D (insert a P) y e := by
    refine ⟨k.1,k.2.1,?_,?_⟩
    · intro p m
      rcases mem_insert.mp m with rfl|t
      · rwa [ya]
      rw [yz _ t]; exact k.2.2.1 _ t
    intro p m q v ne
    rcases mem_insert.mp m with h|h <;> rcases mem_insert.mp v with r|r
    · exact (ne (h.trans r.symm)).elim
    · rw [h,ya,yz q r]; exact (edge q r).symm
    · rw [r,ya,yz p h]; exact edge p h
    rw [yz p h,yz q r]; exact k.2.2.2 p h q r ne
  refine ⟨insert a P,⟨pp,lo,by linarith,mem_insert_of_mem g.start,mem_insert_of_mem g.stop,
    freeIns g.free a avoid,c,y,e,(yz _ g.start).trans h0,(yz _ g.stop).trans h4,?_,F⟩,
      subset_insert _ _,a,mem_insert_self _ _,ax⟩
  intro p m
  rcases mem_insert.mp m with h|h
  · rw [h,ya]
    have bnd := abs_lt.mp (far F (mem_insert_self a P)).2
    unfold coord at ax
    split at ax <;> unfold window <;> constructor <;> linarith [wx.1,wx.2]
  rw [yz p h]
  unfold window
  constructor <;> linarith [(w p h).1,(w p h).2,abs_le.mp shift]


abbrev diff (a b : Pt) : Pt := (b.1-a.1,b.2-a.2)

def Fair (r : Fin 2) (u v w : Pt) : Prop :=
  if r = 0 then u.1 = v.1 ∧ w.1 ≤ u.1 ∧ u.2 ≤ w.2 ∧ v.2 ≤ w.2 ∧ u.2+v.2+2*w.2=4
  else u.2 = v.2 ∧ w.2 ≤ u.2 ∧ 4-u.2-v.2-w.2 ≤ u.2 ∧
    u.1 ≤ w.1 ∧ v.1 ≤ w.1 ∧ u.1+v.1+2*w.1=4

def Play (r : Fin 2) (u v w : Pt) :=
  Fair r u v w ∨ Fair r u w v ∨ Fair r v w u

def Almost (D : ℝ) (u : Pt) := 1-30*D < u.1 ∧ u.1 < 1+30*D

lemma approx {r : Fin 2} {u v w : Pt} {D : ℝ} (h : Fair r u v w)
    (a : |u.2-u.1| < 6*D) (b : |v.2-v.1| < 6*D) (c : |w.2-w.1| < 6*D) :
    Almost D u ∧ Almost D v ∧ Almost D w := by
  have j := abs_lt.mp a
  have k := abs_lt.mp b
  have l := abs_lt.mp c
  unfold Fair at h
  unfold Almost
  split at h <;> repeat' first | constructor | linarith

def Shift (d s : ℝ) (u : Pt) :=
  |u.2-u.1-(2-4*s)*d| < d/2 ∧
  ((u.1 < 1-d ∧ u.2 < 1+(1-4*s)*d) ∨ (1-d < u.1 ∧ 1+(1-4*s)*d < u.2))

lemma crosses {D d b M : ℝ} {P : Graph} {z : Pt → ℤ}
    (g : Chart D M P) (t : ∀ p ∈ P, window b M p.1 (z p)) (f : Cones D P z d)
    {a c : Pt} (ma : a ∈ P) (mc : c ∈ P) (l : Almost D (diff a c)) :
    a.1 < c.1 ∧ z c = z a+1 ∧ Shift d (bit (z a)) (diff a c) := by
  have l' : 1-30*D < c.1-a.1 ∧ c.1-a.1 < 1+30*D := l
  have m := g.lower
  have inc : a.1 < c.1 := by linarith [g.upper,g.positive]
  have aa := t a ma
  have cc := t c mc
  have tick : z c = z a+1 := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with v|v
    · have w : (z c:ℝ) ≤ z a := by exact_mod_cast (show z c ≤ z a by omega)
      linarith [aa.1,cc.2,g.positive]
    have w : (z a:ℝ)+2 ≤ z c := by exact_mod_cast (show z a+2 ≤ z c by omega)
    linarith [aa.2,cc.1,g.positive]
  refine ⟨inc,tick,?_,?_⟩
  · have i := abs_lt.mp (far f ma).1
    have j := abs_lt.mp (far f mc).1
    rw [tick,nxt] at j
    simp only [abs_lt]
    constructor <;> linarith [f.1]
  have k := f.2.2.2 a ma c mc (fun e => inc.ne (congrArg Prod.fst e))
  rw [tick] at k
  rcases k with k|k
  · right
    have h := monoEdge k
    simp only [liftPt,step,Int.cast_add,Int.cast_one,nxt] at h
    simp only
    constructor <;> linarith
  left
  have h := monoEdge k
  simp only [liftPt,step,Int.cast_add,Int.cast_one,nxt] at h
  simp only
  constructor <;> linarith

lemma classify0 {d : ℝ} (p : 0 < d) {u v w : Pt} (h : Fair 0 u v w)
    {a b c : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (lo : 1 ≤ a+b+c) (hi : a+b+c ≤ 2)
    (e : Shift d a u) (f : Shift d b v) (g : Shift d c w) :
    a = 1 ∧ b = 1 ∧ c = 0 := by
  simp only [Fair,if_true] at h
  rcases e with ⟨e,j⟩
  rcases f with ⟨f,k⟩
  rcases g with ⟨g,l⟩
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl
  all_goals try norm_num at lo hi ⊢
  all_goals try linarith [abs_lt.mp e,abs_lt.mp f,abs_lt.mp g]
  all_goals rcases j with j|j <;> rcases k with k|k <;> rcases l with l|l <;> linarith

lemma classify1 {d : ℝ} (p : 0 < d) {u v w : Pt} (h : Fair 1 u v w)
    {a b c : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (lo : 1 ≤ a+b+c) (hi : a+b+c ≤ 2)
    (e : Shift d a u) (f : Shift d b v) (g : Shift d c w) :
    a = 0 ∧ b = 0 ∧ c = 1 := by
  norm_num [Fair] at h
  have j := abs_lt.mp e.1
  have k := abs_lt.mp f.1
  have l := abs_lt.mp g.1
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl
  all_goals first | solve | norm_num at lo hi ⊢ | linarith


lemma bits {j k l : ℤ} (h : 0 ≤ j) (p : j < k) (q : k < l) (m : l < 4) :
    1 ≤ bit j + bit k + bit l ∧ bit j + bit k + bit l ≤ 2 := by
  unfold bit
  constructor
  · exact_mod_cast (show 1 ≤ j%2 + k%2 + l%2 by omega)
  exact_mod_cast (show j%2 + k%2 + l%2 ≤ 2 by omega)

lemma ranks {D M : ℝ} {P : Graph} (g : Chart D M P)
    {a b c d e f : Pt} (ma : a ∈ P) (mb : b ∈ P) (mc : c ∈ P) (md : d ∈ P)
    (me : e ∈ P) (mf : f ∈ P) (sa : 0 ≤ a.1) (bc : b.1 ≤ c.1) (de : d.1 ≤ e.1) (sf : f.1 ≤ 4)
    {r : Fin 2} (circ : r = 1 → b=c ∧ d=e) (ok : Play r (diff a b) (diff c d) (diff e f)) :
    a.1 < b.1 ∧ c.1 < d.1 ∧ e.1 < f.1 ∧
    ((0 < a.1 ∧ Fair 0 (diff a b) (diff e f) (diff c d)) ∨
     (d.1 < e.1 ∧ Fair 0 (diff c d) (diff e f) (diff a b)) ∨
     (r = 1 ∧ Fair 1 (diff a b) (diff e f) (diff c d))) := by
  obtain ⟨s,z,h,z0,z4,t,F⟩ := g.frame
  have hp : 0 < h := by linarith [g.positive,F.1]
  have tilt' {p q : Pt} (mp : p ∈ P) (mq : q ∈ P) :
      |(diff p q).2-(diff p q).1| < 6*D := by
    simp only [abs_lt]
    constructor <;> linarith [abs_lt.mp (far F mp).2,abs_lt.mp (far F mq).2]
  have near : Almost D (diff a b) ∧ Almost D (diff c d) ∧ Almost D (diff e f) := by
    rcases ok with k|k|k
    · exact approx k (tilt' ma mb) (tilt' mc md) (tilt' me mf)
    · obtain ⟨l,w,v⟩ := approx k (tilt' ma mb) (tilt' me mf) (tilt' mc md)
      exact ⟨l,v,w⟩
    obtain ⟨v,w,l⟩ := approx k (tilt' mc md) (tilt' me mf) (tilt' ma mb)
    exact ⟨l,v,w⟩
  obtain ⟨ab,x,U⟩ := crosses g t F ma mb near.1
  obtain ⟨cd,y,V⟩ := crosses g t F mc md near.2.1
  obtain ⟨ef,u,W⟩ := crosses g t F me mf near.2.2
  have posM : 0 < M := by linarith [g.positive,g.lower]
  have mono {i j : Pt} (mi : i ∈ P) (mj : j ∈ P) (ij : i.1 ≤ j.1) :=
    rankMono posM (t i mi) (t j mj) ij
  have J := mono g.start ma sa
  have K := mono mb mc bc
  have L := mono md me de
  have N := mono mf g.stop sf
  have sums := bits (j:=z a) (k:=z c) (l:=z e) (by omega) (by omega) (by omega) (by omega)
  have par (j : ℤ) : bit j = 0 ∨ bit j = 1 := parity j
  refine ⟨ab,cd,ef,?_⟩
  fin_cases r
  · change Play 0 _ _ _ at ok
    rcases ok with k|k|k
    · have m := classify0 hp k (par _) (par _) (par _) sums.1 sums.2 U V W
      unfold bit at m
      norm_cast at m
      omega
    · have m := classify0 hp k (par _) (par _) (par _) (by linarith [sums.1]) (by linarith [sums.2]) U W V
      unfold bit at m
      norm_cast at m
      refine .inl ⟨lt_of_not_ge ?_,k⟩
      intro le
      have := mono ma g.start le
      omega
    have m := classify0 hp k (par _) (par _) (par _) (by linarith [sums.1]) (by linarith [sums.2]) V W U
    unfold bit at m
    norm_cast at m
    refine .inr (.inl ⟨lt_of_not_ge ?_,k⟩)
    intro le
    have := mono me md le
    omega
  change Play 1 _ _ _ at ok
  rcases ok with k|k|k
  · have m := classify1 hp k (par _) (par _) (par _) sums.1 sums.2 U V W
    unfold bit at m
    norm_cast at m
    have p : b.1 < c.1 := by
      apply lt_of_not_ge
      intro le
      have := mono mc mb le
      omega
    exact (p.ne (congrArg Prod.fst (circ rfl).1)).elim
  · exact .inr (.inr ⟨rfl,k⟩)
  have m := classify1 hp k (par _) (par _) (par _) (by linarith [sums.1]) (by linarith [sums.2]) V W U
  unfold bit at m
  norm_cast at m
  omega


lemma blocked {D M : ℝ} {P : Graph} (g : Chart D M P)
    {a b c d e f : Pt} (ma : a ∈ P) (mb : b ∈ P) (mc : c ∈ P) (md : d ∈ P)
    (me : e ∈ P) (mf : f ∈ P) (sa : 0 ≤ a.1) (bc : b.1 ≤ c.1) (de : d.1 ≤ e.1) (sf : f.1 ≤ 4)
    {r : Fin 2} (circ : r = 1 → b=c ∧ d=e)
    (gap : (b=c ∧ d=e) ∨ (a=(0,0) ∧ (b=c ∨ d=e))) :
    ¬Play r (diff a b) (diff c d) (diff e f) := by
  intro ok
  obtain ⟨ab,cd,ef,h⟩ := ranks g ma mb mc md me mf sa bc de sf circ ok
  rcases h with ⟨pos,k⟩|⟨lt,k⟩|⟨i,k⟩
  · have j : b=c ∧ d=e := gap.resolve_right (fun p => pos.ne' (congrArg Prod.fst p.1))
    obtain ⟨rfl,rfl⟩ := j
    simp [Fair] at k
    exact g.free a ma b mb d md f mf ab cd ef (.inl k.1) (.inr (.inl (by linarith)))
  · have j : a=(0,0) ∧ b=c := by
      have ne : d ≠ e := fun q => lt.ne (congrArg Prod.fst q)
      tauto
    obtain ⟨rfl,rfl⟩ := j
    simp [Fair] at k
    exact g.free b mb d md e me f mf cd lt ef (.inl k.1) (.inr (.inr (by linarith)))
  obtain ⟨rfl,rfl⟩ := circ i
  norm_num [Fair,diff] at k
  exact g.free a ma b mb d md f mf ab cd ef (.inr (.inl (by linarith))) (.inl k.1)
lemma buildModel {P : Graph} {D M : ℝ} (g : Chart D M P) (i : Fin 2) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ NullSingletonClass ν ∧ ν (Set.Icc 0 1) = 1 ∧
      (∀ p ∈ P, ∀ q ∈ P, ν.real (Set.Icc (pos p) (pos q)) = max 0 (amt i q - amt i p)) ∧
      ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
        lo i*(y-x) ≤ ν.real (Set.Icc x y) ∧ ν.real (Set.Icc x y) ≤ hi i*(y-x) := by
  classical
  have ne : P.Nonempty := ⟨_,g.start⟩
  let f (x : ℝ) := P.sup' ne (fun p => ramp i p x)
  have cont : Continuous f := by
    exact Continuous.finset_sup'_apply (f:=ramp i) ne fun p _ => by unfold ramp; fun_prop
  have touch (p : Pt) (hp : p ∈ P) : f (pos p) = coord i p/4 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun q hq => contact i (g.tight q hq p hp))
    exact le_trans (show coord i p/4 ≤ ramp i p (pos p) by simp [ramp])
      (Finset.le_sup' (fun q => ramp i q (pos p)) hp)
  have bound (x y : ℝ) (xy : x ≤ y) :
      lo i*(y-x) ≤ f y - f x ∧ f y - f x ≤ hi i*(y-x) := by
    constructor
    · obtain ⟨p,hp,e⟩ := Finset.exists_mem_eq_sup' ne (fun p => ramp i p x)
      have a : f x = ramp i p x := e
      have b : ramp i p y ≤ f y := Finset.le_sup' (fun p => ramp i p y) hp
      linarith [(bump i p x y xy).1]
    obtain ⟨p,hp,e⟩ := Finset.exists_mem_eq_sup' ne (fun p => ramp i p y)
    have a : f y = ramp i p y := e
    have b : ramp i p x ≤ f x := Finset.le_sup' (fun p => ramp i p x) hp
    linarith [(bump i p x y xy).2]
  have mono : Monotone f := by
    intro x y xy
    have nonneg : 0 ≤ lo i := by unfold lo; split <;> norm_num
    exact sub_nonneg.mp ((mul_nonneg nonneg (sub_nonneg.mpr xy)).trans (bound x y xy).1)
  have f0 : f 0 = 0 := by simpa [pos,coord] using touch _ g.start
  have f1 : f 1 = 1 := by have h := touch _ g.stop; norm_num [pos,coord] at h; exact h
  let v (x : ℝ) := max 0 (min 1 (f x))
  have inc : Monotone v := fun _ _ xy => max_le_max le_rfl (min_le_min le_rfl (mono xy))
  have c : Continuous v := by unfold v; fun_prop
  have unit (x : ℝ) (a : 0 ≤ x) (b : x ≤ 1) : v x = f x := by
    unfold v
    rw [min_eq_right ((mono b).trans_eq f1),max_eq_right (f0.symm.trans_le (mono a))]
  have v0 : v 0 = 0 := (unit 0 le_rfl zero_le_one).trans f0
  have v1 : v 1 = 1 := (unit 1 zero_le_one le_rfl).trans f1
  let G : StieltjesFunction ℝ := ⟨v,inc,fun _ => c.continuousAt.continuousWithinAt⟩
  have bot : Tendsto G atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
    exact le_antisymm (le_max_left _ _) ((inc hx).trans_eq v0)
  have top : Tendsto G atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    exact le_antisymm (v1.symm.trans_le (inc hx)) (max_le zero_le_one (min_le_left _ _))
  have meas (x y : ℝ) : G.measure (Set.Icc x y) = ENNReal.ofReal (v y - v x) := by
    have a : Function.leftLim G x = G x :=
      (show ContinuousWithinAt G (Set.Iic x) x from c.continuousAt.continuousWithinAt).leftLim_eq
    rw [G.measure_Icc,a]
  refine ⟨G.measure,⟨by rw [G.measure_univ bot top]; simp⟩,⟨?_⟩,?_,?_,?_⟩
  · intro x
    rw [← Set.Icc_self,meas]
    simp
  · rw [meas,v0,v1]
    simp
  · intro p hp q hq
    rw [Measure.real,meas,ENNReal.toReal_ofReal',max_comm]
    unfold v
    rw [touch _ hp,touch _ hq]
    rfl
  intro x y a b d
  rw [Measure.real,meas,ENNReal.toReal_ofReal (sub_nonneg.mpr (inc b)),
    unit x a (b.trans d), unit y (a.trans b) d]
  exact bound x y b

lemma realize {P : Graph} {D M : ℝ} (g : Chart D M P) :
    ∃ μ, is_cake_profile μ ∧ Regular μ ∧ Matches P μ := by
  choose μ h using buildModel g
  refine ⟨μ,fun i => ⟨(h i).1,(h i).2.1,(h i).2.2.1⟩,?_,fun i => (h i).2.2.2.1⟩
  intro x y a b c
  have t := (h 0).2.2.2.2 x y a b c
  have u := (h 1).2.2.2.2 x y a b c
  norm_num [lo,hi] at t u
  exact ⟨by linarith,by linarith,by linarith⟩


lemma amtInside {P : Graph} {D W : ℝ} (g : Chart D W P) {p : Pt} (m : p ∈ P)
    (l : 0 ≤ pos p) (u : pos p ≤ 1) (i : Fin 2) :
    amt i p = coord i p / 4 := by
  have a := coord_le (g.tight _ g.start _ m) i (by simpa [pos] using l)
  have b := coord_le (g.tight _ m _ g.stop) i (by simpa [pos] using u)
  simp only [coord,ite_self] at a b
  have t : 0 ≤ coord i p ∧ coord i p ≤ 4 := ⟨a,b⟩
  unfold amt CakeMoving.lim
  rw [min_eq_right (by linarith : coord i p / 4 ≤ 1),max_eq_right (by linarith : 0 ≤ coord i p / 4)]

lemma prefixVal {P : Graph} {D W : ℝ} (g : Chart D W P) {p : Pt} (m : p ∈ P)
    {μ} (M : Matches P μ) (l : 0 ≤ pos p) (u : pos p ≤ 1) (i : Fin 2) :
    4 * (μ i).real (Set.Icc 0 (pos p)) = coord i p := by
  have a := M i _ g.start _ m
  have b : 0 ≤ amt i p := le_max_left _ _
  rw [show pos (0,0) = 0 by norm_num [pos],show amt i (0,0) = 0 by simp [amt,CakeMoving.lim,coord],
    sub_zero,max_eq_right b,amtInside g m l u i] at a
  rw [a]
  ring

def width (D : ℝ) : ℕ → ℝ
  | 0 => 1000 * D
  | k+1 => 4 * width D k

lemma widen {D : ℝ} (p : 0 < D) (k : ℕ) : 1000*D ≤ width D k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [width]; linarith

abbrev Live (D : ℝ) (k : ℕ) (P : Graph) := Chart D (width D k) P

lemma reduce {D : ℝ} {k : ℕ} {P : Graph} (g : Live D (k+1) P) : Live D k P :=
  g.reduce (widen g.positive k) (by rw [width]; linarith [widen g.positive k,g.positive])

lemma mark {D : ℝ} {k : ℕ} {P : Graph} (g : Live D (k+1) P) (i : Fin 2) (x : ℝ) :
    ∃ Q : Graph, Live D k Q ∧ P ⊆ Q ∧ ∃ a ∈ Q, coord i a = x :=
  observe g (widen g.positive k) i x

lemma atReal {D : ℝ} {k : ℕ} {P : Graph} (g : Live D (k+1) P) (x : ℝ) :
    ∃ Q : Graph, Live D k Q ∧ P ⊆ Q ∧ ∃ a ∈ Q, pos a = x := by
  obtain ⟨Q,r,s,a,m,h⟩ := mark g 0 (4*x)
  change a.1 = 4*x at h
  exact ⟨Q,r,s,a,m,by unfold pos; linarith⟩

lemma atList {D : ℝ} {P : Graph} (k : ℕ) (t : ℕ → ℝ) (g : Live D (k+1) P) :
    ∃ Q : Graph, Live D 0 Q ∧ P ⊆ Q ∧ ∀ j ≤ k, ∃ a ∈ Q, pos a = t j := by
  induction k generalizing P with
  | zero =>
    obtain ⟨Q,r,s,m⟩ := atReal g (t 0)
    exact ⟨Q,r,s,fun j h => by simpa [Nat.eq_zero_of_le_zero h] using m⟩
  | succ k ih =>
    obtain ⟨Q,r,s,m⟩ := atReal g (t (k+1))
    obtain ⟨S,u,v,n⟩ := ih r
    refine ⟨S,u,s.trans v,?_⟩
    intro j h
    rcases (Nat.lt_or_eq_of_le h) with l|l
    · exact n j (by omega)
    subst j
    obtain ⟨a,ha,e⟩ := m
    exact ⟨a,v ha,e⟩
lemma move {D : ℝ} {k : ℕ} {P : Graph} (g : Live D (k+1) P) {p : Pt} (mp : p ∈ P) (i : Fin 2) (r : ℝ)
    (x1 : pos p ≤ 1) (lr : 0 ≤ r) (hr : r ≤ 1 - amt i p) :
    ∃ Q : Graph, Live D k Q ∧ P ⊆ Q ∧ ∃ b ∈ Q, pos p ≤ pos b ∧ pos b ≤ 1 ∧
      ∀ μ, Matches Q μ → (μ i).real (Set.Icc (pos p) (pos b)) = r := by
  rcases lr.eq_or_lt with eq|posr
  · subst r
    exact ⟨P,reduce g,Subset.rfl,p,mp,le_rfl,x1,fun μ m => by rw [m i _ mp _ mp]; simp⟩
  have l : 0 ≤ amt i p := le_max_left _ _
  have xx : coord i p / 4 ≤ 1 := by
    have a := coord_le (g.tight _ mp _ g.stop) i (by simpa [pos] using x1)
    rw [show coord i (4,4) = 4 by simp [coord]] at a
    linarith
  have low : coord i p / 4 ≤ amt i p := by
    unfold amt CakeMoving.lim
    rw [min_eq_right xx]
    exact le_max_right _ _
  obtain ⟨Q,u,v,b,mb,e⟩ := mark g i (4*(amt i p+r))
  have pb := coord_lt (u.tight _ (v mp) _ mb) i (by linarith)
  have b1 : pos b ≤ 1 := by
    by_contra! h
    have first : (4:ℝ) < b.1 := by unfold pos at h; linarith
    have second : (4:ℝ) < b.2 := by
      have w := u.tight _ u.stop _ mb
      rcases w with c|c|c
      · exact (first.ne (congrArg Prod.fst c)).elim
      all_goals unfold Edge at c; dsimp at c; linarith
    have k : 4 < coord i b := by unfold coord; split <;> assumption
    linarith
  refine ⟨Q,u,v,b,mb,pb.le,b1,?_⟩
  intro μ m
  rw [m i _ (v mp) _ mb]
  have t : amt i b = amt i p + r := by
    change max 0 (min 1 (coord i b /4)) = _
    rw [show coord i b/4 = amt i p+r by linarith,
        min_eq_right (by linarith : amt i p+r ≤ 1),max_eq_right (by linarith : 0 ≤ amt i p+r)]
  rw [t,add_sub_cancel_left,max_eq_right lr]


def Fail (μ : Fin 2 → Measure ℝ) (K : ℕ) : RwCakeProtocol 2 → Prop :=
    RwCakeProtocol.rec (motive := fun _ : RwCakeProtocol 2 => Prop)
      (fun _ t _ =>
        let S := insert (0:ℝ) (insert 1 ((Finset.range (K+1)).image t))
        ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, ∀ e ∈ S, ∀ f ∈ S,
          0 ≤ a → a ≤ b → b ≤ c → c ≤ d → d ≤ e → e ≤ f → f ≤ 1 →
          ∀ r : Fin 2, ((b=c ∧ d=e) ∨ (r=0 ∧ a=0 ∧ (b=c ∨ d=e))) →
          let V (x : ℝ) := (4 * (μ 0).real (Set.Icc 0 x),4 * (μ 1).real (Set.Icc 0 x))
          let U := V b - V a
          let W := V d - V c
          let Z := V f - V e
          let ok (u v w : ℝ × ℝ) : Prop :=
            if r=0 then u.1=v.1 ∧ w.1 ≤ u.1 ∧ u.2 ≤ w.2 ∧ v.2 ≤ w.2 ∧ u.2+v.2+2*w.2=4
            else u.2=v.2 ∧ w.2 ≤ u.2 ∧ 4-u.2-v.2-w.2 ≤ u.2 ∧
              u.1 ≤ w.1 ∧ v.1 ≤ w.1 ∧ u.1+v.1+2*w.1=4
          ¬ (ok U W Z ∨ ok U Z W ∨ ok W Z U))
      (fun i x y _ next => next ((μ i).real (Set.Icc x y)))
      (fun i x r _ next =>
        (∃ y, x ≤ y ∧ y ≤ 1 ∧ (μ i).real (Set.Icc x y) = r ∧ next (some y)) ∨
        ((∀ y, x ≤ y → y ≤ 1 → (μ i).real (Set.Icc x y) ≠ r) ∧ next none))

lemma leaf {D : ℝ} {P : Graph} {K : ℕ} (g : Live D (K+1) P)
    (k : ℕ) (t : ℕ → ℝ) (o : Fin k → Fin 2) :
    ∃ μ, is_cake_profile μ ∧ Regular μ ∧ Matches P μ ∧ Fail μ K (.leaf k t o) := by
  obtain ⟨Q,G,subq,lst⟩ := atList K t g
  obtain ⟨μ,prof,R,mat⟩ := realize G
  refine ⟨μ,prof,R,sub subq mat,?_⟩
  let S := insert (0:ℝ) (insert 1 ((Finset.range (K+1)).image t))
  intro a ha b hb c hc d hd e he f hf za ab bc cd de ef f1 r gap V U W Z test h
  have get (v : ℝ) (m : v ∈ S) (l : 0 ≤ v) (u : v ≤ 1) :
      V v ∈ Q ∧ (V v).1 = 4*v := by
    obtain ⟨p,n,posv⟩ : ∃ p ∈ Q, pos p = v := by
      rcases mem_insert.mp m with rfl|m
      · exact ⟨_,G.start,by norm_num [pos]⟩
      rcases mem_insert.mp m with rfl|m
      · exact ⟨_,G.stop,by norm_num [pos]⟩
      obtain ⟨i,mi,rfl⟩ := mem_image.mp m
      exact lst i (by simpa using mem_range.mp mi)
    rw [← posv] at l u ⊢
    have E : V (pos p) = p := by
      unfold V
      rw [prefixVal G n mat l u 0,prefixVal G n mat l u 1]
      simp [coord]
    rw [E]
    exact ⟨n,by unfold pos; ring⟩
  obtain ⟨ma,xa⟩ := get a ha za (by linarith)
  obtain ⟨mb,xb⟩ := get b hb (by linarith) (by linarith)
  obtain ⟨mc,xc⟩ := get c hc (by linarith) (by linarith)
  obtain ⟨md,xd⟩ := get d hd (by linarith) (by linarith)
  obtain ⟨me,xe⟩ := get e he (by linarith) (by linarith)
  obtain ⟨mf,xf⟩ := get f hf (by linarith) f1
  have A : a=0 → V a = (0,0) :=
    fun h0 => CakeHoles.pin (G.tight _ ma _ G.start) (by rw [xa,h0]; norm_num)
  refine CakeBands.blocked G ma mb mc md me mf (by linarith) (by linarith)
    (by linarith) (by linarith) (r:=r) ?_ ?_ h
  · intro t'
    rcases gap with ⟨p,q⟩|⟨p,_⟩
    · exact ⟨congrArg V p,congrArg V q⟩
    simp [t'] at p
  rcases gap with ⟨p,q⟩|⟨_,p,q⟩
  · exact .inl ⟨congrArg V p,congrArg V q⟩
  exact .inr ⟨A p,q.imp (congrArg V) (congrArg V)⟩

lemma force (p : RwCakeProtocol 2) {T K : ℕ} {D : ℝ} {P : Graph}
    (budget : rw_cake_queries_le T p) (g : Live D (K+1+2*T) P) :
    ∃ μ, is_cake_profile μ ∧ Regular μ ∧ Matches P μ ∧ Fail μ K p := by
  induction p generalizing P T with
  | leaf k t o =>
    have weak {n m : ℕ} (le : m ≤ n) (g' : Live D n P) : Live D m P := by
      induction le with
      | refl => exact g'
      | step _ ih => exact ih (reduce g')
    exact leaf (weak (by omega) g) k t o
  | eval i x y next ih =>
    cases T with
    | zero => exact False.elim budget
    | succ T =>
      rw [show K+1+2*(T+1)=K+1+2*T+1+1 by omega] at g
      obtain ⟨Q,r,s,a,ma,rfl⟩ := atReal g x
      obtain ⟨S,u,v,b,mb,rfl⟩ := atReal r y
      obtain ⟨μ,h,R,M,B⟩ := ih (max 0 (amt i b-amt i a)) (budget _) u
      refine ⟨μ,h,R,sub (s.trans v) M,?_⟩
      change Fail μ K (next ((μ i).real (Set.Icc (pos a) (pos b))))
      rwa [M i _ (v ma) _ mb]
  | cut i x r next ih =>
    cases T with
    | zero => exact False.elim budget
    | succ T =>
      rw [show K+1+2*(T+1)=K+1+2*T+1+1 by omega] at g
      obtain ⟨Q,u,v,a,ma,rfl⟩ := atReal g x
      by_cases ok : pos a ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1 - amt i a
      · obtain ⟨S,w,t,b,_,l,hb,m⟩ := move u ma i r ok.1 ok.2.1 ok.2.2
        obtain ⟨μ,h,R,M,B⟩ := ih (some (pos b)) (budget _) w
        exact ⟨μ,h,R,sub (v.trans t) M,.inl ⟨_,l,hb,m μ M,B⟩⟩
      obtain ⟨μ,h,R,M,B⟩ := ih none (budget _) (reduce u)
      refine ⟨μ,h,R,sub v M,.inr ⟨?_,B⟩⟩
      intro y l m e
      apply ok
      have := (h i).1
      have k := M i a ma _ u.stop
      have up : amt i a ≤ 1 := max_le zero_le_one (min_le_left _ _)
      rw [show pos (4,4) = 1 by norm_num [pos],show amt i (4,4) = 1 by norm_num [amt,CakeMoving.lim,coord],
          max_eq_right (sub_nonneg.mpr up)] at k
      rw [← e,← k]
      exact ⟨l.trans m,measureReal_nonneg,measureReal_mono (Set.Icc_subset_Icc le_rfl m)⟩

lemma first (n : ℕ) : ∃ D, Live D n {(0,0),(4,4)} := by
  have small (k : ℕ) (r : ℝ) (p : 0 < r) : ∃ D : ℝ, 0 < D ∧ width D k ≤ r := by
    induction k generalizing r with
    | zero => exact ⟨r/1000,by positivity,by rw [width]; linarith⟩
    | succ k ih =>
      obtain ⟨D,l,u⟩ := ih (r/4) (by positivity)
      exact ⟨D,l,by rw [width]; linarith⟩
  obtain ⟨D,h,m⟩ := small n (1/16) (by norm_num)
  exact ⟨D,init h (widen h n) m⟩
end
end CakeBands

theorem cake_four_attached_bonus_query_obstruction (K T : ℕ) (p : RwCakeProtocol 2)
    (budget : rw_cake_queries_le T p) :
    ∃ μ : Fin 2 → MeasureTheory.Measure ℝ, is_cake_profile μ ∧
    (∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
      (μ 0).real (Set.Icc x y) = y-x ∧
      100*(y-x) ≤ 101*(μ 1).real (Set.Icc x y) ∧
      100*(μ 1).real (Set.Icc x y) ≤ 101*(y-x)) ∧
    RwCakeProtocol.rec (motive := fun _ : RwCakeProtocol 2 => Prop)
      (fun _ t _ =>
        let S := insert (0:ℝ) (insert 1 ((Finset.range (K+1)).image t))
        ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, ∀ e ∈ S, ∀ f ∈ S,
          0 ≤ a → a ≤ b → b ≤ c → c ≤ d → d ≤ e → e ≤ f → f ≤ 1 →
          ∀ r : Fin 2, ((b=c ∧ d=e) ∨ (r=0 ∧ a=0 ∧ (b=c ∨ d=e))) →
          let V (x : ℝ) := (4 * (μ 0).real (Set.Icc 0 x),4 * (μ 1).real (Set.Icc 0 x))
          let U := V b - V a
          let W := V d - V c
          let Z := V f - V e
          let ok (u v w : ℝ × ℝ) : Prop :=
            if r=0 then u.1=v.1 ∧ w.1 ≤ u.1 ∧ u.2 ≤ w.2 ∧ v.2 ≤ w.2 ∧ u.2+v.2+2*w.2=4
            else u.2=v.2 ∧ w.2 ≤ u.2 ∧ 4-u.2-v.2-w.2 ≤ u.2 ∧
              u.1 ≤ w.1 ∧ v.1 ≤ w.1 ∧ u.1+v.1+2*w.1=4
          ¬ (ok U W Z ∨ ok U Z W ∨ ok W Z U))
      (fun i x y _ next => next ((μ i).real (Set.Icc x y)))
      (fun i x r _ next =>
        (∃ y, x ≤ y ∧ y ≤ 1 ∧ (μ i).real (Set.Icc x y) = r ∧ next (some y)) ∨
        ((∀ y, x ≤ y → y ≤ 1 → (μ i).real (Set.Icc x y) ≠ r) ∧ next none)) p := by
  obtain ⟨D,g⟩ := CakeBands.first (K+1+2*T)
  obtain ⟨μ,h,s,_,m⟩ := CakeBands.force p (K:=K) budget g
  exact ⟨μ,h,s,m⟩
