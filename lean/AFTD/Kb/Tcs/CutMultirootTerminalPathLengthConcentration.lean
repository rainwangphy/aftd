import AFTD.Prelude
import AFTD.Kb.Tcs.CutThreeRootBlockCompressionArbitraryExterior
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.Vertices

/-!
# cut_multiroot_terminal_path_length_concentration

Topic: graphs   Node: e37cfe226a5f

Provenance: helper lemma. Local block reductions for arXiv:2612.00029, Conjecture 1, sections 8.3 and 8.4.

Concentrating all bridge lengths on the dominant exterior and consolidating the remaining terminal vertices at one end strictly improves the cubic lower bound, for every number of peripheral arms at least two.
-/

section
namespace ManyArm1491
open ThreeArm1491
structure Stats where
  one : ℚ
  two : ℚ
  three : ℚ
  outside : ℚ
deriving DecidableEq
def empty : Stats := ⟨0,0,0,0⟩
def plus (a b : Stats) : Stats :=
  ⟨a.one+b.one,a.two+b.two+a.one*b.one,a.three+b.three+a.two*b.one+a.one*b.two,a.outside+b.outside⟩
def atom (x s : ℚ) : Stats := ⟨x,0,0,s⟩
def value (k : ℚ) (z : Stats) : ℚ := z.outside+2*tri k+1+(1+tri k)*z.one+(k-1)*z.two+z.three
theorem assoc (a b c : Stats) : plus (plus a b) c=plus a (plus b c) := by
  cases a; cases b; cases c; unfold plus; congr 1 <;> ring
theorem comm (a b : Stats) : plus a b=plus b a := by
  cases a; cases b; unfold plus; congr 1 <;> ring
@[simp] theorem empty_left (a : Stats) : plus empty a=a := by cases a; simp [plus,empty]
@[simp] theorem empty_right (a : Stats) : plus a empty=a := (comm a _).trans (empty_left a)

structure Port where
  size : ℕ
  len : ℕ
  valid : 2 ≤ size
def extra (p : Port) : ℚ := (p.size-2 : ℕ)
def delta (p : Port) : ℚ := if p.size=3 then 1 else 0
def base (p : Port) : ℚ := tri p.size
def weight (p : Port) : ℚ := base p+p.len
def single (p : Port) : Stats := atom (weight p) (rest (base p) p.len (delta p))
def strip (p : Port) : Port := {p with len:=0}
def stats : List Port → Stats
  | [] => empty
  | p::ps => plus (single p) (stats ps)
def lengths (ps : List Port) : ℕ := (ps.map Port.len).sum
def mass (ps : List Port) : ℕ := (ps.map (fun p => p.size-2)).sum
def unmarked (ps : List Port) := ps.map strip

theorem extra_size (p : Port) : (p.size:ℚ)=2+extra p := by
  have h := p.valid
  unfold extra
  rw [Nat.cast_sub h]
  norm_num
theorem base_formula (p : Port) : base p=1+2*extra p+tri (extra p) := by
  unfold base
  rw [extra_size]
  unfold tri; ring
theorem tri_extra (p : Port) : 0 ≤ tri (extra p) := by
  unfold extra
  cases h : p.size-2 with
  | zero => norm_num [tri]
  | succ n => unfold tri; push_cast; ring_nf; positivity
theorem extra_nonneg (p : Port) : 0 ≤ extra p := by unfold extra; positivity
theorem base_ge (p : Port) : 1 ≤ base p := by rw [base_formula]; linarith [extra_nonneg p,tri_extra p]
theorem sum_nonneg (ps : List Port) : 0 ≤ (stats ps).one := by
  induction ps with
  | nil => rfl
  | cons p ps ih => change 0 ≤ base p+p.len+(stats ps).one; linarith [base_ge p]

def ext (x z l : ℚ) := atom (x+l) (rest x l (x-z))

theorem transfer (k x z l : ℚ) (p : Port) (restS : Stats) (hk : 2 ≤ k) (hL : 0 ≤ l)
    (hx : base p ≤ x) (hrest : 0 ≤ restS.one) :
    value k (plus (ext x z (l+p.len)) (plus (single (strip p)) restS)) ≤ 
    value k (plus (ext x z l) (plus (single p) restS)) := by
  have eq : value k (plus (ext x z l) (plus (single p) restS))-
      value k (plus (ext x z (l+p.len)) (plus (single (strip p)) restS)) =
      (p.len:ℚ)*(x+l-base p)*(k-2+restS.one) := by
    dsimp [value,plus,ext,single,strip,weight,base,delta,atom,rest,tri]; ring
  have h1 : 0 ≤ x+l-base p := by linarith
  have h2 : 0 ≤ k-2+restS.one := by linarith
  have h := mul_nonneg (mul_nonneg (show 0 ≤ (p.len:ℚ) by positivity) h1) h2
  linarith only [eq,h]

theorem concentrate (k x z l : ℚ) (doneS : Stats) (ps : List Port) (hk : 2 ≤ k)
    (hL : 0 ≤ l) (hd : 0 ≤ doneS.one) (hx : ∀p∈ps,base p ≤ x) :
    value k (plus (ext x z (l+lengths ps)) (plus doneS (stats (unmarked ps)))) ≤ 
      value k (plus (ext x z l) (plus doneS (stats ps))) := by
  induction ps generalizing doneS l with
  | nil => simp [lengths,unmarked,stats]
  | cons p ps ih =>
    let t := (p.len:ℚ)
    let D := plus (single (strip p)) doneS
    have hD : 0 ≤ D.one := by change 0 ≤ base p+(0:ℕ)+(doneS.one); linarith [base_ge p]
    have h1 := ih (l+t) D (by dsimp [t]; positivity) hD (fun v hv => hx v (List.mem_cons_of_mem _ hv))
    have h2 := transfer k x z l p (plus doneS (stats ps)) hk hL (hx p (List.mem_cons_self ..))
      (add_nonneg hd (sum_nonneg ps))
    have rearrange (a b c:Stats) : plus a (plus b c)=plus b (plus a c) := by
      rw [←assoc,comm a b,assoc]
    simp only [lengths,List.map_cons,List.sum_cons,Nat.cast_add] at h1 ⊢
    change _ ≤ value k (plus (ext x z l) (plus doneS (plus (single p) (stats ps))))
    rw [rearrange doneS (single p)]
    apply le_trans _ h2
    dsimp only [D,t] at h1
    simp only [assoc] at h1
    simpa only [unmarked,List.map_cons,stats,rearrange doneS (single (strip p)),add_assoc] using h1

/-- U is the total number of extra end vertices, T is the sum of their triangle numbers, and B the sum of their pair products. -/
def tsum (ps : List Port) : ℚ := (ps.map (fun p => tri (extra p))).sum
def pairs : List Port → ℚ
  | [] => 0
  | p::ps => extra p*(mass ps:ℚ)+pairs ps

theorem stripped (ps : List Port) :
    let S := stats (unmarked ps)
    let m := (ps.length:ℚ)
    let U := (mass ps:ℚ)
    let T := tsum ps
    let B := pairs ps
    S.one=m+T+2*U ∧ tri U=T+B ∧ 0 ≤ T ∧ 0 ≤ B ∧
    tri m+(m-1)*(T+2*U)+4*B ≤ S.two ∧ 0 ≤ S.three ∧ S.one-m ≤ S.outside := by
  dsimp only
  induction ps with
  | nil => norm_num [unmarked,stats,empty,mass,tsum,pairs,tri]
  | cons p ps ih =>
    obtain ⟨h1,htri,hT,hB,h2,h3,h4⟩ := ih
    let S := stats (unmarked ps)
    let m := (ps.length:ℚ)
    let U := (mass ps:ℚ)
    let T := tsum ps
    let B := pairs ps
    let u := extra p
    let t := tri u
    have hu : 0 ≤ u := extra_nonneg p
    have ht : 0 ≤ t := tri_extra p
    have hm : 0 ≤ m := by dsimp [m]; positivity
    have hU : 0 ≤ U := by dsimp [U]; positivity
    have hdelta : delta p ≤ 1 := by unfold delta; split <;> norm_num
    have htwo : 0 ≤ S.two := by
      cases hh : ps.length with
      | zero =>
        have he : ps=[] := List.length_eq_zero_iff.mp hh
        simp [S,he,unmarked,stats,empty]
      | succ j =>
        have hmn : 1 ≤ m := by dsimp [m]; rw [hh]; push_cast; linarith
        have hmtri : 0 ≤ tri m := by unfold tri; positivity
        change _ ≤ S.two at h2
        have hmul := mul_nonneg (sub_nonneg.mpr hmn) (show 0 ≤ T+2*U by linarith)
        linarith
    have mulT : 0 ≤ (2*u+t)*(T+2*U)-4*u*U := by
      have eq : (2*u+t)*(T+2*U)-4*u*U=2*u*T+t*(T+2*U) := by ring
      rw [eq]; positivity
    change S.one=m+T+2*U at h1
    change tri U=T+B at htri
    change tri m+(m-1)*(T+2*U)+4*B ≤ S.two at h2
    change 0 ≤ S.three at h3
    change S.one-m ≤ S.outside at h4
    change 0 ≤ T at hT
    change 0 ≤ B at hB
    have hnext : stats (unmarked (p::ps))=plus (atom (base p) (base p-delta p)) S := by
      change plus (single (strip p)) S = plus (atom (base p) (base p-delta p)) S
      congr 1
      unfold single strip weight base delta rest tri atom
      dsimp only
      congr 1 <;> push_cast <;> ring
    have hmass : ((mass (p::ps)):ℚ)=u+U := by simp [mass,u,extra,U]
    have ht' : tsum (p::ps)=t+T := rfl
    have hb' : pairs (p::ps)=u*U+B := rfl
    rw [hnext,hmass,ht',hb']
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,plus,atom]
    have hbase : base p=1+2*u+t := base_formula p
    rw [hbase,h1]
    refine ⟨by ring,?_,by linarith,by positivity,?_,?_,?_⟩
    · dsimp [t,tri] at htri ⊢; linarith only [htri,show (u+U)*(u+U-1)/2=u*(u-1)/2+U*(U-1)/2+u*U by ring]
    · dsimp only [tri] at h2 ⊢
      nlinarith only [h2,mulT]
    · have hp := mul_nonneg (show 0 ≤ 1+2*u+t by linarith) htwo
      linarith
    · linarith
end ManyArm1491
end

section
namespace ManyArm1491
open ThreeArm1491
def target (x z t m b db : ℚ) := rest x (t+m) (x-z)+(2*tri b+1-db)+(x+t+m)*(1+tri b)
def oldN (k : ℚ) (S : Stats) := S.outside+2*tri k+1+(1+tri k)*S.one+(k-1)*S.two+S.three
def oldH (k : ℚ) (S : Stats) := 1+tri k+(k-1)*S.one+S.two

theorem coefficients (k m U T B : ℚ) (hm : 2 ≤ m) (hk : m+1 ≤ k)
    (hU : 0 ≤ U) (hT : 0 ≤ T) (hB : 0 ≤ B) :
    let s := m+T+2*U
    let p := tri m+(m-1)*(T+2*U)+4*B
    let x := tri k+k*U+T+B
    3 ≤ 1+tri k+(k-1)*s+p-(1+x+m) ∧
      -1 ≤ s-m+2*tri k+1+(1+tri k)*s+(k-1)*p-
        (2*x+1+m*(x+2)+tri m) := by
  obtain ⟨a,ha,rfl⟩ := exists_nonneg_add_of_le hm
  obtain ⟨b,hb,rfl⟩ := exists_nonneg_add_of_le hk
  constructor <;> apply sub_nonneg.mp <;> dsimp [tri] <;> ring_nf <;> positivity

theorem aggregate (k : ℚ) (ps : List Port) (hm : 2 ≤ (ps.length:ℚ)) (hk : (ps.length:ℚ)+1 ≤ k) :
    let S := stats (unmarked ps)
    let m := (ps.length:ℚ)
    let b := k+(mass ps:ℚ)
    3 ≤ oldH k S-(1+tri b+m) ∧ -1 ≤ oldN k S-(2*tri b+1+m*(tri b+2)+tri m) := by
  dsimp only
  let S := stats (unmarked ps)
  let m := (ps.length:ℚ)
  let U := (mass ps:ℚ)
  let T := tsum ps
  let B := pairs ps
  obtain ⟨h1,hx,hT,hB,h2,h3,h4⟩ := stripped ps
  change S.one=m+T+2*U at h1
  change tri U=T+B at hx
  change tri m+(m-1)*(T+2*U)+4*B ≤ S.two at h2
  change 0 ≤ S.three at h3
  change S.one-m ≤ S.outside at h4
  have htri : tri (k+U)=tri k+k*U+T+B := by rw [add_assoc (tri k+k*U) T B,←hx]; unfold tri; ring
  have ar := coefficients k m U T B hm hk (by dsimp [U]; positivity) hT hB
  dsimp only at ar
  have grow := mul_le_mul_of_nonneg_left h2 (show 0 ≤ k-1 by dsimp [m] at *; linarith)
  change 3 ≤ oldH k S-(1+tri (k+U)+m) ∧ -1 ≤ oldN k S-(2*tri (k+U)+1+m*(tri (k+U)+2)+tri m)
  rw [htri]
  unfold oldH oldN
  rw [h1] at h4 ⊢
  constructor <;> linarith only [ar.1,ar.2,h2,h3,h4,grow]

theorem strict_compression (k x z l db : ℚ) (ps : List Port) (hm : 2 ≤ (ps.length:ℚ))
    (hk : (ps.length:ℚ)+1 ≤ k) (hL : 0 ≤ l) (hX : 1 ≤ x) (hdb : 0 ≤ db)
    (hx : ∀p∈ps,base p ≤ x) :
    target x z (l+lengths ps) ps.length (k+mass ps) db < 
      value k (plus (ext x z l) (stats ps)) := by
  let t := l+(lengths ps:ℚ)
  let m := (ps.length:ℚ)
  let b := k+(mass ps:ℚ)
  let S := stats (unmarked ps)
  have h := concentrate k x z l empty ps (by linarith) hL (by norm_num [empty]) hx
  simp only [empty_left] at h
  have co := aggregate k ps hm hk
  change 3 ≤ oldH k S-(1+tri b+m) ∧ -1 ≤ oldN k S-(2*tri b+1+m*(tri b+2)+tri m) at co
  have ht : 1 ≤ x+t := by dsimp [t]; linarith [show 0 ≤ (lengths ps:ℚ) by positivity]
  have mul := mul_le_mul (a:=1) (c:=3) ht co.1 (by norm_num) (by linarith)
  have diff : value k (plus (ext x z t) S)-target x z t m b db=
    (oldN k S-(2*tri b+1+m*(tri b+2)+tri m))+db+(x+t)*(oldH k S-(1+tri b+m)) := by
    unfold value plus ext atom target rest tri oldN oldH
    dsimp only
    unfold tri
    ring
  apply lt_of_lt_of_le _ h
  change target x z t m b db < value k (plus (ext x z t) S)
  linarith only [diff,co.2,mul,hdb]
end ManyArm1491
end

theorem cut_multiroot_terminal_path_length_concentration (k x z l db : ℚ) (ps : List ManyArm1491.Port) (hm : 2 ≤ (ps.length:ℚ))
    (hk : (ps.length:ℚ)+1 ≤ k) (hL : 0 ≤ l) (hX : 1 ≤ x) (hdb : 0 ≤ db)
    (hx : ∀p∈ps,ManyArm1491.base p ≤ x) :
    ManyArm1491.target x z (l+ManyArm1491.lengths ps) ps.length (k+ManyArm1491.mass ps) db < 
      ManyArm1491.value k (ManyArm1491.plus (ManyArm1491.ext x z l) (ManyArm1491.stats ps)) := by exact ManyArm1491.strict_compression k x z l db ps hm hk hL hX hdb hx
