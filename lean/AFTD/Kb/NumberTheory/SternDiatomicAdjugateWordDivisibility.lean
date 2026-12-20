import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicPeriodicResponses
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation
import AFTD.Kb.NumberTheory.SternDiatomicDyadicComplementaryLifts
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondShift
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Support

/-!
# stern_diatomic_adjugate_word_divisibility

Topic: elementary_number_theory   Node: 2e2b71713050

Provenance: original. Related work: OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. A higher precision criterion for nonvanishing on the half grid via the principal inverse corner of the three-term filter.

Take n=4 times 2^a times (m+1) for natural a,m. Let K be the integer Hankel matrix of order n on the floor of half the sum of three consecutive diatomic values. Form two integer matrices by multiplying the ordinary diatomic Hankel matrices at shifts zero and one, respectively, on the right by the adjugate of K. In every ordered product of d such factors with d at most 2^a, every entry is divisible by 2 to the power max(d−1,0), and every first-column entry by 2^d. The empty product is the identity.
-/

namespace DiatomicDepth
open DiatomicRay DiatomicRep DiatomicPair Matrix LUMoment
open DiatomicSecond (ev colEval)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 3600
set_option linter.unusedSimpArgs false
variable {n m k d a : ℕ} {u v : List ℕ}

def tri : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, f, i => f i
  | d+1, f, i => tri d f i+tri d f (i+1)+tri d f (i+2)
lemma triSucc (d : ℕ) (f : ℕ → ℤ) (i : ℕ) : tri (d+1) f i=tri d f i+tri d f (i+1)+tri d f (i+2) := rfl
def push (f : ℕ → ℤ) (i : ℕ) := tri 1 f (2*i+2)

lemma commute (f : ℕ → ℤ) (d a i : ℕ) :
    tri d (fun l=>f (l+a)) i=tri d f (i+a) := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [tri,triSucc d,ih,ih,ih,show i+1+a=i+a+1 by omega,show i+2+a=i+a+2 by omega]

lemma double (f : ℕ → ℤ) (d i : ℕ) :
    (2:ℤ) ∣ tri d (push f) i-tri (2*d+1) f (2*i+2) := by
  induction d generalizing i with
  | zero => simp [push,tri]
  | succ d ih =>
    have h:=ih i
    have p:=ih (i+1)
    have q:=ih (i+2)
    rw [show 2*(i+1)+2=2*i+2+2 by omega] at p
    rw [show 2*(i+2)+2=2*i+2+4 by omega] at q
    rw [tri,show 2*(d+1)+1=(2*d+1)+1+1 by omega,triSucc (2*d+1+1)]
    simp only [triSucc (2*d+1),Nat.add_assoc,Nat.reduceAdd] at h p q ⊢
    omega

def test (n d : ℕ) (f : ℕ → ℤ) := ∀ i : ℕ, i+2*d < n → (2:ℤ) ∣ tri d f i
lemma extend {f : ℕ → ℤ} {e : ℕ} (h : test n d f) (he : d≤e) : test n e f := by
  induction e,he using Nat.le_induction with
  | base => exact h
  | succ e _ ih =>
    intro i hi
    rw [tri]
    exact dvd_add (dvd_add (ih i (by omega)) (ih (i+1) (by omega))) (ih (i+2) (by omega))

def kills (k d : ℕ) (v : List ℕ) :=
  ∀ f, test (4*k+1) d f → (2:ℤ) ∣ S v f
lemma base (p : Pair k u v) : kills k 0 v := by
  intro f h
  let g:=fun i=>if i≤4*k then f i else 0
  rw [DiatomicPair.support p.2.1.1 _ g (fun i hi=>by simp [g,show i≤4*k by omega])]
  apply modZero
  intro i
  unfold g
  split
  · exact h i (by omega)
  exact dvd_zero _

lemma rise (h : kills k d v) : kills (2*k+1) (2*d+1) (E v) := by
  intro f hf
  rw [S_E]
  apply h (push f)
  intro i hi
  have r:=hf (2*i+2) (by omega)
  have t:=double f d i
  omega

lemma lists (a m : ℕ) : ∃ (k : ℕ) (u v : List ℕ),
    k+1=2^a*(m+1) ∧ Pair k u v ∧ kills k (2^a-1) v := by
  induction a with
  | zero =>
    obtain ⟨u,v,p⟩:=exists_pair m
    exact ⟨m,u,v,by simp,p,base p⟩
  | succ a ih =>
    obtain ⟨k,u,v,e,p,h⟩:=ih
    refine ⟨_,_,_,?_,p.oddPair,?_⟩
    · rw [pow_succ',mul_assoc,←e];omega
    have : 0 < (2:ℕ)^a := by positivity
    rw [show 2^(a+1)-1=2*(2^a-1)+1 by rw [pow_succ'];omega]
    exact rise h

def level (d : ℕ) (z : Z n) := ∀ i : ℕ, 0 < i → i+2*d < n →
  (2:ℤ) ∣ tri d (atN z) i
lemma pairEven (p : Pair k u v) (e : n=4*k+4) (h : kills k d v)
    (z : Z n) (hz : level d z) (l : ℕ) (hl : 2≤l) (hu : l≤3) :
    (2:ℤ) ∣ dotProduct (DiatomicSecond.col n v l) z := by
  rw [dotProduct_comm]
  have a (i : Fin n) : z i = atN z i.val := by simp [atN,i.isLt]
  simp only [dotProduct]
  conv => rhs;arg 2;ext i;lhs;rw [a i]
  rw [colEval p.2.1.1 (by omega) (atN z)]
  apply h
  intro i hi
  rw [commute]
  exact hz _ (by omega) (by omega)

def mat (n j : ℕ) := hankel s j n * (full n).adjugate

lemma row (z : Z n) (j : ℕ) (i : Fin n) :
    (mat n j *ᵥ z) i=ev s ((full n).adjugate *ᵥ z) (i.val+j) := by
  rw [mat,←mulVec_mulVec]
  simp only [mulVec,dotProduct,hankel,ev]
  apply Finset.sum_congr rfl
  intro l _
  rw [show i.val+l.val+j=l.val+(i.val+j) by omega]

lemma firstTwo (p : Pair k u v) (e : n=4*k+4) (h : kills k d v)
    (z : Z n) (hz : level d z) (l : ℕ) (hl : 2≤l) (hu : l≤3) :
    (2:ℤ) ∣ ev s ((full n).adjugate *ᵥ z) (l-2) := by
  have t:=pairCol p e l hl hu ((full n).adjugate *ᵥ z)
  rw [kk,mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul] at t
  have g:=dvd_mul_of_dvd_right (pairEven p e h z hz l hl hu) (full n).det
  omega

lemma evenRows (p : Pair k u v) (e : n=4*k+4) (h : kills k d v)
    (z : Z n) (hz : level d z) (j : ℕ) (i : Fin n) :
    (2:ℤ) ∣ (mat n j *ᵥ z) i := by
  have p0:=firstTwo p e h z hz 2 le_rfl (by decide)
  have p1:=firstTwo p e h z hz 3 (by decide) le_rfl
  have t:=pper ((full n).adjugate *ᵥ z) 0 0 (by simpa using p0) (by simpa using p1) (i.val+j)
  rw [row]
  simpa using t

lemma raiseRow (z : Z n) (j : ℕ) (hj : j≤1) (i : ℕ) (hi : i+2 < n) :
    tri 1 (atN (mat n j *ᵥ z)) i=2*((full n).det*atN z (i+j)) := by
  simp only [tri,atN,dif_pos (show i < n by omega),dif_pos (show i+1 < n by omega),
    dif_pos hi,dif_pos (show i+j < n by omega),row]
  rw [show i+1+j=i+j+1 by omega,show i+2+j=i+j+2 by omega,ev2]
  have a:=applyRow b ((full n).adjugate *ᵥ z) ⟨i+j,by omega⟩
  change (full n *ᵥ _) _ = _ at a
  rw [mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul] at a
  rw [a]

lemma raiseIter (z y : Z n) (j : ℕ) (hj : j≤1) (c : ℤ)
    (h : ∀ i, i+2 < n → tri 1 (atN y) i=c*atN z (i+j)) (d i : ℕ) (hi : i+2*(d+1) < n) :
    tri (d+1) (atN y) i=c*tri d (atN z) (i+j) := by
  induction d generalizing i with
  | zero => exact h i hi
  | succ d ih =>
    rw [triSucc (d+1),ih i (by omega),ih (i+1) (by omega),ih (i+2) (by omega),
      show i+1+j=i+j+1 by omega,show i+2+j=i+j+2 by omega,triSucc d (atN z),mul_add,mul_add]

lemma advance (p : Pair k u v) (e : n=4*k+4) (h : kills k d v)
    (z : Z n) (hz : level d z) (j : ℕ) (hj : j≤1) :
    ∃ y : Z n, mat n j *ᵥ z=(2:ℤ) • y ∧ level (d+1) y := by
  choose y hy using evenRows p e h z hz j
  have eq : mat n j *ᵥ z=(2:ℤ) • y:=funext hy
  refine ⟨y,eq,?_⟩
  have q (i : ℕ) (hi : i+2 < n) : tri 1 (atN y) i=(full n).det*atN z (i+j) := by
    have a:=raiseRow z j hj i hi
    rw [eq] at a
    have r (l : ℕ) : atN ((2:ℤ) • y) l=2*atN y l := by unfold atN;split <;> simp
    simp only [tri,r] at a ⊢
    omega
  intro i h0 hi
  rw [raiseIter z y j hj _ q d i hi]
  exact dvd_mul_of_dvd_right (hz _ (by omega) (by omega)) _

def word (n : ℕ) (w : List Bool) :=
  (w.map (fun t=>mat n (if t then 1 else 0))).prod

lemma scaled (p : Pair k u v) (e : n=4*k+4) (h : kills k d v)
    (z : Z n) (l : ℕ) (hz : level l z) (w : List Bool) (hw : l+w.length≤d+1) :
    ∃ y : Z n, word n w *ᵥ z=(2:ℤ)^w.length • y ∧ level (l+w.length) y := by
  induction w with
  | nil => exact ⟨z,by simp [word],hz⟩
  | cons t w ih =>
    rw [List.length_cons] at hw
    obtain ⟨y,hy,ty⟩:=ih (by omega)
    have f : kills k (l+w.length) v:=fun _ hf=>h _ (extend hf (by omega))
    obtain ⟨x,hx,lx⟩:=advance p e f y ty (if t then 1 else 0) (by split <;> omega)
    refine ⟨x,?_,lx⟩
    rw [show word n (t::w)=mat n (if t then 1 else 0)*word n w by simp [word],
      ←mulVec_mulVec,hy,mulVec_smul,hx,smul_smul,List.length_cons,pow_succ]

lemma oneStep (z : Z n) (t : Bool) :
    level 1 (mat n (if t then 1 else 0) *ᵥ z) := by
  intro i _ hi
  rw [raiseRow z _ (by split <;> omega) i hi]
  exact dvd_mul_right _ _

lemma matrixDiv (p : Pair k u v) (e : n=4*k+4) (h : kills k d v)
    (w : List Bool) (hw : w.length≤d+1) (i j : Fin n) :
    (2:ℤ)^(w.length-1) ∣ word n w i j := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w t _ =>
    have g:=scaled p e h _ 1 (oneStep (Pi.single j 1) t) w (by simpa [Nat.add_comm] using hw)
    obtain ⟨y,hy,_⟩:=g
    refine ⟨y i,?_⟩
    have u:=congrFun hy i
    rw [mulVec_mulVec,mulVec_single] at u
    simpa [word,smul_eq_mul] using u

lemma columnDiv (p : Pair k u v) (e : n=4*k+4) (h : kills k d v)
    (w : List Bool) (hw : w.length≤d+1) (i j : Fin n) (hj : j.val=0) :
    (2:ℤ)^w.length ∣ word n w i j := by
  have h0 : level 0 (Pi.single j 1) := by
    intro r hr lt
    have f : r < n:=by omega
    have g : (⟨r,f⟩:Fin n)≠j:=by intro eq;have:=congrArg Fin.val eq;simp [hj] at this;omega
    simp [tri,atN,f,Pi.single_apply,g]
  obtain ⟨y,hy,_⟩:=scaled p e h _ 0 h0 w (by simpa [Nat.add_comm] using hw)
  refine ⟨y i,?_⟩
  have t:=congrFun hy i
  rw [mulVec_single] at t
  simpa [smul_eq_mul] using t

end
end DiatomicDepth

theorem stern_diatomic_adjugate_word_divisibility (a m : ℕ) (w : List Bool)
    (hw : w.length≤2^a) :
    let n:=4*(2^a*(m+1))
    let H:=fun r : ℕ => Matrix.of (fun i j : Fin n => (sternDiatomic (i.val+j.val+r):ℤ))
    let K:=Matrix.of (fun i j : Fin n =>
      (((sternDiatomic (i.val+j.val)+sternDiatomic (i.val+j.val+1)+
        sternDiatomic (i.val+j.val+2))/2 : ℕ):ℤ))
    let W:=(w.map (fun t => H (if t then 1 else 0)*K.adjugate)).prod
    ∀ i j : Fin n, ((2:ℤ)^(w.length-1) ∣ W i j) ∧ (j.val=0 → (2:ℤ)^w.length ∣ W i j) := by
  obtain ⟨k,u,v,t,p,h⟩:=DiatomicDepth.lists a m
  have hn : 4*(2^a*(m+1))=4*k+4 := by omega
  have hl : w.length≤2^a-1+1 := by omega
  intro n H K W i j
  exact ⟨DiatomicDepth.matrixDiv p hn h w hl i j,DiatomicDepth.columnDiv p hn h w hl i j⟩
