import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicFilteredBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicFilteredOddPencil
import AFTD.Kb.NumberTheory.SternDiatomicBinaryInverse
import AFTD.Kb.NumberTheory.SternDiatomicFilteredTwoLifts
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.NumberTheory.SternDiatomicUnshiftedLift
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicDyadicComplementaryLifts
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor
import AFTD.Kb.NumberTheory.SternDiatomicFilteredEvenDiscriminant
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.F

/-!
# stern_diatomic_filtered_second_shift

Topic: elementary_number_theory   Node: 90d7cad246dd

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1. Structural step from the odd pencil and the strengthened binary lift to stern_diatomic_filtered_dyadic_nonvanishing.

For every natural n, the determinant over the rationals of the order-n matrix with entry s(i+j+2)+s(i+j+3)+s(i+j+4) is nonzero. The row and column indices start at zero and s denotes the diatomic sequence.
-/

namespace DiatomicSecond
open DiatomicLift DiatomicPair Matrix LUMoment
set_option maxHeartbeats 2600000
set_option maxRecDepth 3000
variable {n m k : ℕ} {u v : List ℕ}

def a (j : ℕ) : ℤ := s (j+1) + s (j+2)
def ev (g : ℕ → ℤ) (f : Fin n → ℤ) (i : ℕ) := ∑ j, g (j.val+i) * f j
def dot (g : ℕ → ℤ) (f z : Fin n → ℤ) := ∑ i, ev g f i.val * z i
def rows (m : ℕ) (f : Fin n → ℤ) := ∀ i < m, (2:ℤ) ∣ ev t f (i+1)
def null (m : ℕ) (f : Fin n → ℤ) := ∀ i < m, ev t f (i+1)=0

lemma symm (g : ℕ → ℤ) (f z : Fin n → ℤ) : dot g f z=dot g z f := by
  simp only [dot,ev,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [Nat.add_comm]
  ring

lemma evadd (g : ℕ → ℤ) (f z : Fin n → ℤ) (i : ℕ) :
    ev g (f+2 • z) i = ev g f i+2*ev g z i := by
  simp only [ev,Pi.add_apply,two_smul,mul_add,Finset.sum_add_distrib,two_mul]
lemma expand (g : ℕ → ℤ) (f z : Fin n → ℤ) :
    dot g (f+2 • z) (f+2 • z) = dot g f f + 4*dot g f z + 4*dot g z z := by
  have r : dot g (f+2 • z) (f+2 • z) = dot g f f+2*dot g z f+2*dot g f z+4*dot g z z := by
    unfold dot
    simp only [evadd, Finset.mul_sum,← Finset.sum_add_distrib]
    simp only [Pi.add_apply,two_smul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  rw [r,symm g z f]
  ring

lemma stepA (i : ℕ) : a (2*i)=s i+2*s (i+1) := by
  rw [a,DiatomicLift.odd,show 2*i+2=2*(i+1) by omega,DiatomicLift.even]
  ring

lemma diagA (f : Fin n → ℤ) : (2:ℤ) ∣ dot a f f - ev s f 0 := by
  suffices h : ∀ U : Finset (Fin n),
      (2:ℤ) ∣ (∑ i ∈ U, ∑ j ∈ U, a (j.val+i.val)*f j * f i) - ∑ i ∈ U, s i.val * f i by
    simpa only [dot,ev,Finset.sum_mul,Nat.add_zero] using h Finset.univ
  intro U
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    have h : (2:ℤ) ∣ a (i.val+i.val)*f i*f i - s i.val*f i := by
      rw [← two_mul,stepA]
      have hp : (2:ℤ) ∣ f i * (f i-1) := by
        rcases (show 2 ∣ f i ∨ 2 ∣ f i-1 by omega) with p|p
        · exact dvd_mul_of_dvd_left p _
        · exact dvd_mul_of_dvd_right p _
      rw [show (s i.val+2*s (i.val+1))*f i*f i - s i.val*f i =
        s i.val * (f i*(f i-1)) + 2*(s (i.val+1)*f i*f i) by ring]
      exact dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_right _ _)
    have e : ∑ j ∈ U, a (j.val+i.val)*f j*f i = ∑ j ∈ U, a (i.val+j.val)*f i*f j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.add_comm]
      ring
    simp only [Finset.sum_insert hi,Finset.sum_add_distrib]
    rw [e]
    omega

def col (n : ℕ) (l : List ℕ) (d : ℕ) (j : Fin n) : ℤ :=
  S l fun i => if i+d=j.val then 1 else 0

lemma colEval {d : ℕ} (hu : peak k u) (hn : 4*k+d ≤ n+3) (g : ℕ → ℤ) :
    ∑ j : Fin n, g j.val * col n u d j = S u (fun i => g (i+d)) := by
  let f (j : Fin n) (i : ℕ) := g j.val * (if i+d=j.val then (1:ℤ) else 0)
  have e (l : List ℕ) : ∑ j : Fin n, S l (f j) = S l (fun i => ∑ j, f j i) := by
    induction l with
    | nil => simp
    | cons i l ih => simp only [S_cons,Finset.sum_add_distrib,ih]
  have he (j : Fin n) : S u (f j) = g j.val * col n u d j := by
    rw [col,← S_mul]
  simp_rw [← he]
  rw [e]
  apply DiatomicPair.support hu
  intro i hi
  have h : i+d < n := by omega
  rw [Finset.sum_eq_single (⟨i+d,h⟩ : Fin n)]
  · simp [f]
  · intro j _ hj
    simp only [f,if_neg (show i+d≠j.val from fun e => hj (Fin.ext e.symm)),mul_zero]
  · simp

lemma colTop {d : ℕ} (hu : peak k u) (j : Fin n) (hj : 4*k+d ≤ j.val+4) :
    col n u d j = if k ≠ 0 ∧ 4*k-4+d=j.val then 1 else 0 := by
  rw [col,hu _ (by intro i hi;exact if_neg (by omega))]
  split_ifs <;> omega

def V (n : ℕ) (u v : List ℕ) := col n u 0 + col n v 0
def W (n : ℕ) (v : List ℕ) := col n v 1 + col n v 2 + col n v 3
lemma Vev (p : Pair k u v) (hn : 4*k<n) (g : ℕ → ℤ) :
    ∑ j : Fin n, g j.val * V n u v j = S (u++v) g := by
  simp only [V,Pi.add_apply,mul_add,Finset.sum_add_distrib,S_app]
  rw [colEval p.1.1 (by omega) g, colEval p.2.1.1 (by omega) g]
  simp

lemma Wev (p : Pair k u v) (hn : 4*k+3<n) (g : ℕ → ℤ) :
    ∑ j : Fin n, g j.val * W n v j = S v (fun i => g (i+1)+g (i+2)+g (i+3)) := by
  simp only [W,Pi.add_apply,mul_add,Finset.sum_add_distrib,S_add]
  rw [colEval p.2.1.1 (by omega) g, colEval p.2.1.1 (by omega) g, colEval p.2.1.1 (by omega) g]

lemma primV (p : Pair k u v) (hn : 4*k<n) : primitive (V n u v) := by
  refine ⟨⟨4*k,hn⟩,?_⟩
  simp only [V,Pi.add_apply]
  rw [colTop p.1.1 _ (by simp),colTop p.2.1.1 _ (by simp;omega)]
  simp only
  split_ifs <;> omega

lemma primW (p : Pair k u v) (hn : 4*k+3<n) : primitive (W n v) := by
  refine ⟨⟨4*k+3,hn⟩,?_⟩
  simp only [W,Pi.add_apply]
  rw [colTop p.2.1.1 _ (by simp;omega),colTop p.2.1.1 _ (by simp;omega),
    colTop p.2.1.1 _ (by simp;omega)]
  simp only
  split_ifs <;> omega

lemma Vrows (p : Pair k u v) (hn : 4*k<n) (hm : m ≤ 4*k+2) : rows m (V n u v) := by
  intro i hi
  unfold ev
  rw [Vev p hn (fun j => t (j+(i+1))),S_app]
  change (2:ℤ) ∣ T u (i+1)+T v (i+1)
  by_cases h : i=0
  · subst i
    exact dvd_add p.1.2.1 p.2.1.2.1
  have a1 := p.1.2.2 (i+1) (by omega) (by omega)
  have a2 := p.2.1.2.2 (i+1) (by omega) (by omega)
  omega

lemma Vdot (p : Pair k u v) (hn : 4*k<n) :
    dot a (V n u v) (V n u v) =
      DiatomicOrigin.M (u++v) (u++v) 1 + DiatomicOrigin.M (u++v) (u++v) 2 := by
  have h (i : ℕ) : ev a (V n u v) i = S (u++v) (fun j => a (i+j)) := by
    unfold ev
    rw [Vev p hn (fun j => a (j+i))]
    simp only [Nat.add_comm i]
  rw [dot,Vev p hn (ev a (V n u v))]
  rw [funext h]
  simp only [a,S_add,DiatomicOrigin.M,L]

def regular (h n : ℕ) := (hankel DiatomicBinary.b h n).det ≠ 0

lemma regular0 (h n : ℕ) (hl : h ≤ 2) (hn : (n+h)%4=0 ∨ n%4=0) : regular h n := by
  by_cases z : n=0
  · subst n
    unfold regular
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  rcases hn with he|he
  · exact DiatomicBinary.regularG 0 ((n+h)/4) (by omega) h n hl (.inl (by simp;omega))
  · exact DiatomicBinary.regularG 0 (n/4) (by omega) h n hl (.inr (by simp;omega))

lemma divVec (f : Fin n → ℤ) (h : ℕ) (hr : regular h n)
    (he : ∀ i : Fin n, (2:ℤ) ∣ ev t f (i.val+h)) :
    ∀ j, (2:ℤ) ∣ f j := by
  let w : Fin n → F := fun j => f j
  have hw : (hankel DiatomicBinary.b h n) *ᵥ w=0 := by
    funext i
    have e := residue_zero (he i)
    simp only [ev,t,Int.cast_sum,Int.cast_mul,Int.cast_natCast] at e
    change ∑ j : Fin n, (DiatomicBinary.half (i.val+j.val+h):F)*(f j : F)=0
    convert e using 2
    rename_i j _
    rw [show i.val+j.val+h=j.val+(i.val+h) by omega]
  have hw' : w=0 := Matrix.eq_zero_of_mulVec_eq_zero hr hw
  exact fun j => even_of_zero (congrFun hw' j)

lemma endpoint (r : regular 1 m ∨ regular 2 m) :
    ∃ j : Fin (m+1), ∀ f : Fin (m+1) → ℤ, rows m f → (2:ℤ) ∣ f j →
      ∀ i, (2:ℤ) ∣ f i := by
  rcases r with hr|hr
  · refine ⟨Fin.last m, fun f hf hj => ?_⟩
    have hc : ∀ i : Fin m, (2:ℤ) ∣ f i.castSucc := by
      apply divVec (fun i : Fin m => f i.castSucc) 1 hr
      intro i
      have hi := hf i.val i.isLt
      rw [ev,Fin.sum_univ_castSucc] at hi
      exact (dvd_add_left (dvd_mul_of_dvd_right hj _)).mp hi
    intro j
    exact Fin.lastCases hj hc j
  · refine ⟨0, fun f hf hj => ?_⟩
    have hc : ∀ i : Fin m, (2:ℤ) ∣ f i.succ := by
      apply divVec (fun i : Fin m => f i.succ) 2 hr
      intro i
      have hi := hf i.val i.isLt
      rw [ev,Fin.sum_univ_succ] at hi
      have e := (dvd_add_right (dvd_mul_of_dvd_right hj _)).mp hi
      simpa only [ev,Fin.val_succ,show ∀ j : ℕ, j+1+(i.val+1)=j+(i.val+2) by intro j;omega] using e
    intro j
    exact Fin.cases hj hc j

lemma unique (r : regular 1 m ∨ regular 2 m) (f g : Fin (m+1) → ℤ)
    (hf : rows m f) (hg : rows m g) (pf : primitive f) (pg : primitive g) :
    ∃ z : Fin (m+1) → ℤ, f=g+2 • z := by
  obtain ⟨j,hj⟩:=endpoint r
  obtain ⟨i,hi⟩:=pf
  obtain ⟨l,hl⟩:=pg
  have q : ¬ (2:ℤ) ∣ f j := fun h => hi (hj _ hf h i)
  have w : ¬ (2:ℤ) ∣ g j := fun h => hl (hj _ hg h l)
  have h : rows m (f-g) := by
    intro i hi
    simpa only [ev,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib] using dvd_sub (hf i hi) (hg i hi)
  have u := hj _ h (by rw [Pi.sub_apply];omega)
  choose z hz using u
  use z
  funext i
  have hv := hz i
  simp only [Pi.sub_apply] at hv
  simp only [Pi.add_apply,two_smul]
  omega

lemma easy (hm : m%4=0 ∨ m%4=2) (f : Fin (m+1) → ℤ)
    (hf : rows m f) (pf : primitive f) : dot a f f ≠ 0 := by
  let k := m/4
  obtain ⟨u,v,p,ha,_⟩ := stern_diatomic_filtered_two_lifts k
  have hn : 4*k < m+1 := by unfold k;omega
  have hr : regular 1 m ∨ regular 2 m := by
    rcases hm with h|h
    · exact .inl (regular0 _ _ (by decide) (.inr h))
    · exact .inr (regular0 _ _ (by decide) (.inl (by omega)))
  obtain ⟨z,rfl⟩ := unique hr f _ hf (Vrows p hn (by unfold k;omega)) pf (primV p hn)
  rw [expand,Vdot p hn]
  omega

def qev (v : List ℕ) (f : Fin n → ℤ) (h : ℕ) := S v (fun i => ev t f (i+1+h))

lemma qadd (v : List ℕ) (f z : Fin n → ℤ) (h : ℕ) :
    qev v (f+2 • z) h = qev v f h+2*qev v z h := by
  simp only [qev,evadd,S_add,S_mul]

lemma qmod (p : Pair k u v) (hn : n ≤ 4*k+5) (f : Fin n → ℤ) :
    (2:ℤ) ∣ qev v f 1 - ev s f 0 := by
  have eq (l : List ℕ) : qev l f 1 = ∑ i : Fin n, T l (i.val+2) * f i := by
    induction l with
    | nil => simp [qev,T]
    | cons j l ih =>
      simp only [qev,T,ev,S_cons,add_mul,Finset.sum_add_distrib] at ih ⊢
      rw [ih]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [show i.val+(j+1+1)=j+(i.val+2) by omega]
  rw [eq,ev,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [← sub_mul,Nat.add_zero]
  refine dvd_mul_of_dvd_left (show (2:ℤ) ∣ T v (i.val+2) - s i.val from ?_) _
  have a1 := p.2.1.2.2 (i.val+2) (by omega) (by omega)
  have a2 := period i.val 1
  rw [show i.val+2+1=i.val+3*1 by omega] at a1
  have h := dvd_add a1 a2
  rw [sub_add_sub_cancel] at h
  exact h

lemma qzero (p : Pair k u v) (hm : 4*k+1 < m) {f : Fin n → ℤ}
    (hf : null m f) : qev v f 1=0 := by
  rw [qev,p.2.1.1 _ (by intro i hi;exact hf (i+1) (by omega))]
  rw [if_neg (by omega)]
  exact hf _ (by omega)

lemma liftOne (hm : m%4=1) (f : Fin (m+1) → ℤ) (hf : null m f)
    (pf : primitive f) : dot a f f ≠ 0 := by
  intro hz
  let k := m/4
  obtain ⟨u,v,p,_,_⟩ := stern_diatomic_filtered_two_lifts k
  have hk : m=4*k+1 := by unfold k;omega
  have e : (2:ℤ) ∣ ev t f (m+1) := by
    have h := qmod p (by omega) f
    have h' := diagA f
    rw [qev,p.2.1.1 _ (by intro i hi;exact hf (i+1) (by omega)),if_neg (by omega),
      show 4*(k+1)-4+1=m by omega] at h
    omega
  let w : Fin (m+1+1) → ℤ := Fin.lastCases 0 f
  have eq (g : ℕ → ℤ) (i : ℕ) : ev g w i=ev g f i := by
    simp [ev,Fin.sum_univ_castSucc,w]
  have pr : primitive w := by
    obtain ⟨j,hj⟩:=pf
    exact ⟨j.castSucc,by simpa [w] using hj⟩
  have hr : rows (m+1) w := by
    intro i hi
    rw [eq]
    by_cases h : i=m
    · subst i;exact e
    rw [hf i (by omega)]
    exact dvd_zero _
  apply easy (m:=m+1) (.inr (by omega)) w hr pr
  rw [dot,Fin.sum_univ_castSucc]
  simp only [eq,w,Fin.lastCases_castSucc,Fin.lastCases_last,Fin.val_castSucc,mul_zero,add_zero]
  exact hz

lemma Wrow (p : Pair k u v) (hn : 4*k+3 < n) (i : ℕ) :
    ev t (W n v) i = T v (i+1)+T v (i+2)+T v (i+3) := by
  unfold ev
  rw [Wev p hn (fun j => t (j+i))]
  simp only [S_add,T, Nat.add_assoc, Nat.add_comm 1 i,Nat.add_comm 2 i,Nat.add_comm 3 i]

lemma Wrows (p : Pair k u v) (hm : m=4*k+3) : rows m (W (m+1) v) := by
  intro i hi
  rw [Wrow p (by omega)]
  have g := p.2.1.2.2
  have h1 := g (i+1+1) (by omega) (by omega)
  have h2 := g (i+1+2) (by omega) (by omega)
  have h3 := g (i+1+3) (by omega) (by omega)
  have h4 := two (i+1+1+1)
  rw [show i+1+2+1=i+1+1+1+1 by omega] at h2
  rw [show i+1+3+1=i+1+1+1+2 by omega] at h3
  omega

lemma Wdot (p : Pair k u v) (hn : 4*k+3 < n) (f : Fin n → ℤ) :
    dot a f (W n v) = 2*(qev v f 1 + qev v f 2) := by
  have e (i : ℕ) : ev a f (i+1)+ev a f (i+2)+ev a f (i+3) =
      2*(ev t f (i+1+1)+ev t f (i+1+2)) := by
    simp only [ev,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [a,← Nat.add_assoc]
    have h1 := two (j.val+i+1+1)
    have h2 := two (j.val+i+1+2)
    simp only [Nat.add_assoc,Nat.reduceAdd] at h1 h2 ⊢
    linear_combination (f j)*h1+(f j)*h2
  rw [dot,Wev p hn (ev a f)]
  simp only [e,S_mul,S_add,qev]

lemma Wtest (p : Pair k u v) (hn : 4*k+3 < n) :
    2*qev v (W n v) 2 =
      DiatomicOrigin.M v v 4 + 2*DiatomicOrigin.M v v 5 +
      3*DiatomicOrigin.M v v 6 + 2*DiatomicOrigin.M v v 7 + DiatomicOrigin.M v v 8 := by
  have e (i : ℕ) : 2*ev t (W n v) (i+1+2) =
      S v (fun j => s (i+j+4)+2*s (i+j+5)+3*s (i+j+6)+2*s (i+j+7)+s (i+j+8)) := by
    unfold ev
    rw [Wev p hn (fun j => t (j+(i+1+2))),← S_mul]
    congr 1
    funext j
    rw [show j+1+(i+1+2)=i+j+4 by omega,show j+2+(i+1+2)=i+j+5 by omega,
      show j+3+(i+1+2)=i+j+6 by omega]
    have h1:=two (i+j+4)
    have h2:=two (i+j+5)
    have h3:=two (i+j+6)
    simp only [Nat.add_assoc,Nat.reduceAdd] at h1 h2 h3 ⊢
    linear_combination -h1-h2-h3
  rw [qev,← S_mul]
  simp only [e,S_add,S_mul,DiatomicOrigin.M,L]

lemma liftThree (hm : m%4=3) (f : Fin (m+1) → ℤ) (hf : null m f)
    (pf : primitive f) : dot a f f ≠ 0 := by
  let k:=m/4
  have hk : m=4*k+3 := by unfold k;omega
  obtain ⟨u,v,p,_,he⟩ := stern_diatomic_filtered_two_lifts k
  have hn : 4*k+3 < m+1 := by omega
  have hr : regular 1 m := regular0 _ _ (by decide) (.inl (by omega))
  have hf' : rows m f := fun i hi => by rw [hf i hi];exact dvd_zero _
  have hq := qzero p (by omega) hf
  obtain ⟨z,rfl⟩ := unique (.inl hr) f _ hf' (Wrows p hk) pf (primW p hn)
  rw [qadd] at hq
  have h1:=diagA z
  have h2:=qmod p (by omega) z
  rw [expand,symm a (W _ _) z,Wdot p hn z,Wdot p hn (W _ _)]
  have h3:=Wtest p hn
  omega

lemma noIso (f : Fin (m+1) → ℤ) (hf : null m f) (hp : primitive f) : dot a f f ≠ 0 := by
  have hr : rows m f := fun i hi => by rw [hf i hi];exact dvd_zero _
  rcases (show m%4=0 ∨ m%4=2 ∨ m%4=1 ∨ m%4=3 by omega) with h|h|h|h
  · exact easy (.inl h) f hr hp
  · exact easy (.inr h) f hr hp
  · exact liftOne h f hf hp
  · exact liftThree h f hf hp

lemma vanish (f : Fin (m+1) → ℤ) (hf : null m f) (he : dot a f f=0) : f=0 := by
  by_contra hn
  obtain ⟨i,hi⟩:=Function.ne_iff.mp hn
  change f i ≠ 0 at hi
  clear hn
  generalize hd : (f i).natAbs = d
  induction d using Nat.strong_induction_on generalizing f with
  | h d ih =>
    have hp : ¬ primitive f := fun p => noIso f hf p he
    unfold primitive at hp
    push Not at hp
    choose w hw using hp
    have e : f = 0+2 • w := by
      funext j
      simp only [Pi.add_apply,Pi.zero_apply,zero_add,two_smul]
      rw [hw j,two_mul]
    have h0 (g : ℕ → ℤ) (i : ℕ) : ev g (0 : Fin (m+1) → ℤ) i=0 := by simp [ev]
    have hw' : null m w := by
      intro j hj
      have u:=hf j hj
      rw [e,evadd,h0] at u
      omega
    have h1 (z : Fin (m+1) → ℤ) : dot a 0 z=0 := by simp [dot,h0]
    rw [e,expand,h1,h1] at he
    have hw0 := hw i
    exact ih (w i).natAbs (by omega) w hw' (by omega) (by omega) rfl

def A0 (m : ℕ) : Matrix (Fin (m+1)) (Fin (m+1)) ℤ := fun i j => a (j.val+i.val)
def K0 (m : ℕ) : Matrix (Fin m) (Fin (m+1)) ℤ := fun i j => t (j.val+(i.val+1))
def boardZ (m : ℕ) := fromBlocks (A0 m) (K0 m)ᵀ (K0 m) 0

lemma detBoard (ha : (hankel t 2 m).det ≠ 0) : (boardZ m).det ≠ 0 := by
  intro hz
  obtain ⟨w,hw,hv⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hz
  let f := w ∘ Sum.inl
  let y := w ∘ Sum.inr
  rw [boardZ,fromBlocks_mulVec,Matrix.zero_mulVec,add_zero] at hv
  have hl : A0 m *ᵥ f + (K0 m)ᵀ *ᵥ y = 0 :=
    funext (fun i => congrFun hv (Sum.inl i))
  have hr : K0 m *ᵥ f = 0 := funext (fun i => congrFun hv (Sum.inr i))
  have hn : null m f := fun i hi => congrFun hr ⟨i,hi⟩
  have eq : dot a f f = 0 := by
    have e := congrArg (fun z => f ⬝ᵥ z) hl
    simp only [dotProduct_add,dotProduct_zero,Matrix.dotProduct_mulVec f (K0 m)ᵀ,
      Matrix.vecMul_transpose,hr,zero_dotProduct,add_zero] at e
    rw [dotProduct_comm] at e
    exact e
  have hf := vanish f hn eq
  rw [hf,Matrix.mulVec_zero,zero_add] at hl
  have hy : y=0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero ha
    funext i
    have h := congrFun hl i.succ
    simp only [Matrix.mulVec,dotProduct,transpose_apply,K0,Fin.val_succ,
      Pi.zero_apply,hankel] at h ⊢
    simpa only [Nat.add_assoc,Nat.reduceAdd,Nat.add_left_comm 1] using h
  apply hw
  funext i
  cases i with
  | inl i => exact congrFun hf i
  | inr i => exact congrFun hy i

lemma transferBack (n : ℕ) (h : (hankel DiatomicBlocks.t 2 n).det ≠ 0) :
    (hankel t 2 n).det ≠ 0 := by
  have e : hankel DiatomicBlocks.t 2 n =
      (2:ℚ) • (Int.castRingHom ℚ).mapMatrix (hankel t 2 n) := by
    ext i j
    simp [hankel,DiatomicBlocks.t,DiatomicBlocks.s,t]
    exact_mod_cast DiatomicBinary.twice (i.val+j.val+2)
  intro hz
  apply h
  rw [e,Matrix.det_smul,← RingHom.map_det,hz,map_zero,mul_zero]

open DiatomicDisc DiatomicPencil in
lemma oddBoard (m : ℕ) (hm : (hankel t 2 m).det ≠ 0) :
    (hankel DiatomicBlocks.t 2 (2*m+1)).det ≠ 0 := by
  have e : (Int.castRingHom ℂ).mapMatrix (boardZ m) =
      (2:ℂ)⁻¹ • board (headM 1 m) (capRect 1 m) := by
    have g (i : ℕ) : (t i:ℂ) = (2:ℂ)⁻¹ * tD i := by
      have h : tD i=2*(t i:ℂ) := by
        unfold tD sD t
        exact_mod_cast DiatomicBinary.twice i
      rw [h,inv_mul_cancel_left₀ (by norm_num : (2:ℂ)≠0)]
    ext i j
    cases i <;> cases j <;>
      simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Int.coe_castRingHom,
        boardZ,board,Matrix.smul_apply,smul_eq_mul,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
        fromBlocks_apply₂₁,fromBlocks_apply₂₂,transpose_apply,Matrix.zero_apply,Int.cast_zero,mul_zero]
    · simp only [A0,headM,Matrix.of_apply,inv_mul_cancel_left₀ (by norm_num : (2:ℂ)≠0)]
      simp [a,s,sD,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    · simp only [K0,capRect,Matrix.of_apply,g,Nat.add_assoc,Nat.add_left_comm]
    · simp only [K0,capRect,Matrix.of_apply,g,Nat.add_assoc,Nat.add_left_comm]
  have l (r d : ℕ) : (Rat.castHom ℂ).mapMatrix (hankel DiatomicBlocks.t r d) =
      hankel tD r d := by
    ext i j
    simp [hankel,DiatomicBlocks.t,DiatomicBlocks.s,tD,sD]
  intro hz
  have hs := congrArg (Rat.castHom ℂ) hz
  rw [RingHom.map_det,l,map_zero,show 2=2*(1:ℕ) by rfl,parity] at hs
  apply detBoard hm
  have hz' : (Int.castRingHom ℂ) (boardZ m).det = 0 := by
    rw [RingHom.map_det,e,Matrix.det_smul,hs,mul_zero]
  change ((boardZ m).det : ℂ) = 0 at hz'
  exact_mod_cast hz'

lemma main (n : ℕ) : (hankel DiatomicBlocks.t 2 n).det ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n%2=0
    · exact DiatomicBinary.transferG _ _ (regular0 2 n (by decide) (by omega))
    let m := n/2
    have ht : n=2*m+1 := by unfold m;omega
    have hh := transferBack m (ih m (by omega))
    rw [ht]
    exact oddBoard m hh
end DiatomicSecond

theorem stern_diatomic_filtered_second_shift (n : ℕ) :
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ) + sternDiatomic (j+1) +
      sternDiatomic (j+2)) 2 n).det ≠ 0 := DiatomicSecond.main n
