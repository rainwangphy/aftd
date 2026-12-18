import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiSixLeafPellLoss
import AFTD.Kb.Tcs.BonsaiHookRow
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.V

/-!
# bonsai_leaf_square_root_loss

Topic: combinatorics   Node: 3b47d45be68e

Provenance: original. Related work: OP-3598, arXiv:2612.18870 Conjecture 6.9 in the formulation of Corollary 7.7. IN-2257. Experiment 67071. Uses the polynomial comparison of bonsai_upper_hooks_lose_rows and the depth shifts of bonsai_six_leaf_pell_loss. Bounded leaves with sublinear first discrepancy.

For every natural N there exist n>N and k>N with 2k<n and n<k²<700n, and two inclusive rooted ancestor orders A,B on Fin n with exactly 66 leaves each. Every raw hook polynomial above n−k through n agrees, yet the coefficient at exponent k in the difference of the raw rows A minus B at n−k equals 3. The rational hook moments at all orders from n−k through n inclusive agree.
-/

namespace BonsaiQuadratic
open BonsaiPell Finset
open scoped Classical
attribute [local instance] Forest.ft
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
variable {R : Type} [CommRing R] {t z : R} {i j k d : ℕ}

theorem ordinary (F : Forest) (t z : R) :
    Lead t 0 (E F t z) 1 := by
  have term (s : Finset F.V) (h : s ∈ (univ.erase univ : Finset (Finset F.V))) :
      ∃ b : R, mass F.A t z s = t*b := by
    have ne : s ≠ univ := (mem_erase.mp h).1
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ s,ne⟩)
    rw [card_univ] at lt
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 1 ≤ Fintype.card F.V - s.card by omega)
    exact ⟨t^i * z^missed F.A s,by rw [mass,hi,pow_add,pow_one,mul_assoc]⟩
  choose! b hb using term
  have hu : mass F.A t z univ = 1 := by
    have eq : misses F.A univ = ∅ := by
      ext x
      simp only [misses,hits,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
      exact fun h => h x trivial (F.refl x)
    simp [mass,missed,eq]
  refine ⟨∑ s ∈ (univ.erase univ : Finset (Finset F.V)), b s,?_⟩
  rw [pow_zero,one_mul,E,← add_sum_erase _ _ (mem_univ univ),hu,
    sum_congr rfl hb,← mul_sum]


lemma leadPlus {P Q a b : R} (h : Lead t k P a) (g : Lead t k Q b) :
    Lead t k (P+Q) (a+b) := by
  obtain ⟨v,x⟩ := h
  obtain ⟨w,y⟩ := g
  exact ⟨v+w,by rw [x,y]; ring⟩
lemma leadMinus {P Q a : R} (h : Lead t k (P-Q) a) : Lead t k (Q-P) (-a) := by
  obtain ⟨v,x⟩ := h
  exact ⟨-v,by rw [←neg_sub P Q,x]; ring⟩
lemma leadTrunc {P a : R} (h : Lead t k P a) (e : i < k) : Lead t i P 0 := by
  obtain ⟨v,x⟩ := h
  refine ⟨t^(k-i-1)*(a+t*v),?_⟩
  rw [x,zero_add,←mul_assoc,←pow_succ,←mul_assoc,←pow_add,show i+1+(k-i-1)=k by omega]

def Matches (t z : R) (k : ℕ) (A B : Forest) (a : R) := Lead t k (E A t z-E B t z) a
lemma Matches.sum {A B F G : Forest} {a b : R}
    (h : Matches t z k A B a) (g : Matches t z k F G b) :
    Matches t z k (plus A F) (plus B G) (a+b) := by
  unfold Matches at *
  rw [E_add,E_add,show E A t z*E F t z-E B t z*E G t z =
    (E A t z-E B t z)*E F t z+(E F t z-E G t z)*E B t z by ring]
  simpa only [mul_one] using leadPlus (lead_fst h (ordinary F t z)) (lead_fst g (ordinary B t z))
lemma Matches.reverse {A B : Forest} {a : R} (h : Matches t z k A B a) :
    Matches t z k B A (-a) := leadMinus h
lemma Matches.before {A B : Forest} {a : R}
    (h : Matches t z k A B a) (e : i < k) : Matches t z i A B 0 := leadTrunc h e
lemma same (A : Forest) : Matches t z k A A 0 := ⟨0,by ring⟩
def copies : ℕ → Forest → Forest
  | 0,_ => nilF
  | j+1,A => plus A (copies j A)
lemma szCopies (j : ℕ) (A : Forest) : sz (copies j A) = j*sz A := by
  induction j with
  | zero => rw [copies,sz_nil,zero_mul]
  | succ j h => rw [copies,sz_plus,h,Nat.succ_mul,add_comm]
lemma tipsCopies (j : ℕ) (A : Forest) : tips (copies j A) = j*tips A := by
  induction j with
  | zero => rw [copies,zero_mul]; exact tipLeaves 0
  | succ j h => rw [copies,tipPlus,h,Nat.succ_mul,add_comm]
lemma Matches.repeatN {A B : Forest} {a : R} (h : Matches t z k A B a) (j : ℕ) :
    Matches t z k (copies j A) (copies j B) ((j:R)*a) := by
  induction j with
  | zero => rw [copies,copies,Nat.cast_zero,zero_mul]; exact same _
  | succ j ih =>
    rw [copies,copies,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact h.sum ih

def path (d : ℕ) := broom (d-1) 0
lemma pathSize (p : 0<d) : sz (path d)=d := by rw [path,sz_broom]; omega
lemma pathTip (d : ℕ) : tips (path d)=1 := tipPath _
lemma pathStep (p : 0<d) (t z : R) :
    E (path (d+1)) t z = (1+t)*E (path d) t z + t^(d+1)*(z-1)*z^d := by
  have e := step (d-1) t z
  rw [show d-1+2=d+1 by omega,Nat.sub_add_cancel p] at e
  simpa only [path,Nat.add_sub_cancel] using e
def short (d : ℕ) := plus (path d) (path d)
def long (d : ℕ) := plus (path (d-1)) (path (d+1))
lemma stepMatch (p : 2≤d) (t z : R) :
    Matches t z d (short d) (long d) ((z-1)*z^(d-1)) := by
  have e := pathStep (show 0<d-1 by omega) t z
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at e
  unfold Matches short long
  have h : E (path d) t z * E (path d) t z -
      E (path (d-1)) t z * E (path (d+1)) t z =
      (t^d*((z-1)*z^(d-1))) * (E (path d) t z-t*z*E (path (d-1)) t z) := by
    rw [pathStep (show 0<d by omega),e,pow_succ,
      show z^d=z^(d-1)*z by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]]
    ring
  rw [E_add,E_add,h]
  have b : Lead t 0 (E (path d) t z-t*z*E (path (d-1)) t z) 1 := by
    obtain ⟨u,w⟩ := ordinary (path d) t z
    exact ⟨u-z*E (path (d-1)) t z,by rw [w]; ring⟩
  have f : Lead t d (t^d*((z-1)*z^(d-1))) ((z-1)*z^(d-1)) := ⟨0,by ring⟩
  simpa only [mul_one] using lead_fst f b

def wide (l n : ℕ) := pad (n-l) (leaves l)
lemma wideTips (e : 0<j) (i : ℕ) : tips (wide j i) = j := by
  rw [wide,padTips _ _ (by rw [sz_leaves]; omega),tipLeaves]
lemma wideSize (e : j ≤ i) : sz (wide j i)=i := by rw [wide,padSize,sz_leaves]; omega
lemma wideJet (e : 0<j) (g : j ≤ i) (t z : R) :
    Jet t (E (wide j i) t z) (((i-j:ℕ):R)+j*z) := by
  suffices ∀ d : ℕ, Jet t (E (pad d (leaves j)) t z) ((d:R)+j*z) from this _
  intro d
  induction d with
  | zero => simpa [pad] using jet_leaves t z j
  | succ d ih =>
    rw [pad,show ((d+1:ℕ):R)+j*z = 1+(d+j*z) by push_cast; ring]
    exact jet_cap (by rw [padSize,sz_leaves]; omega) ih
lemma wideLead (e : 0<j) (g : j ≤ i) (t z : R) :
    Matches t z 1 (wide j i) (path i) (((j:R)-1)*(z-1)) := by
  obtain ⟨u,h⟩ := wideJet e g t z
  obtain ⟨v,w⟩ := jet_chain t z (i-1)
  refine ⟨u-v,?_⟩
  rw [path,h,w,Nat.cast_sub g,Nat.cast_sub (by omega)]
  push_cast
  ring

def duo (A B : Forest) := cap (plus A B)
lemma duoSize (A B : Forest) : sz (duo A B) = sz A+sz B+1 := by rw [duo,sz_cap,sz_plus]
lemma duoTips {A : Forest} (B : Forest) (h : 0<sz A) : tips (duo A B) = tips A+tips B := by
  rw [duo,tipCap _ (by rw [sz_plus]; omega),tipPlus]
def upA (a : ℕ) :=
  plus (duo (path 5) (path (a-7))) (duo (wide 4 5) (path (a-7+1)))
def upB (a : ℕ) :=
  plus (duo (wide 4 5) (path (a-7))) (duo (path 5) (path (a-7+1)))
def mixA (i : ℕ) :=
  plus (duo (wide 3 i) (path i)) (duo (wide 3 i) (path i))
def mixB (i : ℕ) :=
  plus (duo (wide 3 i) (wide 3 i)) (duo (path i) (path i))

lemma upLead (p : 10 ≤ k) (t z : R) :
    Matches t z k (upA k) (upB k) (3*(z-1)^2*z^(k-2)) := by
  let L := path (k-7)
  have x : 0<k-7 := by omega
  have h : E (upA k) t z - E (upB k) t z =
      t^(k-1)*((z-1)*z^(k-2)) * (E (wide 4 5) t z-E (path 5) t z) *
        ((1+t)*(E (path (k-7+1)) t z-t*z*E L t z)) := by
    unfold L
    simp only [upA,upB,duo,E_add,E_cap,sz_plus,wideSize (by decide : 4≤5),
      pathSize (by decide : 0<5),pathSize x,pathSize (Nat.succ_pos (k-7)),
      mul_pow]
    rw [show 5+(k-7)=k-2 by omega,show 5+(k-7+1)=k-1 by omega,
      show t^(k-1)=t^(k-2)*t by rw [←pow_succ,show k-2+1=k-1 by omega],
      show z^(k-1)=z^(k-2)*z by rw [←pow_succ,show k-2+1=k-1 by omega]]
    ring
  have v : Lead t (k-1) (t^(k-1)*((z-1)*z^(k-2))) ((z-1)*z^(k-2)) := ⟨0,by ring⟩
  have u : Lead t 0 (1+t) 1 := ⟨1,by ring⟩
  have w := wideLead (by decide : 0<4) (by decide : 4≤5) t z
  have b : Lead t 0 (E (path (k-7+1)) t z-t*z*E L t z) 1 := by
    obtain ⟨s,x⟩ := ordinary (path (k-7+1)) t z
    exact ⟨s-z*E L t z,by rw [x]; ring⟩
  have g := lead_fst (lead_mul v w) (lead_fst u b)
  rw [Nat.sub_add_cancel (by omega : 1≤k)] at g
  unfold Matches
  rw [h]
  convert g using 1
  push_cast; ring

lemma mixLead (p : 3 ≤ i) (t z : R) :
    Matches t z (2*i+3) (mixA i) (mixB i) (-4*(z-1)^3*z^(2*i)) := by
  have h : E (mixA i) t z - E (mixB i) t z =
      t^(2*i+1)*(-(z-1)*z^(2*i)) *
        ((E (wide 3 i) t z-E (path i) t z)*(E (wide 3 i) t z-E (path i) t z)) * (1+t) := by
    simp only [mixA,mixB,duo,E_add,E_cap,sz_plus,wideSize p,pathSize (show 0< i by omega),
      ←two_mul,mul_pow]
    rw [pow_succ t (2*i)]
    ring
  have v : Lead t (2*i+1) (t^(2*i+1)*(-(z-1)*z^(2*i))) (-(z-1)*z^(2*i)) := ⟨0,by ring⟩
  have u : Lead t 0 (1+t) 1 := ⟨1,by ring⟩
  have w := wideLead (by decide) p t z
  have g := lead_fst (lead_mul v (lead_mul w w)) u
  unfold Matches
  rw [h]
  convert g using 1
  push_cast; ring

def sideA (a i : ℕ) := plus (copies 6 (short a)) (plus (upA a) (mixA i))
def sideB (a i : ℕ) := plus (copies 6 (long a)) (plus (upB a) (mixB i))
def mid (a : ℕ) (z : R) :=
  6*((z-1)*z^(a-1)) + (3*(z-1)^2*z^(a-2) + -4*(z-1)^3*z^(a-3))

lemma sideLead (p : 10 ≤ k) (e : k=2*i+3) (t z : R) :
    Matches t z k (sideA k i) (sideB k i) (mid k z) := by
  have u := mixLead (show 3 ≤ i by omega) t z
  rw [←e] at u
  have f := ((stepMatch (show 2≤k by omega) t z).repeatN 6).sum ((upLead p t z).sum u)
  simpa only [sideA,sideB,mid,show k-3=2*i by omega,Nat.cast_ofNat] using f

lemma sideSizes (p : 10 ≤ k) (e : k=2*i+3) :
    sz (sideA k i)=16*k-5 ∧ sz (sideB k i)=16*k-5 := by
  simp only [sideA,sideB,sz_plus,szCopies,short,long,upA,upB,mixA,mixB,duoSize,
    pathSize (show 0< i by omega),pathSize (show 0<k by omega),pathSize (show 0<k-1 by omega),
    pathSize (Nat.succ_pos k),pathSize (by decide : 0<5),pathSize (show 0<k-7 by omega),
    pathSize (Nat.succ_pos (k-7)),wideSize (by decide : 4≤5),wideSize (show 3≤ i by omega)]
  omega
lemma sideTips (p : 10 ≤ k) (e : k=2*i+3) :
    tips (sideA k i)=27 ∧ tips (sideB k i)=27 := by
  have g : 0<sz (path i) := by rw [pathSize (by omega)]; omega
  have b : 0<sz (path 5) := by rw [pathSize (by decide)]; decide
  have u : 0<sz (wide 3 i) := by rw [wideSize (by omega)]; omega
  have v : 0<sz (wide 4 5) := by rw [wideSize (by decide)]; decide
  simp only [sideA,sideB,short,long,upA,upB,mixA,mixB,tipPlus,tipsCopies,duoTips _ b,
    duoTips _ g,duoTips _ u,duoTips _ v,pathTip,wideTips (by decide : 0<3),
    wideTips (by decide : 0<4)]
  decide


def P (j : ℕ) (t : R) := (1+t)^j
def G : ℕ → R → R
  | 0,_ => 0
  | j+1,t => P (j+1) t + t*G j t

lemma pLead (j : ℕ) : Lead t 0 (P j t) 1 := by
  induction j with
  | zero => exact ⟨0,by simp [P]⟩
  | succ j ih =>
    have u : Lead t 0 (1+t) 1 := ⟨1,by ring⟩
    rw [P,pow_succ]
    simpa only [P,one_mul] using lead_fst ih u
lemma gLead (p : 0<j) : Lead t 0 (G j t) 1 := by
  cases j with
  | zero => omega
  | succ j =>
    obtain ⟨h,e⟩ := pLead (t:=t) (j+1)
    exact ⟨h+G j t,by rw [G,e]; ring⟩

lemma unfoldPad (a : Forest) (l : k+1 ≤ sz a) (e : t^(k+1)=0) (z : R) (j : ℕ) :
    E (pad j a) t z = P j t * E a t z ∧
    W (pad j a) t z = G j t * E a t z + t^j*W a t z := by
  induction j with
  | zero => simp [P,pad,G]
  | succ j ih =>
    have r := zero_of e (show k+1 ≤ sz (pad j a) by rw [padSize]; omega)
    rw [pad,E_cap,W_cap _ _ _ r,mul_pow,r,zero_mul,mul_zero,add_zero,ih.1,ih.2,G]
    unfold P
    constructor <;> ring

lemma attach (a b : Forest) (l : k+1 ≤ sz b) (e : t^(k+1)=0) (z : R) (j : ℕ) :
    E (pad j (plus a b)) t z = P j t * (E a t z * E b t z) ∧
    W (pad j (plus a b)) t z =
      G j t * (E a t z * E b t z) + t^(j+sz a)*z^sz a*W b t z := by
  obtain ⟨u,v⟩ := unfoldPad (plus a b) (by rw [sz_plus]; omega) e z j
  rw [u,v,E_add,W_add,mul_pow,zero_of e l,zero_mul,zero_mul,zero_add,mul_pow,pow_add]
  exact ⟨rfl,by ring⟩

def tree (h : ℕ) (a b f : Forest) :=
  pad h (plus a (pad (h+5) (plus b (cap f))))
lemma readTree {h : ℕ} (s : Forest) (b f : Forest) (l : k+1 ≤ sz f)
    (empty : W f t z = 0) (e : t^(k+1)=0) :
    W (tree h s b f) t z =
      (G h t * P (h+5) t * (1+t)) * E (plus s (plus b f)) t z +
      t^(h+sz s)*z^sz s * (G (h+5) t * (1+t)) * E (plus b f) t z +
      t^(h+sz s+(h+5+sz b))*z^(sz s+sz b) * (1+t) * E f t z := by
  have n : k+1 ≤ sz (cap f) := by rw [sz_cap]; omega
  have w : k+1 ≤ sz (pad (h+5) (plus b (cap f))) := by rw [padSize,sz_plus]; omega
  obtain ⟨u,v⟩ := attach b _ n e z (h+5)
  rw [tree,(attach s _ w e z h).2,u,v,E_cap,W_cap _ _ _ (zero_of e l),empty,
    mul_pow,zero_of e l,zero_mul,mul_zero,mul_zero,add_zero]
  simp only [E_add,pow_add]
  ring

lemma shift {p r k : ℕ} {A B : Forest} {a u v : R}
    (h : Matches t z r A B a)
    (s : p+r=k) (l : Lead t 0 u 1) (e : t^(k+1)=0) :
    t^p*v*u*(E A t z-E B t z) = t^k*(v*a) := by
  subst k
  have f : Lead t p (t^p*v) v := ⟨0,by ring⟩
  simpa only [mul_one] using lead_eq (lead_mul (lead_fst f l) h) e

lemma collect {h s u j : ℕ} {S T B C F G' : Forest} {a b c : R}
    (e : t^(k+1)=0) (p : 0<h) (x : sz S=s) (y : sz T=s) (m : sz B=u) (n : sz C=u)
    (w : h+s+j=k) (g : h+s+(h+5+u)+1=k)
    (big : k+1 ≤ sz F) (large : k+1 ≤ sz G') (f : W F t z=0) (r : W G' t z=0)
    (l₁ : Matches t z k (plus S (plus B F)) (plus T (plus C G')) a)
    (l₂ : Matches t z j (plus B F) (plus C G') b) (l₃ : Matches t z 1 F G' c) :
    W (tree h S B F) t z - W (tree h T C G') t z = t^k*(a+z^s*b+z^(s+u)*c) := by
  have first : Lead t 0 (1+t) 1 := ⟨1,by ring⟩
  have h1 := shift (v:=1) l₁ (Nat.zero_add k)
    (u:=G h t*P (h+5) t*(1+t))
    (by simpa only [one_mul] using lead_fst (lead_fst (gLead p) (pLead (h+5))) first) e
  have h2 := shift (v:=z^s) l₂ w (u:=G (h+5) t*(1+t))
    (by simpa only [one_mul] using lead_fst (gLead (Nat.succ_pos (h+4))) first) e
  have h3 := shift (v:=z^(s+u)) l₃ g first e
  rw [readTree _ _ _ big f e,readTree _ _ _ large r e,x,y,m,n]
  linear_combination h1+h2+h3

def packing (a b p : Forest) (r : ℕ) := plus (plus a b) (plus p (path r))
def left (i a k r : ℕ) := packing (sideB a i) (leaves 4) (copies 3 (short k)) r
def right (i a k r : ℕ) := packing (sideA a i) (path 4) (copies 3 (long k)) r

lemma count {a r : ℕ} (v : 10 ≤ a) (w : a=2*i+3) (x : 2≤k) (y : k+1 ≤ r) :
    sz (left i a k r) = (16*a-5)+4+6*k+r ∧
    sz (right i a k r) = (16*a-5)+4+6*k+r ∧
    tips (left i a k r)=38 ∧ tips (right i a k r)=35 := by
  obtain ⟨l,n⟩ := sideSizes v w
  obtain ⟨s,t⟩ := sideTips v w
  simp only [left,right,packing,sz_plus,l,n,sz_leaves,szCopies,short,long,
    pathSize (show 0<k by omega),pathSize (show 0<k-1 by omega),pathSize (Nat.succ_pos k),
    pathSize (show 0<r by omega),pathSize (by decide : 0<4),
    tipPlus,s,t,tipLeaves,tipsCopies,pathTip]
  refine ⟨by omega,by omega,by decide,by decide⟩

lemma packW {p : Forest} (a b : Forest) {r : ℕ} (x : k+1 ≤ sz p) (y : k+1 ≤ r)
    (e : t^(k+1)=0) (z : R) : W (packing a b p r) t z = 0 := by
  rw [packing,W_add,W_add p,sz_plus p,pathSize (show 0<r by omega),
    show (t*z)^(sz p+r)=0 by rw [mul_pow,zero_of e (by omega : k+1 ≤ sz p+r),zero_mul],
    show (t*z)^r=0 by rw [mul_pow,zero_of e y,zero_mul],
    show (t*z)^sz p=0 by rw [mul_pow,zero_of e x,zero_mul]]
  ring

lemma middleWitness {A B U V F G : Forest} {u : R}
    (a : Matches t z k A B u) (b : Matches t z k F G 0) :
    Matches t z k (plus U (packing B V F j)) (plus V (packing A U G j)) (-u) := by
  have h := ((same (plus U V)).sum (a.reverse.sum (b.sum (same (path j)))))
  unfold Matches at *
  simp only [packing,E_add,add_zero,zero_add] at h ⊢
  convert h using 1
  ring
lemma topWitness (A B U V : Forest) {F G : Forest} {u : R} (a : Matches t z k F G u) :
    Matches t z k (plus A (plus U (packing B V F j))) (plus B (plus V (packing A U G j))) u := by
  have h := (same (plus (plus A B) (plus U V))).sum (a.sum (same (path j)))
  unfold Matches at *
  simp only [packing,E_add,add_zero,zero_add] at h ⊢
  convert h using 1
  ring

def packet (k a s : ℕ) (z : R) :=
  (3*((z-1)*z^(k-1)) + z^s*(-mid a z)) + z^(s+4)*(3*(z-1))

lemma compare {h a r : ℕ} (p : 513 ≤ h) (w : a=h+10) (v : a=2*i+3)
    (u : k=h+(16*a-5)+a) (y : k+1 ≤ r) (e : t^(k+1)=0) (z : R) :
    W (tree h (sideA a i) (path 4) (left i a k r)) t z -
    W (tree h (sideB a i) (leaves 4) (right i a k r)) t z =
      t^k * packet k a (16*a-5) z := by
  have va : 10≤a := by omega
  have vk : 2≤k := by omega
  obtain ⟨l,n⟩ := sideSizes va v
  obtain ⟨s,q,_⟩ := count va v vk y
  have t₁ := (stepMatch vk t z).repeatN 3
  have t₂ := sideLead va v t z
  have t₃ : Matches t z 1 (leaves 4) (path 4) (3*(z-1)) := by
    have b := wideLead (by decide : 0<4) le_rfl t z
    norm_num [wide,pad] at b
    exact b
  norm_num only [Nat.cast_ofNat] at t₁
  refine collect e (by omega) l n (pathSize (by decide : 0<4)) (sz_leaves 4)
    u.symm (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_
  · apply packW _ _ _ y e
    rw [szCopies,short,sz_plus,pathSize (by omega)]
    omega
  · apply packW _ _ _ y e
    rw [szCopies,long,sz_plus,pathSize (by omega),pathSize (by omega)]
    omega
  · exact topWitness _ _ _ _ t₁
  · exact middleWitness t₂ (t₁.before (by omega))
  · have z' := ((t₂.reverse.before (show 1<a by omega)).sum t₃).sum
      ((t₁.before (show 1<k by omega)).sum (same (path r)))
    simpa only [left,right,packing,zero_add,add_zero] using z'

lemma stats {h a r : ℕ} (p : 513 ≤ h) (w : a=h+10) (v : a=2*i+3)
    (u : k=h+(16*a-5)+a) (y : k+1 ≤ r) :
    let T := tree h (sideA a i) (path 4) (left i a k r)
    let Z := tree h (sideB a i) (leaves 4) (right i a k r)
    sz T = (16*a-5)+4+6*k+r+k ∧ sz Z = (16*a-5)+4+6*k+r+k ∧
      tips T=66 ∧ tips Z=66 := by
  have va : 10≤a := by omega
  have vk : 2≤k := by omega
  obtain ⟨l,n⟩ := sideSizes va v
  obtain ⟨s,q,f,g⟩ := count va v vk y
  obtain ⟨m,b⟩ := sideTips va v
  have cp (d : ℕ) (a b : Forest) (v : 0<sz b) :
      tips (pad d (plus a b)) = tips a + tips b := by
    rw [padTips _ _ (by rw [sz_plus]; omega),tipPlus]
  have tt (a b c : Forest) (z : 0<sz c) :
      tips (tree h a b c) = tips a + (tips b + tips c) := by
    rw [tree,cp _ _ _ (by rw [padSize]; omega),cp _ _ _ (by rw [sz_cap]; omega),tipCap c z]
  dsimp only
  rw [tt _ _ _ (by omega),tt _ _ _ (by omega),m,b,f,g,pathTip,tipLeaves]
  simp only [tree,padSize,sz_plus,sz_cap,l,n,pathSize (by decide : 0<4),sz_leaves,s,q]
  refine ⟨by omega,by omega,by decide,by decide⟩
open Polynomial in
theorem diff {n m : ℕ} (k a s : ℕ) (A B : Fin n → Fin n → Prop)
    (hm : m ≤ n) (hk : n-m ≤ k)
    (h : ∀ (R : Type) [CommRing R] (t z : R), t^(k+1)=0 →
      score A t z - score B t z = t^(k)*packet k a s z) :
    layer A m - layer B m = if k = n-m then packet k a s X else 0 := by
  let P := Polynomial (Polynomial ℤ)
  let I : Ideal P := Ideal.span {(X:P)^(k+1)}
  let f := Ideal.Quotient.mk I
  have hx : (f X)^(k+1)=0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hz : f (score A (X:P) (C X) - score B (X:P) (C X) - C (packet k a s X)*X^(k)) = 0 := by
    have hc (a : ℕ) : f (a:Polynomial (Polynomial ℤ)) = (a:P ⧸ I) := map_natCast f a
    rw [map_sub,sub_eq_zero,map_sub,map_mul]
    refine Eq.trans ?_ (mul_comm (f ((X:P)^(k))) (f (C (packet k a s X))))
    have g : C (packet k a s (X:Polynomial ℤ)) = packet k a s (C X : P) := by
      simp only [packet,mid,map_mul,map_ofNat,map_neg,map_sub,map_add,map_one,map_pow]
    rw [g]
    simpa only [score,mass,packet,mid,map_add,map_neg,map_sub,map_one,map_sum,map_mul,map_pow,map_ofNat,hc]
      using h (P ⧸ I) (f X) (f (C X)) hx
  have hd : (X:P)^(k+1) ∣
      score A (X:P) (C X) - score B (X:P) (C X) - C (packet k a s X)*X^(k) :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hc := Polynomial.X_pow_dvd_iff.mp hd (Fintype.card (Fin n) - m) (by rw [Fintype.card_fin]; omega)
  have hmn : m ≤ Fintype.card (Fin n) := by simpa using hm
  rw [coeff_sub,coeff_sub,extract A _ hmn,extract B _ hmn,coeff_C_mul_X_pow,
    Fintype.card_fin,sub_eq_zero] at hc
  simpa [eq_comm] using hc

open Polynomial
lemma expansion {h a s : ℕ} (p : 513 ≤ h) (w : a=h+10) (e : k=h+s+a) :
    packet k a s (X:Polynomial ℤ) =
      C 3 * X^k - C 3 * X^(k-1) - C 5 * X^(s+a) +
      C 9 * X^(s+a-2) - C 4 * X^(s+a-3) + C 3 * X^(s+5) - C 3 * X^(s+4) := by
  simp only [packet,mid,map_ofNat]
  rw [show X^k=(X:Polynomial ℤ)^(k-1)*X by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ k)],
    show s+a-2=s+(a-2) by omega,show s+a-3=s+(a-3) by omega,
    show s+5=s+4+1 by omega,pow_succ X (s+4),
    pow_add X s a,pow_add X s (a-2),pow_add X s (a-3),
    show (X:Polynomial ℤ)^a=X^(a-3)*X^3 by rw [←pow_add,Nat.sub_add_cancel (by omega : 3≤a)],
    show (X:Polynomial ℤ)^(a-1)=X^(a-3)*X^2 by rw [←pow_add,show a-3+2=a-1 by omega],
    show (X:Polynomial ℤ)^(a-2)=X^(a-3)*X by rw [←pow_succ,show a-3+1=a-2 by omega]]
  ring

lemma exposed {h a s : ℕ} (p : 513 ≤ h) (w : a=h+10) (e : k=h+s+a) :
    (packet k a s (X:Polynomial ℤ)).coeff k = 3 := by
  rw [expansion p w e]
  simp only [coeff_sub,coeff_add,coeff_C_mul_X_pow]
  split_ifs <;> omega

lemma rational (v : ℚ) (p : 0<v) (m : ℚ) (e : 2*m=v*(v+3)) :
    3/m - 3/(m+1) - 5/(m+v) + 9/(m+v+2) - 4/(m+v+3) +
      3/(m+2*v+5) - 3/(m+2*v+6) = 0 := by
  rw [show m=v*(v+3)/2 by linarith]
  field_simp
  ring

lemma vanish {m n h a s : ℕ} (p : 513 ≤ h) (w : a=h+10) (e : k=h+s+a)
    (mn : n=m+k) (c : 2*m=h*(h+3)) : integrate n (packet k a s X) = 0 := by
  rw [expansion p w e,sub_int,add_int,sub_int,add_int,sub_int,sub_int,
    mon_int (by omega),mon_int (by omega),mon_int (by omega),mon_int (by omega),
    mon_int (by omega),mon_int (by omega),mon_int (by omega),
    show n-k=m by omega,show n-(k-1)=m+1 by omega,show n-(s+a)=m+h by omega,
    show n-(s+a-2)=m+h+2 by omega,show n-(s+a-3)=m+h+3 by omega,
    show n-(s+5)=m+2*h+5 by omega,show n-(s+4)=m+2*h+6 by omega]
  push_cast
  exact rational _ (by exact_mod_cast (show 0<h by omega)) _ (by exact_mod_cast c)

lemma build {n m h a r : ℕ} (hp : 513 ≤ h) (w : a=h+10) (v : a=2*i+3)
    (u : k=h+(16*a-5)+a) (y : k+1 ≤ r) (dm : m=(16*a-5)+4+6*k+r)
    (mn : n=m+k) (c : 2*m=h*(h+3)) :
    ∃ A B : Fin n → Fin n → Prop,
      is_bonsai_ancestor_order A ∧ is_bonsai_ancestor_order B ∧
      {x | ∀ y, A x y → x=y}.ncard=66 ∧ {x | ∀ y, B x y → x=y}.ncard=66 ∧
      (∀ j : ℕ, n-k < j → j ≤ n → bonsai_hook_row A j = bonsai_hook_row B j) ∧
      (bonsai_hook_row A (n-k) - bonsai_hook_row B (n-k)).coeff k = 3 ∧
      (∀ j : ℕ, n-k ≤ j → j ≤ n → bonsai_hook_moment A j = bonsai_hook_moment B j) := by
  let T := tree h (sideA a i) (path 4) (left i a k r)
  let Z := tree h (sideB a i) (leaves 4) (right i a k r)
  obtain ⟨ht,hu,lt,lu⟩ := stats hp w v u y
  have st : sz T = n := ht.trans (by omega)
  have su : sz Z = n := hu.trans (by omega)
  letI : Fintype T.V := T.ft
  letI : Fintype Z.V := Z.ft
  let e : Fin n ≃ T.V := (Fintype.equivFinOfCardEq st).symm
  let f : Fin n ≃ Z.V := (Fintype.equivFinOfCardEq su).symm
  let A := liftA T e
  let B := liftA Z f
  have rel (R : Type) [CommRing R] (t z : R) (x : t^(k+1)=0) :
      score A t z - score B t z = t^k*packet k a (16*a-5) z := by
    unfold A B
    rw [lift_score,lift_score]
    exact BonsaiQuadratic.compare hp w v u y x z
  refine ⟨A,B,padOrder h _ e (by omega),padOrder h _ f (by omega),
    (tipLift _ e).trans lt,(tipLift _ f).trans lu,?_,?_,?_⟩
  · intro j hi hj
    have q := diff k _ _ A B hj (by omega) rel
    rw [if_neg (by omega),sub_eq_zero] at q
    rw [row_eq,row_eq B,q]
  · have q := diff (m:=n-k) k _ _ A B (by omega) (by omega) rel
    rw [if_pos (by omega)] at q
    rw [row_eq,row_eq B,q]
    exact exposed hp w u
  intro j hi hj
  have q := diff k _ _ A B hj (by omega) rel
  apply sub_eq_zero.mp
  rw [← read_layer,← read_layer B]
  change integrate n (layer A j) - integrate n (layer B j) = 0
  rw [← sub_int,q]
  split_ifs
  · exact vanish hp w u mn c
  simp [integrate]
end
end BonsaiQuadratic

theorem bonsai_leaf_square_root_loss (N : ℕ) :
    ∃ n k : ℕ, N < n ∧ N < k ∧ 2*k < n ∧ n < k^2 ∧ k^2 < 700*n ∧
    ∃ A B : Fin n → Fin n → Prop,
      is_bonsai_ancestor_order A ∧ is_bonsai_ancestor_order B ∧
      {x | ∀ y, A x y → x=y}.ncard=66 ∧ {x | ∀ y, B x y → x=y}.ncard=66 ∧
      (∀ j : ℕ, n-k < j → j ≤ n → bonsai_hook_row A j = bonsai_hook_row B j) ∧
      (bonsai_hook_row A (n-k) - bonsai_hook_row B (n-k)).coeff k = 3 ∧
      (∀ j : ℕ, n-k ≤ j → j ≤ n → bonsai_hook_moment A j = bonsai_hook_moment B j) := by
  set_option maxRecDepth 8000 in
  obtain ⟨h,rh⟩ : ∃ h : ℕ, h=2*N+513 := ⟨_,rfl⟩
  let a := h+10
  let m := h*(N+258)
  let k := 18*h+165
  have p : 513 ≤ h := by omega
  have u : k=h+(16*a-5)+a := by unfold k a; omega
  have c : 2*m=h*(h+3) := by unfold m; rw [rh]; ring
  have t : (16*a-5)+4+6*k+(k+1) ≤ m := by
    have l : 16*a-5+4+6*k+(k+1) ≤ 200*h := by unfold a k; omega
    exact l.trans (by unfold m; nlinarith)
  refine ⟨m+k,k,by unfold k; omega,by unfold k; omega,by omega,?_,?_,?_⟩
  · unfold k; nlinarith [c]
  · unfold k; nlinarith [c]
  exact BonsaiQuadratic.build (i:=N+260) (r:=m-((16*a-5)+4+6*k)) p (show a=h+10 from rfl)
    (by unfold a; omega) u (by omega) (by omega) rfl c
