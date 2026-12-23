import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankRefreshTest
import AFTD.Kb.GameTheoryEconomics.CondorcetRankMixturePrice

/-!
# condorcet_rank_refresh_reduction

Topic: social_choice   Node: 555c7908bd9c

Provenance: helper lemma. OP-4157, IN-2606. The shifted response for the shared-rank approach to the election problem in https://hexagonmath.org/pdf/2611.00898v1. Uses the underfilled set in state/campaigns/condorcet_four_tools/rank_transmission.md.

In the five-gate shared-rank test it suffices to check just the fifth raw promotion rate on every sufficiently fine grid. A sufficient condition is that on all sufficiently fine grids the following deficit be at most .022. Take S to be the bins whose mass under the fifth maximum is at most 1/n. Subtract the probability that the shared rank and one fourth-stage output are both in S from the square of the uniform probability of S.
-/

open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
noncomputable section
namespace SharedPromotion

abbrev Table := ℕ → ℕ → ℝ
def u (n : ℕ) : ℝ := 1 / (n:ℝ)
def fresh (n i : ℕ) := ((i:ℝ)+1)*u n
def start (n : ℕ) : Table := fun _ => fresh n
def anchor : Table := fun x i => if x ≤ i then 1 else 0
def joint (F G : Table) : Table := fun x i => F x i * (G x i)^3
def four (G : Table) : Table := fun x i => (G x i)^4
def rooted (G : Table) : Table := fun x i => if x ≤ i then (G x i)^3 else 0
def prev (F : Table) (x k : ℕ) : ℝ := if k=0 then 0 else F x (k-1)
def mass (F : Table) (x i : ℕ) := F x i - prev F x i
def d (n : ℕ) (F : Table) (i : ℕ) := u n * ∑ x ∈ range n, mass F x i
def q (n : ℕ) (F : Table) (i : ℕ) := if i+1<n then u n / max (u n) (d n F i) else 0
def copy (n : ℕ) (F : Table) (x i : ℕ) := ∑ j ∈ range i, mass F x j * q n F j
def used (n : ℕ) (F : Table) (i : ℕ) := ∑ j ∈ range i, d n F j * q n F j
def price (n : ℕ) (F : Table) := used n F n
def win (n : ℕ) (F : Table) := ∑ j ∈ range n, d n F j * (1 - fresh n j)
def rate (n : ℕ) (F : Table) :=
  if 501/1000 < price n F then (price n F - 501/1000)/(price n F - win n F) else 0
def resp (n : ℕ) (F : Table) : Table := fun x i =>
  rate n F*fresh n i + (1-rate n F)*(copy n F x i +
    (1-copy n F x n)*(fresh n i-used n F i)/(1-price n F))

structure Law (n : ℕ) (F : Table) : Prop where
  pos : ∀ x < n, ∀ i < n, 0 ≤ mass F x i
  full : ∀ x < n, prev F x n = 1

structure Fair (n : ℕ) (F : Table) : Prop extends Law n F where
  unif : ∀ i < n, d n F i = u n

variable {n : ℕ} {F G : Table}

lemma upos (hn : 0 < n) : 0 < u n := by unfold u; positivity
lemma scale (hn : 0 < n) : (n:ℝ)*u n=1 := by
  unfold u
  have z : (n:ℝ) ≠ 0 := by positivity
  field_simp

@[simp] lemma prev0 (H : Table) (x) : prev H x 0=0 := by simp [prev]
@[simp] lemma next (H : Table) (x i) : prev H x (i+1)=H x i := by simp [prev]

lemma telesc (H : Table) (x k : ℕ) : ∑ i ∈ range k, mass H x i = prev H x k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih,mass,next]; ring

lemma marg (n : ℕ) (H : Table) (k : ℕ) :
    ∑ i ∈ range k, d n H i = u n * ∑ x ∈ range n, prev H x k := by
  unfold d
  rw [←mul_sum,sum_comm]
  simp_rw [telesc]

lemma avg (h : Fair n F) (k : ℕ) (hk : k ≤ n) :
    u n * (∑ x ∈ range n, prev F x k) = (k:ℝ)*u n := by
  rw [←marg]
  calc
    _ = ∑ _i ∈ range k, u n := sum_congr rfl fun i hi => h.unif i ((mem_range.mp hi).trans_le hk)
    _ = _ := by simp

lemma Law.bounds (h : Law n F) {x k : ℕ} (hx : x < n) (hk : k ≤ n) :
    0 ≤ prev F x k ∧ prev F x k ≤ 1 := by
  rw [←telesc]
  constructor
  · exact sum_nonneg (fun i hi => h.pos x hx i ((mem_range.mp hi).trans_le hk))
  refine (sum_le_sum_of_subset_of_nonneg (range_mono hk)
    (fun i hi _ => h.pos x hx i (mem_range.mp hi))).trans_eq ?_
  rw [telesc,h.full x hx]

lemma prev_joint (F G : Table) (x k : ℕ) :
    prev (joint F G) x k = prev F x k * (prev G x k)^3 := by
  cases k <;> simp [joint]

lemma joint_law (f : Law n F) (g : Law n G) : Law n (joint F G) := by
  constructor
  · intro x hx i hi
    have a := (f.bounds hx hi.le).1
    have b := (g.bounds hx hi.le).1
    have c : prev F x i ≤ F x i := sub_nonneg.mp (f.pos x hx i hi)
    have e : prev G x i ≤ G x i := sub_nonneg.mp (g.pos x hx i hi)
    rw [mass,prev_joint,joint]
    exact sub_nonneg.mpr (mul_le_mul c (pow_le_pow_left₀ b e 3) (by positivity) (a.trans c))
  · intro x hx
    rw [prev_joint,f.full x hx,g.full x hx]
    norm_num

lemma start_mass (n x i : ℕ) : mass (start n) x i = u n := by
  cases i <;> simp [mass,start,fresh] ; ring

lemma start_fair (hn : 0 < n) : Fair n (start n) := by
  refine ⟨⟨fun x _ i _ => (start_mass n x i).symm ▸ (upos hn).le, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [next]
    simpa [start,fresh] using scale hn
  · intro i _
    simp only [d,start_mass,sum_const,card_range,nsmul_eq_mul,scale hn,mul_one]

lemma anchor_mass (x i : ℕ) : mass anchor x i = if x=i then 1 else 0 := by
  unfold mass prev anchor
  split_ifs <;> first | omega | norm_num

lemma anchor_fair (hn : 0 < n) : Fair n anchor := by
  constructor
  · constructor
    · intro x _ i _
      rw [anchor_mass]
      split <;> norm_num
    · intro x hx
      simp [prev,hn.ne',anchor,show x ≤ n-1 by omega]
  · intro i hi
    simp [d,anchor_mass,hi]

lemma win_half (hn : 0 < n) (f : Fair n F) (g : Fair n G) : win n (joint F G) ≤ 1/2 := by
  let H := joint F G
  let M := fun k => ∑ i ∈ range k, d n H i
  have m (k : ℕ) (hk : k ≤ n) : M k ≤ (k:ℝ)*u n := by
    unfold M
    rw [marg,←avg f k hk]
    refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (upos hn).le
    intro x hx
    have a := f.bounds (mem_range.mp hx) hk
    have b := g.bounds (mem_range.mp hx) hk
    rw [prev_joint]
    exact mul_le_of_le_one_right a.1 (pow_le_one₀ b.1 b.2)
  have w (k : ℕ) : (∑ j ∈ range k, d n H j * (1 - fresh n j)) =
      (1-(k:ℝ)*u n)*M k + u n*(∑ j ∈ range k, M j) := by
    induction k with
    | zero => simp [M]
    | succ k ih =>
      have h : M (k+1)=M k+d n H k := sum_range_succ _ _
      rw [sum_range_succ,ih,h,sum_range_succ,Nat.cast_succ,fresh]
      ring
  have ar (k : ℕ) : (∑ j ∈ range k, (j:ℝ)*u n) = (k:ℝ)*((k:ℝ)-1)*u n/2 := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring
  unfold win
  rw [w n,scale hn,sub_self,zero_mul,zero_add]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun j hj => m j (mem_range.mp hj).le))
    (upos hn).le).trans ?_
  rw [ar,show (n:ℝ)*((n:ℝ)-1)*u n = ((n:ℝ)-1)*((n:ℝ)*u n) by ring,scale hn]
  linarith only [scale hn,upos hn]

lemma qbounds (hn : 0 < n) (F : Table) (i : ℕ) : 0 ≤ q n F i ∧ q n F i ≤ 1 := by
  have t := upos hn
  have p : 0 < max (u n) (d n F i) := lt_of_lt_of_le t (le_max_left _ _)
  unfold q
  split
  · exact ⟨div_nonneg t.le p.le,(div_le_one p).mpr (le_max_left _ _)⟩
  · norm_num

lemma clipped (hn : 0 < n) (F : Table) {i : ℕ} (hi : i+1 < n) :
    d n F i * q n F i = min (d n F i) (u n) := by
  rw [q,if_pos hi]
  rcases le_total (d n F i) (u n) with a|a
  · rw [min_eq_left a,max_eq_left a,div_self (upos hn).ne',mul_one]
  rw [min_eq_right a,max_eq_right a,mul_div_cancel₀ _ (lt_of_lt_of_le (upos hn) a).ne']

lemma cap (hn : 0 < n) (F : Table) (i : ℕ) : d n F i * q n F i ≤ u n := by
  by_cases hi : i+1 < n
  · rw [clipped hn F hi]
    exact min_le_right _ _
  rw [q,if_neg hi,mul_zero]
  exact (upos hn).le

lemma last (hn : 0 < n) (F : Table) : used n F (n-1) = price n F := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [price,used,sum_range_succ,q]

lemma spare (hn : 0 < n) (F : Table) : 0 < 1-price n F := by
  have h : used n F (n-1) ≤ ∑ _i ∈ range (n-1), u n :=
    sum_le_sum (fun i _ => cap hn F i)
  rw [last hn] at h
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hn,Nat.cast_one] at h
  linarith only [h,upos hn,scale hn]

lemma uniform_resp (hn : 0 < n) (law : Law n F) (w : win n F ≤ 1/2) :
    Fair n (resp n F) := by
  have t := upos hn
  have z := spare hn F
  have r : 0 ≤ rate n F ∧ rate n F ≤ 1 := by
    unfold rate
    split
    next h =>
      have g : 0 < price n F - win n F := by linarith
      exact ⟨div_nonneg (by linarith) g.le,(div_le_one g).mpr (by linarith)⟩
    · norm_num
  have c (x) (hx : x < n) : 0 ≤ 1-copy n F x n := by
    refine sub_nonneg.mpr ((sum_le_sum (s:=range n) (fun i hi =>
      mul_le_of_le_one_right (law.pos x hx i (mem_range.mp hi)) (qbounds hn F i).2)).trans_eq ?_)
    rw [telesc,law.full x hx]
  have inc (x i : ℕ) :
      mass (resp n F) x (i+1) = rate n F * u n +
        (1-rate n F)*(mass F x i*q n F i +
        (1-copy n F x n)*(u n-d n F i*q n F i)/(1-price n F)) := by
    rw [mass,next,resp,resp]
    unfold fresh used copy
    rw [Nat.cast_succ,sum_range_succ,sum_range_succ (fun j => d n F j * q n F j)]
    ring
  have avc (i) : u n * (∑ x ∈ range n, copy n F x i) = used n F i := by
    unfold copy used d
    rw [sum_comm,mul_sum]
    exact sum_congr rfl fun j _ => by rw [←sum_mul,mul_assoc]
  have avr (i) : u n * (∑ x ∈ range n, resp n F x i) = fresh n i := by
    simp only [resp,sum_add_distrib,←mul_sum,←sum_div,←sum_mul,sum_sub_distrib,
      sum_const,card_range,nsmul_eq_mul]
    have h : u n * (n:ℝ)=1 := by rw [mul_comm,scale hn]
    have eq : u n * ((n:ℝ) - ∑ x ∈ range n, copy n F x n)=1-price n F := by
      rw [mul_sub,h,avc,price]
    have b := avc i
    have e := z.ne'
    field_simp
    linear_combination (rate n F * fresh n i * (1-price n F)) * h +
      ((1-rate n F)*(1-price n F)) * b +
      ((1-rate n F)*(fresh n i-used n F i)) * eq
  constructor
  · constructor
    · intro x hx i hi
      cases i with
      | zero =>
        simp only [mass,prev0,sub_zero,resp,fresh,Nat.cast_zero,zero_add,one_mul]
        have a : copy n F x 0=0 := by simp [copy]
        have b : used n F 0=0 := by simp [used]
        rw [a,b,sub_zero,zero_add]
        exact add_nonneg (mul_nonneg r.1 t.le) (mul_nonneg (sub_nonneg.mpr r.2)
          (div_nonneg (mul_nonneg (c x hx) t.le) z.le))
      | succ i =>
        rw [inc]
        exact add_nonneg (mul_nonneg r.1 t.le) (mul_nonneg (sub_nonneg.mpr r.2)
          (add_nonneg (mul_nonneg (law.pos x hx i (by omega)) (qbounds hn F i).1)
            (div_nonneg (mul_nonneg (c x hx) (sub_nonneg.mpr (cap hn F i))) z.le)))
    · intro x _
      have h : fresh n (n-1)=1 := by
        simp [fresh,Nat.cast_sub hn,scale hn]
      have e : copy n F x (n-1)=copy n F x n := by
        obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        simp [copy,sum_range_succ,q]
      rw [prev,if_neg hn.ne',resp,h,e,last hn,mul_div_cancel_right₀ _ z.ne']
      ring
  · intro i _
    rw [d]
    simp only [mass,sum_sub_distrib,mul_sub,avr]
    cases i <;> simp [avr,fresh] ; ring

lemma joint_fair (hn : 0 < n) (f : Fair n F) (g : Fair n G) :
    Fair n (resp n (joint F G)) :=
  uniform_resp hn (joint_law f.toLaw g.toLaw) (win_half hn f g)

def part (F : Table) (x : ℕ) (S : Finset ℕ) := ∑ i ∈ S, mass F x i

lemma part_bounds (f : Law n F) {x k : ℕ} (hx : x < n) (hk : k ≤ n)
    {S : Finset ℕ} (hs : S ⊆ range k) :
    0 ≤ part F x S ∧ part F x S ≤ prev F x k := by
  unfold part
  rw [←telesc]
  exact ⟨sum_nonneg (fun i hi => f.pos x hx i ((mem_range.mp (hs hi)).trans_le hk)),
    sum_le_sum_of_subset_of_nonneg hs (fun i hi _ => f.pos x hx i ((mem_range.mp hi).trans_le hk))⟩

lemma step {a b c d e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ac : a ≤ c) (bd : b ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) :
    (a+e)*(b+f)^3-a*b^3 ≤ (c+e)*(d+f)^3-c*d^3 := by
  have h : (b+f)^3-b^3 ≤ (d+f)^3-d^3 := by
    linarith only [mul_le_mul_of_nonneg_right bd (sq_nonneg f),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb bd 2) hf]
  have a1 := mul_le_mul ac h
    (sub_nonneg.mpr (pow_le_pow_left₀ hb (le_add_of_nonneg_right hf) 3)) (ha.trans ac)
  have a2 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg hb hf) (add_le_add_left bd f) 3) he
  linarith only [a1,a2]

lemma joint_part (f : Law n F) (g : Law n G) {x : ℕ} (hx : x < n)
    {S : Finset ℕ} (hs : S ⊆ range n) :
    part F x S * (part G x S)^3 ≤ part (joint F G) x S := by
  let T := fun k => (range k).filter (· ∈ S)
  have aux (k : ℕ) (hk : k ≤ n) :
      part F x (T k) * (part G x (T k))^3 ≤ part (joint F G) x (T k) := by
    induction k with
    | zero => simp [part,T]
    | succ k ih =>
      have kl : k < n := hk
      specialize ih kl.le
      have a (H : Table) : part H x (T (k+1)) =
          part H x (T k)+(if k ∈ S then mass H x k else 0) := by
        simp only [T,part,sum_filter,sum_range_succ]
      rw [a,a,a]
      split
      next h =>
        have A := part_bounds f hx kl.le (filter_subset (· ∈ S) (range k))
        have B := part_bounds g hx kl.le (filter_subset (· ∈ S) (range k))
        have L := step A.1 B.1 A.2 B.2 (f.pos x hx k kl) (g.pos x hx k kl)
        rw [show prev F x k + mass F x k=F x k by unfold mass;ring,
            show prev G x k + mass G x k=G x k by unfold mass;ring] at L
        rw [show mass (joint F G) x k = F x k * G x k ^ 3 - prev F x k * prev G x k ^ 3 by rw [mass, prev_joint,joint]]
        unfold T at ih ⊢
        linarith only [L,ih]
      · simpa using ih
  have e : T n=S := by
    ext i
    simp only [T,mem_filter,and_iff_right_iff_imp]
    exact fun hi => hs hi
  simpa only [e] using aux n le_rfl

def spareBins (n : ℕ) (H : Table) :=
  (Finset.univ.filter (fun i : Fin n => d n H i ≤ u n)).map Fin.valEmbedding
def deficit (n : ℕ) (F G : Table) :=
  let S := spareBins n (joint F G)
  (∑ _i ∈ S, u n)^2 - ∑ x ∈ range n, u n * part F x S * part G x S

lemma top_loss (hn : 0 < n) (H : Table) :
    (∑ i ∈ range n, min (d n H i) (u n)) ≤ price n H + u n := by
  rw [←last hn]
  conv_lhs => arg 1; rw [←Nat.sub_add_cancel hn]
  rw [sum_range_succ]
  refine add_le_add (sum_le_sum ?_) (min_le_right _ _)
  exact fun i hi => (clipped hn H (i:=i) (by have := mem_range.mp hi;omega)).symm.le

lemma mix_price (hn : 0 < n) (f : Fair n F) (g : Fair n G) (c : ℝ)
    (l : (F=G ∧ 0 ≤ c) ∨ deficit n F G ≤ c) :
    527/1000-(2883/2500)*c-u n ≤ price n (joint F G) := by
  let H := joint F G
  let S := Finset.univ.filter (fun i : Fin n => d n H i ≤ u n)
  let T := S.map Fin.valEmbedding
  have ts : T ⊆ range n := by
    intro i hi
    obtain ⟨k,_,rfl⟩ := mem_map.mp hi
    exact mem_range.mpr k.isLt
  let A := fun (Y : Table) (x : Fin n) => part Y x T
  have unit : (∑ _x : Fin n, u n) = 1 := by simp [scale hn]
  have av : (∑ x : Fin n, u n * A F x) = ∑ _i ∈ S, u n := by
    rw [Fin.sum_univ_eq_sum_range (fun x => u n * part F x T),←mul_sum]
    unfold part
    rw [sum_comm,mul_sum]
    change (∑ i ∈ T, d n F i) = _
    rw [sum_map]
    exact sum_congr rfl fun i _ => f.unif _ i.isLt
  have al : (∑ x : Fin n, u n*A F x*(A G x)^3) ≤ ∑ i ∈ S, d n H i := by
    calc
      _ ≤ ∑ x : Fin n, u n * part H x T := by
        refine sum_le_sum (fun x _ => ?_)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (joint_part f.toLaw g.toLaw x.isLt ts) (upos hn).le
      _ = _ := by
        rw [Fin.sum_univ_eq_sum_range (fun x => u n * part H x T),←mul_sum]
        unfold part
        rw [sum_comm,mul_sum]
        exact sum_map S Fin.valEmbedding (d n H)
  have a := condorcet_rank_mixture_price (fun _ : Fin n => u n) (fun _ : Fin n => u n)
    (fun i => d n H i) (A F) (A G) c (fun _ => (upos hn).le) unit unit
    (fun x => (part_bounds f.toLaw x.isLt le_rfl ts).1)
    (fun x => (part_bounds g.toLaw x.isLt le_rfl ts).1) av al
  have m : 527/1000-(2883/2500)*c ≤ ∑ i : Fin n, min (d n H i) (u n) := by
    apply a
    rcases l with ⟨e,b⟩|l
    · exact Or.inl ⟨congrArg A e,b⟩
    right
    change (∑ _i ∈ S, u n)^2 ≤ (∑ x : Fin n, u n * A F x * A G x) + c
    rw [Fin.sum_univ_eq_sum_range (fun x => u n * part F x T * part G x T)]
    change (∑ _i ∈ S.map Fin.valEmbedding, u n)^2 -
      (∑ x ∈ range n, u n*part F x T*part G x T) ≤ c at l
    rw [sum_map] at l
    linarith only [l]
  rw [Fin.sum_univ_eq_sum_range (fun i => min (d n H i) (u n))] at m
  exact sub_le_iff_le_add.mpr (m.trans (top_loss hn H))

lemma four_joint (G : Table) : four G = joint G G := by
  funext x i
  unfold four joint
  ring

lemma root_joint (G : Table) : rooted G = joint anchor G := by
  funext x i
  simp [rooted,joint,anchor,ite_mul]

lemma first_zero (hn : 0 < n) : deficit n anchor (start n) = 0 := by
  let T := spareBins n (joint anchor (start n))
  have ts : T ⊆ range n := by
    intro i hi
    obtain ⟨k,_,rfl⟩ := mem_map.mp hi
    exact mem_range.mpr k.isLt
  have z (x) : part (start n) x T = ∑ _i ∈ T, u n := by simp [part,start_mass]
  have a : (∑ x ∈ range n, u n * part anchor x T) = ∑ _i ∈ T, u n := by
    unfold part
    rw [←mul_sum,sum_comm,mul_sum]
    exact sum_congr rfl fun i hi => (anchor_fair hn).unif _ (mem_range.mp (ts hi))
  change (∑ _i ∈ T, u n)^2 - (∑ x ∈ range n, u n * part anchor x T * part (start n) x T)=0
  simp_rw [z]
  rw [←sum_mul,a,pow_two,sub_self]

def layer (n : ℕ) : ℕ → Table
  | 0 => resp n (rooted (start n))
  | k+1 => resp n (four (layer n k))

lemma layer_fair (hn : 0 < n) (k : ℕ) : Fair n (layer n k) := by
  induction k with
  | zero =>
    rw [layer,root_joint]
    exact joint_fair hn (anchor_fair hn) (start_fair hn)
  | succ k ih =>
    rw [layer,four_joint]
    exact joint_fair hn ih ih

lemma early (hn : 0 < n) :
    527/1000-u n ≤ price n (rooted (start n)) ∧
      ∀ k, 527/1000-u n ≤ price n (four (layer n k)) := by
  constructor
  · rw [root_joint]
    simpa only [mul_zero,sub_zero] using mix_price hn (anchor_fair hn) (start_fair hn)
      0 (Or.inr (first_zero hn).le)
  · intro k
    rw [four_joint]
    simpa only [mul_zero,sub_zero] using mix_price hn (layer_fair hn k) (layer_fair hn k)
      0 (Or.inl ⟨rfl,le_rfl⟩)

lemma small (hn : 2000 ≤ n) : u n ≤ 1/2000 := by
  have h : (2000:ℝ) ≤ n := by exact_mod_cast hn
  exact one_div_le_one_div_of_le (by norm_num) h

def finalLoss (n : ℕ) := deficit n anchor (layer n 3)
def finalPrice (n : ℕ) := price n (rooted (layer n 3))

lemma finish (hn : 2000 ≤ n) (h : finalLoss n ≤ 22/1000) :
    501/1000 ≤ finalPrice n := by
  have z : 0 < n := by omega
  rw [finalPrice,root_joint]
  linarith only [mix_price z (anchor_fair z) (layer_fair z 3) (22/1000) (Or.inr h),small hn]

def checkFive (n : ℕ) :=
    501/1000 ≤ price n (rooted (start n)) ∧
    501/1000 ≤ price n (four (layer n 0)) ∧
    501/1000 ≤ price n (four (layer n 1)) ∧
    501/1000 ≤ price n (four (layer n 2)) ∧
    501/1000 ≤ finalPrice n

def diagram (t : ℝ) (f : ℕ → ℝ)
    (gate : (ℕ → ℕ → ℝ) → (ℕ → ℕ → ℝ) × ℝ) (root all4 : (ℕ → ℕ → ℝ) → (ℕ → ℕ → ℝ)) : Prop :=
    let A := gate (root fun _ => f)
    let B := gate (all4 A.1)
    let C := gate (all4 B.1)
    let D := gate (all4 C.1)
    let E := gate (root D.1)
    t ≤ A.2 ∧ t ≤ B.2 ∧ t ≤ C.2 ∧ t ≤ D.2 ∧ t ≤ E.2

def single (n : ℕ) : Prop :=
    let u : ℝ := 1/(n:ℝ)
    let t : ℝ := 501/1000
    let fresh := fun i : ℕ => ((i:ℝ)+1)*u
    let gate := fun (F : ℕ → ℕ → ℝ) =>
      let mass := fun x i : ℕ => F x i - if i=0 then 0 else F x (i-1)
      let d := fun i => u * ∑ x ∈ Finset.range n, mass x i
      let q := fun i => if i+1<n then u / max u (d i) else 0
      let copy := fun x i => ∑ j ∈ Finset.range i, mass x j * q j
      let used := fun i => ∑ j ∈ Finset.range i, d j * q j
      let p := used n
      let s := ∑ j ∈ Finset.range n, d j * (1 - fresh j)
      let r := if t < p then (p-t)/(p-s) else 0
      let output := fun x i : ℕ =>
        r*fresh i+(1-r)*(copy x i + (1-copy x n)*(fresh i - used i)/(1-p))
      (output,p)
    let withRoot := fun (Y : ℕ → ℕ → ℝ) x i => if x ≤ i then (Y x i)^3 else 0
    let four := fun (Y : ℕ → ℕ → ℝ) x i => (Y x i)^4
    diagram t fresh gate withRoot four

-- Match the target before substituting any gates. Expanding all five at once is costly.
def fixedTarget : ℝ := 501/1000
lemma targetEq : (501:ℝ)/1000 = fixedTarget := rfl

set_option maxHeartbeats 160000 in
lemma pack1 : condorcet_rank_refresh_test ↔
    ∃ N : ℕ, ∀ n : ℕ, N+2 ≤ n → single n := by
  simp -zeta only [condorcet_rank_refresh_test, single, diagram, targetEq]

set_option maxHeartbeats 120000 in
lemma pack2 (n : ℕ) : single n ↔ checkFive n := by
  unfold single
  let g := fun (F : Table) => (resp n F,price n F)
  have h : diagram (501/1000) (fresh n) g rooted four ↔ checkFive n := by
    simp only [diagram,g,checkFive,finalPrice,layer]
    have h0 : (fun _ : ℕ => fresh n) = start n := rfl
    rw [h0]
  exact h

lemma pack : condorcet_rank_refresh_test ↔
    ∃ N : ℕ, ∀ n : ℕ, N+2 ≤ n → checkFive n := by
  simp only [pack1, pack2]

set_option maxHeartbeats 120000 in
lemma reduce : condorcet_rank_refresh_test ↔
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 501/1000 ≤ finalPrice n := by
  rw [pack]
  constructor
  · rintro ⟨N,h⟩
    exact ⟨N+2,fun n hn => (h n hn).2.2.2.2⟩
  rintro ⟨N,h⟩
  refine ⟨N+2000,fun n hn => ?_⟩
  have a := early (n:=n) (by omega)
  have b : (501:ℝ)/1000 ≤ 527/1000-u n := by linarith only [small (n:=n) (by omega)]
  exact ⟨b.trans a.1,b.trans (a.2 0),b.trans (a.2 1),b.trans (a.2 2),h n (by omega)⟩

end SharedPromotion
end

theorem condorcet_rank_refresh_reduction :
    (condorcet_rank_refresh_test ↔
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 501/1000 ≤ SharedPromotion.finalPrice n) ∧
    ((∃ N : ℕ, ∀ n : ℕ, N ≤ n → SharedPromotion.finalLoss n ≤ 22/1000) →
      condorcet_rank_refresh_test) := by
  refine ⟨SharedPromotion.reduce, ?_⟩
  rintro ⟨N,h⟩
  exact SharedPromotion.reduce.mpr ⟨N+2000,fun n hn =>
    SharedPromotion.finish (by omega) (h n (by omega))⟩
