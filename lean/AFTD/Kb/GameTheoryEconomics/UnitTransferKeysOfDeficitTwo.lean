import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# unit_transfer_keys_of_deficit_two

Topic: social_choice   Node: c4922e165e70

Provenance: helper lemma. OP-3476, Section 10, Conjecture 1 of arXiv:2612.15764, https://arxiv.org/pdf/2612.15764#page=17. The paper proves the ranking result and relates fixing the lowest score first to binary X-rays. Here the largest index is first and the other two ballots encode transfers. Path construction for the one-sided deficit theorem.

Let d be a monotone list of n natural numbers. The initial sums of d minus zero-based index are nonnegative, the total sum of deviations vanishes, and no entry falls more than two below its index. Then two injective integer keys lo and hi exist such that the pairs x,y with lo y less than lo x and hi x less than hi y all have x less than y. At each x the count of outgoing pairs minus the count of incoming pairs equals the deviation of x.
-/

namespace WinPath
open Finset
variable {α : Type} [DecidableEq α]

def near (l : α → ℕ) (a b : α) : Prop := l a + 1 = l b ∨ l b + 1 = l a

def tokens (P : Multiset (α × α)) (U : Multiset α) : Multiset α :=
  P.map Prod.fst + P.map Prod.snd + U

def cover (f : α → ℕ) (s : Finset α) (l : α → ℕ) (P : Multiset (α × α))
    (U : Multiset α) : Prop :=
  Set.InjOn l (↑s : Set α) ∧ (∀ i ∈ s, l i < s.card) ∧
  (∀ e ∈ P, e.1 ∈ s ∧ e.2 ∈ s ∧ near l e.1 e.2) ∧
  (∀ i ∈ U, i ∈ s ∧ l i + 1 = s.card) ∧ U.card ≤ 1 ∧
  ∀ i, (tokens P U).count i = if i ∈ s then f i else 0

lemma putPair (f : α → ℕ) (s : Finset α) (l : α → ℕ) (P : Multiset (α × α))
    (U : Multiset α) (h : cover f s l P U) {a b : α}
    (ha : a ∉ s) (hb : b ∉ s) (ne : a ≠ b)
    (ba : f b ≤ f a) (ab : f a ≤ f b + 1) :
    ∃ l' P' U', cover f (insert a (insert b s)) l' P' U' := by
  obtain ⟨inj,bnd,pe,un,one,cnt⟩ := h
  let off : ℕ := if f b = f a then 2 else 0
  let base : ℕ := if f b = f a then 0 else s.card
  let L : α → ℕ := fun i => if i = a then base + (if U = 0 then 1 else 0)
    else if i = b then base + (if U = 0 then 0 else 1) else l i + off
  let S := insert a (insert b s)
  have inA : a ∈ S := by simp [S]
  have inB : b ∈ S := by simp [S]
  have sub : s ⊆ S := fun i hi => by simp [S,hi]
  have leq (i) (hi : i ∈ s) : L i = l i + off := by
    have ia : i ≠ a := by rintro rfl; contradiction
    have ib : i ≠ b := by rintro rfl; contradiction
    simp [L,ia,ib]
  have lt (i) (hi : i ∈ s) : L i < s.card + off := by rw [leq i hi]; exact Nat.add_lt_add_right (bnd i hi) off
  have cl : near L a b := by
    by_cases z : U = 0 <;> simp [near, L, ne.symm,z]
  have side (i) (hi : i ∈ s) : L i ≠ L a ∧ L i ≠ L b := by
    rw [leq i hi]
    have := bnd i hi
    by_cases e : f b = f a <;> by_cases z : U = 0 <;>
      simp [L,base,off,ne.symm,e,z] <;> omega
  have gs : S.card = s.card + 2 := by
    unfold S
    rw [card_insert_of_notMem (by simp [ne,ha]),card_insert_of_notMem hb]
  have il : Set.InjOn L (↑S : Set α) := by
    intro x hx y hy eq
    simp only [mem_coe,S,mem_insert] at hx hy
    have nlab : L a ≠ L b := by unfold near at cl; omega
    rcases hx with h|h|hx
    · subst x
      rcases hy with h|h|hy
      · exact h.symm
      · subst y; contradiction
      · exact ((side y hy).1 eq.symm).elim
    · subst x
      rcases hy with h|h|hy
      · subst y; exact (nlab eq.symm).elim
      · exact h.symm
      · exact ((side y hy).2 eq.symm).elim
    rcases hy with h|h|hy
    · subst y; exact ((side x hx).1 eq).elim
    · subst y; exact ((side x hx).2 eq).elim
    rw [leq x hx,leq y hy] at eq
    exact inj hx hy (Nat.add_right_cancel eq)
  have bl : ∀ i ∈ S, L i < S.card := by
    intro i hi
    simp only [S,mem_insert] at hi
    rw [gs]
    rcases hi with h|h|hi
    · subst i; simp only [L,if_pos rfl,base]; split <;> split <;> omega
    · subst i; by_cases z : U = 0 <;> by_cases e : f b = f a <;> simp [L,ne.symm,z,e,base]
    · have := lt i hi; unfold off at this; split at this <;> omega
  let Q := P + Multiset.replicate (f b) (a,b)
  have pq : ∀ e ∈ Q, e.1 ∈ S ∧ e.2 ∈ S ∧ near L e.1 e.2 := by
    intro e he
    rcases Multiset.mem_add.mp he with he|he
    · obtain ⟨p,q,t⟩ := pe e he
      refine ⟨sub p,sub q,?_⟩
      unfold near at t ⊢
      rw [leq _ p,leq _ q]
      omega
    · have he' := Multiset.eq_of_mem_replicate he
      subst e
      exact ⟨inA,inB,cl⟩
  have hcnt (i) : (tokens Q U).count i = (if i ∈ s then f i else 0) +
      (if a = i then f b else 0) + (if b = i then f b else 0) := by
    rw [← cnt]
    simp only [Q,tokens,Multiset.map_add,Multiset.map_replicate,Multiset.count_add,
      Multiset.count_replicate]
    omega
  rcases Nat.eq_or_lt_of_le ba with eq|diff
  · refine ⟨L,Q,U,il,bl,pq,?_,one,?_⟩
    · intro i hi
      obtain ⟨hi',hu⟩ := un i hi
      refine ⟨sub hi',?_⟩
      rw [gs,leq _ hi']
      simp only [off,if_pos eq]
      omega
    · intro i
      rw [hcnt]
      by_cases ia : a = i
      · subst i; simp [ha,ne.symm,eq]
      by_cases ib : b = i
      · subst i; simp [hb,ne]
      simp [ia,ib,Ne.symm ia,Ne.symm ib]
  · have neq : f b ≠ f a := ne_of_lt diff
    by_cases z : U = 0
    · refine ⟨L,Q,{a},il,bl,pq,?_,by simp,?_⟩
      · simp only [Multiset.mem_singleton]; intro i e; subst i
        exact ⟨inA,by change L a + 1 = S.card; rw [gs]; simp [L,z,base,neq]⟩
      intro i
      specialize hcnt i
      rw [z] at hcnt
      simp only [tokens,add_zero] at hcnt
      simp only [tokens,Multiset.count_add,Multiset.count_singleton,mem_insert] at hcnt ⊢
      by_cases ia : a = i
      · subst i; simp [ha,ne.symm] at hcnt ⊢; omega
      by_cases ib : b = i
      · subst i; simp [hb,ne,ne.symm] at hcnt ⊢; omega
      simp [ia,ib,Ne.symm ia,Ne.symm ib] at hcnt ⊢; omega
    · obtain ⟨u,eu⟩ := Multiset.card_eq_one.mp (show U.card = 1 by
        have := Multiset.card_pos.mpr z; omega)
      obtain ⟨hu,hl⟩ := un u (by simp [eu])
      refine ⟨L,Q + {(u,a)},0,il,bl,?_,by simp,by simp,?_⟩
      · intro e he
        rcases Multiset.mem_add.mp he with hea|hea
        · exact pq e hea
        rw [Multiset.mem_singleton] at hea
        subst e
        exact ⟨sub hu,inA,Or.inl (by rw [leq u hu]; simp [L,z,hl,base,off,neq])⟩
      intro i
      specialize hcnt i
      rw [eu] at hcnt
      simp only [tokens,add_zero,Multiset.map_add,Multiset.map_singleton,Multiset.count_add,
        Multiset.count_singleton,mem_insert] at hcnt ⊢
      by_cases ia : a = i
      · subst i; simp [ha,ne.symm] at hcnt ⊢; omega
      by_cases ib : b = i
      · subst i; simp [hb,ne,ne.symm] at hcnt ⊢; omega
      simp [ia,ib,Ne.symm ia,Ne.symm ib] at hcnt ⊢; omega

def full (f : α → ℕ) (s : Finset α) : Prop :=
  (∀ x ∈ s, 0 < f x) ∧
  ∀ x ∈ s, ∀ t : ℕ, 0 < t → t < f x → ∃ y ∈ s, f y = t

theorem packing (f : α → ℕ) (s : Finset α) (h : full f s) :
    ∃ l P U, cover f s l P U := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|e
    · subst s
      exact ⟨fun _ => 0,0,0,by simp [cover,tokens]⟩
    obtain ⟨a,ha,ma⟩ := s.exists_max_image f e
    have pa := h.1 a ha
    rcases (s.erase a).eq_empty_or_nonempty with z|z
    · have ea : s = {a} := by rw [← insert_erase ha,z]; rfl
      have va : f a = 1 := by
        by_contra! hn
        obtain ⟨x,hx,h1⟩ := h.2 a ha 1 (by decide) (by omega)
        rw [ea,mem_singleton] at hx
        exact hn (hx ▸ h1)
      rw [ea]
      refine ⟨fun _ => 0,0,{a},?_⟩
      simp [cover,tokens,Multiset.count_singleton]
      intro i; by_cases e : i = a <;> simp [e,va]
    obtain ⟨b,hb,mb⟩ := (s.erase a).exists_max_image f z
    have ne := (mem_erase.mp hb).1.symm
    have bS := (mem_erase.mp hb).2
    have ab := ma b bS
    have gap : f a ≤ f b + 1 := by
      by_contra! ng
      obtain ⟨x,hx,h1⟩ := h.2 a ha (f b + 1) (by omega) ng
      have xn : x ≠ a := by intro e; rw [e] at h1; omega
      have := mb x (mem_erase.mpr ⟨xn,hx⟩)
      omega
    let r := (s.erase a).erase b
    have rs : r ⊂ s := (erase_ssubset hb).trans (erase_ssubset ha)
    have g : full f r := by
      refine ⟨fun x hx => h.1 x (rs.1 hx),?_⟩
      intro x hx t tp tx
      have lt := mb x (mem_erase.mp hx).2
      obtain ⟨y,hy,fy⟩ := h.2 x (rs.1 hx) t tp tx
      have ya : y ≠ a := by intro e; rw [e] at fy; omega
      have yb : y ≠ b := by intro e; rw [e] at fy; omega
      exact ⟨y,mem_erase.mpr ⟨yb,mem_erase.mpr ⟨ya,hy⟩⟩,fy⟩
    obtain ⟨l,P,U,hc⟩ := ih r rs g
    have e' : insert a (insert b r) = s := by unfold r; rw [insert_erase hb,insert_erase ha]
    have r' := putPair f r l P U hc (a:=a) (b:=b) (by simp [r]) (by simp [r]) ne ab gap
    rwa [e'] at r'

end WinPath

namespace WinPath
open Finset
variable {α : Type} [DecidableEq α]

def parcel (l : α → ℕ) (D : Multiset α) : Prop :=
  D = 0 ∨ (∃ a, D = {a}) ∨ ∃ a b, D = {a} + {b} ∧ near l a b

lemma draw (l : α → ℕ) (P : Multiset (α × α)) (U : Multiset α) (r : ℕ)
    (pairs : ∀ e ∈ P, near l e.1 e.2)
    (single : U.card ≤ 2) (two : r = 2 → U.card ≤ 1)
    (hr : 1 ≤ r) (hr' : r ≤ 2) (enough : r ≤ (tokens P U).card) :
    ∃ P' U' D, (∀ e ∈ P', near l e.1 e.2) ∧ U'.card ≤ 1 ∧
      parcel l D ∧ D.card = r ∧ tokens P U = tokens P' U' + D := by
  by_cases one : r = 1
  · by_cases z : U = 0
    · subst U
      have nz : P ≠ 0 := by intro e; simp [e,tokens] at enough; omega
      obtain ⟨⟨a,b⟩,he⟩ := Multiset.exists_mem_of_ne_zero nz
      obtain ⟨Q,rfl⟩ := Multiset.exists_cons_of_mem he
      refine ⟨Q,{b},{a},fun e he => pairs e (by simp [he]),by simp,
        Or.inr (Or.inl ⟨a,rfl⟩),by simp [one],?_⟩
      simp only [tokens,← Multiset.singleton_add,Multiset.map_add,Multiset.map_singleton,add_zero]
      ac_rfl
    obtain ⟨a,he⟩ := Multiset.exists_mem_of_ne_zero z
    obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem he
    rw [Multiset.card_cons] at single
    refine ⟨P,V,{a},pairs,by omega,Or.inr (Or.inl ⟨a,rfl⟩),by simp [one],?_⟩
    rw [tokens,tokens,← Multiset.singleton_add]
    ac_rfl
  have h2 : r = 2 := by omega
  have small := two h2
  have nz : P ≠ 0 := by intro e; simp [e,tokens] at enough; omega
  obtain ⟨⟨a,b⟩,he⟩ := Multiset.exists_mem_of_ne_zero nz
  have ha := pairs _ he
  obtain ⟨Q,rfl⟩ := Multiset.exists_cons_of_mem he
  refine ⟨Q,U,{a}+{b},fun e he => pairs e (by simp [he]),small,
    Or.inr (Or.inr ⟨a,b,rfl,ha⟩),by simp [h2],?_⟩
  simp only [tokens,← Multiset.singleton_add,Multiset.map_add,Multiset.map_singleton]
  ac_rfl

variable {n : ℕ}
abbrev Don (d : Fin n → ℕ) (x : Fin n) : Prop := x.val < d x

structure Ready (d : Fin n → ℕ) (k : ℕ) (l : Fin n → ℕ)
    (P : Multiset (Fin n × Fin n)) (U : Multiset (Fin n))
    (E : Fin n → Multiset (Fin n)) : Prop where
  inj : ∀ x y, x.val < k → y.val < k → Don d x → Don d y → l x = l y → x = y
  adj : ∀ e ∈ P, near l e.1 e.2
  form : ∀ j, parcel l (E j)
  before : ∀ j i, i ∈ E j → i < j
  paid : ∀ j, (E j).card = if j.val < k then j.val - d j else 0
  supply : ∀ i, (tokens P U).count i + ∑ j, (E j).count i =
    if i.val < k then d i - i.val else 0

def slack (d : Fin n → ℕ) (k : ℕ) : ℤ :=
  ∑ i : Fin n, if i.val < k then (d i : ℤ) - i.val else 0

variable {d : Fin n → ℕ} {k : ℕ} {l : Fin n → ℕ}
    {P : Multiset (Fin n × Fin n)} {U : Multiset (Fin n)}
    {E : Fin n → Multiset (Fin n)}

lemma Ready.source (h : Ready d k l P U E) {i} (hi : i ∈ tokens P U ∨ ∃ j, i ∈ E j) :
    i.val < k ∧ Don d i := by
  have pos : 0 < (tokens P U).count i + ∑ j, (E j).count i := by
    rcases hi with hi|⟨j,hj⟩
    · exact Nat.add_pos_left (Multiset.count_pos.mpr hi) _
    · exact Nat.add_pos_right _ (lt_of_lt_of_le (Multiset.count_pos.mpr hj)
        (single_le_sum (f:=fun j => (E j).count i) (fun _ _ => Nat.zero_le _) (mem_univ j)))
  rw [h.supply i] at pos
  unfold Don
  split at pos <;> omega

lemma total_count (B : Multiset (Fin n)) : ∑ i, B.count i = B.card :=
  Multiset.sum_count_eq_card fun i _ => mem_univ i

lemma Ready.mass (h : Ready d k l P U E) : slack d k = (tokens P U).card := by
  have t : (tokens P U).card + ∑ j, (E j).card =
      ∑ i : Fin n, if i.val < k then d i - i.val else 0 := by
    have h1 := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun i _ => h.supply i)
    rw [sum_add_distrib,total_count,sum_comm] at h1
    simpa only [total_count] using h1
  have eq : slack d k = (↑(∑ i : Fin n, if i.val < k then d i - i.val else 0) : ℤ) -
      ↑(∑ j, (E j).card) := by
    simp only [slack,Nat.cast_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [h.paid]
    split <;> omega
  rw [eq,← t]
  omega

end WinPath

namespace WinPath
open Finset
variable {n : ℕ} {d : Fin n → ℕ} {k : ℕ} {l : Fin n → ℕ}
    {P : Multiset (Fin n × Fin n)} {U : Multiset (Fin n)}
    {E : Fin n → Multiset (Fin n)}

def Built (d : Fin n → ℕ) (k : ℕ) : Prop :=
  ∃ l P U E, Ready d k l P U E ∧ U.card ≤ 1

lemma built_zero (d : Fin n → ℕ) : Built d 0 := by
  refine ⟨fun _ => 0,0,0,fun _ => 0,?_,by simp⟩
  constructor <;> simp [tokens,parcel]

lemma slack_step (d : Fin n → ℕ) (j : Fin n) :
    slack d (j.val+1) = slack d j.val + ((d j : ℤ) - j.val) := by
  unfold slack
  rw [show ((d j : ℤ) - j.val) = ∑ i : Fin n, if j = i then ((d i : ℤ) - i.val) else 0 by simp,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> omega

lemma finish (j : Fin n) (h : Ready d j.val l P U E) (need : d j < j.val)
    (lim : j.val ≤ d j + 2) (h1 : U.card ≤ 2)
    (h2 : j.val - d j = 2 → U.card ≤ 1) (hs : 0 ≤ slack d (j.val+1)) :
    Built d (j.val+1) := by
  rw [slack_step,h.mass] at hs
  obtain ⟨Q,V,D,hq,hv,shape,size,eq⟩ :=
    draw l P U (j.val - d j) h.adj h1 h2 (by omega) (by omega) (by omega)
  have ej : E j = 0 := Multiset.card_eq_zero.mp (by simp [h.paid])
  let F := fun i : Fin n => E i + if i = j then D else 0
  refine ⟨l,Q,V,F,?_,hv⟩
  constructor
  · intro x y hx hy px py eq
    unfold Don at px py
    have xj : x ≠ j := by intro ee; rw [ee] at px; omega
    have yj : y ≠ j := by intro ee; rw [ee] at py; omega
    exact h.inj x y (by omega) (by omega) px py eq
  · exact hq
  · intro i
    by_cases e : i = j
    · simpa [F,e,ej] using shape
    · simpa [F,e] using h.form i
  · intro i x hx
    by_cases e : i = j
    · subst i
      simp [F,ej] at hx
      exact (h.source (i:=x) (Or.inl (by rw [eq]; simp [hx]))).1
    · exact h.before _ _ (by simpa [F,e] using hx)
  · intro i
    by_cases e : i = j
    · simp [F,e,ej,size]
    simp only [F,if_neg e,add_zero,h.paid]
    split_ifs <;> omega
  · intro i
    have eq' : ∑ z, (F z).count i = (∑ z, (E z).count i) + D.count i := by
      have aux (z : Fin n) : (F z).count i = (E z).count i + if z = j then D.count i else 0 :=
        by by_cases e : z = j <;> simp [F,e]
      simp only [aux,sum_add_distrib]
      simp
    have old := h.supply i
    rw [eq,Multiset.count_add] at old
    rw [eq']
    by_cases e : i = j
    · subst i; split_ifs at old ⊢ <;> omega
    split_ifs at old ⊢ <;> omega

def donors (d : Fin n → ℕ) (k r : ℕ) : Finset (Fin n) :=
  univ.filter fun i => k ≤ i.val ∧ i.val < r ∧ i.val < d i

lemma donors_full (hs : Monotone d) (r : Fin n) (neg : d r < r.val) (k : ℕ) :
    full (fun i => d i - i.val) (donors d k r.val) := by
  simp only [full,donors,mem_filter,mem_univ,true_and]
  refine ⟨fun x hx => by omega,?_⟩
  intro i hi t tp ti
  let s := univ.filter fun j : Fin n => i ≤ j ∧ j ≤ r ∧ d j ≤ j.val + t
  have rs : r ∈ s := by simp only [s,mem_filter,mem_univ]; exact ⟨trivial,by omega⟩
  let j := s.min' ⟨r,rs⟩
  have hj : j ∈ s := min'_mem _ _
  simp only [s,mem_filter,mem_univ,true_and] at hj
  have ij : i.val < j.val := by
    by_contra! hh
    have : i = j := by omega
    rw [this] at ti; omega
  let p : Fin n := ⟨j.val-1,by omega⟩
  have pp : p.val = j.val-1 := rfl
  have pj : p < j := by omega
  have np : p ∉ s := fun hp => (not_lt.mpr (show j ≤ p from min'_le _ _ hp)) pj
  have dn : d p ≤ d j := hs (le_of_lt pj)
  simp only [s,mem_filter,mem_univ,true_and] at np
  have dt : d j = j.val + t := by omega
  have jr : j ≠ r := by intro h; rw [h] at dt; omega
  exact ⟨j,by omega⟩

end WinPath

namespace WinPath
open Finset
variable {n : ℕ} {d : Fin n → ℕ} {k : ℕ} {l : Fin n → ℕ}
    {P : Multiset (Fin n × Fin n)} {U : Multiset (Fin n)}
    {E : Fin n → Multiset (Fin n)}

lemma grow (h : Ready d k l P U E) (r : ℕ) (kr : k ≤ r)
    (active : ∀ i : Fin n, k ≤ i.val → i.val < r → i.val ≤ d i)
    (hf : full (fun i => d i - i.val) (donors d k r)) :
    ∃ l' P' U', Ready d r l' P' U' E ∧ U'.card ≤ U.card + 1 := by
  let S := donors d k r
  obtain ⟨g,Q,V,hg,gb,qp,_,small,ct⟩ := packing _ S hf
  let L : Fin n → ℕ := fun i => if i.val < k then l i + S.card else g i
  have old (i : Fin n) (hi : i.val < k) : L i = l i + S.card := by simp [L,hi]
  have new (i) (hi : i ∈ S) : L i = g i := by
    have := (mem_filter.mp hi).2.1
    simp [L,show ¬ i.val < k by omega]
  have mem (i) (hi : i ∈ S) : L i < S.card := by rw [new i hi]; exact gb i hi
  have adj (a b : Fin n) (ha : a.val < k) (hb : b.val < k) (he : near l a b) :
      near L a b := by
    unfold near at he ⊢
    rw [old a ha,old b hb]
    omega
  refine ⟨L,P+Q,U+V,?_,by rw [Multiset.card_add]; omega⟩
  constructor
  · intro x y hx hy dx dy eq
    have xs (p : ¬ x.val < k) : x ∈ S := mem_filter.mpr ⟨mem_univ _,le_of_not_gt p,hx,dx⟩
    have ys (p : ¬ y.val < k) : y ∈ S := mem_filter.mpr ⟨mem_univ _,le_of_not_gt p,hy,dy⟩
    by_cases xk : x.val < k
    · rw [old x xk] at eq
      by_cases yk : y.val < k
      · rw [old y yk] at eq
        exact h.inj x y xk yk dx dy (by omega)
      have := mem y (ys yk)
      omega
    by_cases yk : y.val < k
    · rw [old y yk] at eq
      have := mem x (xs xk)
      omega
    rw [new _ (xs xk),new _ (ys yk)] at eq
    exact hg (xs xk) (ys yk) eq
  · intro e he
    rcases Multiset.mem_add.mp he with p|p
    · have a := h.source (i:=e.1) (Or.inl (by
        unfold tokens
        exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr
          (Or.inl (Multiset.mem_map.mpr ⟨e,p,rfl⟩))))))
      have b := h.source (i:=e.2) (Or.inl (by
        unfold tokens
        exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr
          (Or.inr (Multiset.mem_map.mpr ⟨e,p,rfl⟩))))))
      exact adj _ _ a.1 b.1 (h.adj e p)
    obtain ⟨a,b,ne⟩ := qp e p
    unfold near
    rw [new _ a,new _ b]
    exact ne
  · intro j
    rcases h.form j with z|⟨a,ea⟩|⟨a,b,eq,ne⟩
    · exact Or.inl z
    · exact Or.inr (Or.inl ⟨a,ea⟩)
    have aa := h.source (i:=a) (Or.inr ⟨j,by simp [eq]⟩)
    have bb := h.source (i:=b) (Or.inr ⟨j,by simp [eq]⟩)
    exact Or.inr (Or.inr ⟨a,b,eq,adj a b aa.1 bb.1 ne⟩)
  · exact h.before
  · intro j
    rw [h.paid]
    split_ifs <;> first | rfl | omega | exact (Nat.sub_eq_zero_of_le (active j (by omega) (by omega))).symm
  · intro i
    have eq : tokens (P+Q) (U+V) = tokens P U + tokens Q V := by
      simp only [tokens,Multiset.map_add]; ac_rfl
    rw [eq,Multiset.count_add,add_right_comm, h.supply,ct]
    simp only [S,donors,mem_filter,mem_univ,true_and]
    split_ifs <;> omega

lemma gap (d : Fin n → ℕ) (r : ℕ) :
    ∃ k, k ≤ r ∧ (k = 0 ∨ ∃ i : Fin n, k = i.val + 1 ∧ d i < i.val) ∧
    ∀ i : Fin n, k ≤ i.val → i.val < r → i.val ≤ d i := by
  let s := univ.filter fun i : Fin n => i.val < r ∧ d i < i.val
  rcases s.eq_empty_or_nonempty with h|h
  · refine ⟨0,Nat.zero_le _,Or.inl rfl,?_⟩
    intro i _ hi
    by_contra! p
    have mem : i ∈ s := mem_filter.mpr ⟨mem_univ _,hi,p⟩
    simp [h] at mem
  let t := s.max' h
  have tm : t ∈ s := max'_mem _ _
  have z := (mem_filter.mp tm).2
  refine ⟨t.val+1,by omega,Or.inr ⟨t,rfl,z.2⟩,?_⟩
  intro i a b
  by_contra! p
  have mem : i ∈ s := mem_filter.mpr ⟨mem_univ _,b,p⟩
  have : i ≤ t := le_max' _ _ mem
  omega

lemma built_each (mono : Monotone d) (cap : ∀ i, i.val ≤ d i + 2)
    (pos : ∀ k, 0 ≤ slack d k)
    (k : ℕ) (edge : k = 0 ∨ ∃ i : Fin n, k = i.val + 1 ∧ d i < i.val) : Built d k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases edge with rfl|⟨j,rfl,hj⟩
    · exact built_zero d
    obtain ⟨a,aj,next,hgap⟩ := gap d j.val
    obtain ⟨l,P,U,E,state,one⟩ := ih a (by omega) next
    by_cases e : a = j.val
    · subst a
      exact finish j state hj (cap j) (by omega) (fun _ => one) (pos _)
    have sz : j.val - d j = 1 := by
      let x : Fin n := ⟨j.val-1,by omega⟩
      have x1 : x.val = j.val-1 := rfl
      have p := hgap x (by omega) (by omega)
      have q : d x ≤ d j := mono (by omega)
      omega
    obtain ⟨l',P',U',state',b⟩ := grow state j.val aj hgap (donors_full mono j hj a)
    exact finish j state' hj (cap j) (by omega) (by omega) (pos _)

lemma complete (mono : Monotone d) (cap : ∀ i, i.val ≤ d i + 2)
    (pos : ∀ k, 0 ≤ slack d k) (zero : slack d n = 0) :
    ∃ l P U E, Ready d n l P U E := by
  obtain ⟨a,an,next,hgap⟩ := gap d n
  obtain ⟨l,P,U,E,state,_⟩ := built_each mono cap pos a next
  have z : slack d a + ∑ i : Fin n, (if a ≤ i.val then (d i : ℤ) - i.val else 0) = 0 := by
    apply Eq.trans _ zero
    unfold slack
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split_ifs <;> omega
  have ds : donors d a n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨_,ai,_,pi⟩ := mem_filter.mp hi
    have p : 0 < ∑ i : Fin n, (if a ≤ i.val then (d i : ℤ) - i.val else 0) := by
      apply sum_pos'
      · intro j _
        split
        · have := hgap j (by assumption) j.isLt; omega
        · exact le_rfl
      · exact ⟨i,mem_univ _,by rw [if_pos ai]; omega⟩
    have := pos a
    omega
  have hf : full (fun i => d i - i.val) (donors d a n) := by simp [ds,full]
  obtain ⟨l',P',U',state',_⟩ := grow state n an hgap hf
  exact ⟨l',P',U',E,state'⟩

end WinPath

namespace WinPath
open Finset
variable {n : ℕ} {d : Fin n → ℕ} {l : Fin n → ℕ}
    {P : Multiset (Fin n × Fin n)} {U : Multiset (Fin n)}
    {E : Fin n → Multiset (Fin n)}

def key (z : ℤ) (i : Fin n) : ℤ := (n:ℤ) * z + i.val

lemma sep {u v : ℤ} (lt : u < v) (i j : Fin n) : key u i < key v j := by
  have p := mul_le_mul_of_nonneg_left (show u+1 ≤ v by omega) (show (0:ℤ) ≤ n by omega)
  rw [mul_add,mul_one] at p
  unfold key
  omega

lemma key_inj (f : Fin n → ℤ) : Function.Injective (fun i => key (f i) i) := by
  intro i j h
  rcases lt_trichotomy (f i) (f j) with e|e|e
  · exact ((sep e i j).ne h).elim
  · change key (f i) i = key (f j) j at h
    rw [e] at h; unfold key at h; omega
  · exact ((sep e j i).ne h.symm).elim

def center (d : Fin n → ℕ) (l : Fin n → ℕ) (E : Fin n → Multiset (Fin n)) (i : Fin n) : ℤ :=
  if E i = 0 then (if i.val < d i then 4*(l i : ℤ) else -8)
  else if (E i).card = 1 then 4*↑((E i).map l).sum else 2*↑((E i).map l).sum

def radius (E : Fin n → Multiset (Fin n)) (i : Fin n) : ℤ :=
  if E i = 0 then 0 else 3

def low (d : Fin n → ℕ) (l : Fin n → ℕ) (E : Fin n → Multiset (Fin n)) (i : Fin n) :=
  key (center d l E i - radius E i) i

def high (d : Fin n → ℕ) (l : Fin n → ℕ) (E : Fin n → Multiset (Fin n)) (i : Fin n) :=
  key (center d l E i + radius E i) i

lemma compare (u v : ℤ) (i j : Fin n) (ne₁ : u ≠ v-3) (ne₂ : u ≠ v+3) :
    (key (v-3) j < key u i ∧ key u i < key (v+3) j) ↔ v-3 < u ∧ u < v+3 := by
  constructor
  · rintro ⟨a,b⟩
    constructor
    · by_contra! e
      exact (sep (lt_of_le_of_ne e ne₁) i j).not_ge a.le
    · by_contra! e
      exact (sep (lt_of_le_of_ne e ne₂.symm) j i).not_ge b.le
  · exact fun h => ⟨sep h.1 _ _,sep h.2 _ _⟩

lemma Ready.donor (h : Ready d n l P U E) (i : Fin n) (hi : Don d i) :
    E i = 0 := by
  apply Multiset.card_eq_zero.mp
  rw [h.paid i, if_pos i.isLt]
  exact Nat.sub_eq_zero_of_le hi.le

lemma Ready.arc (h : Ready d n l P U E) (i j : Fin n) :
    (E j).count i =
      if low d l E j < low d l E i ∧ high d l E i < high d l E j then 1 else 0 := by
  unfold low high
  by_cases zj : E j = 0
  · have k1 : key (center d l E j - radius E j) j = key (center d l E j + radius E j) j := by
      simp [radius,zj]
    have k2 : key (center d l E i - radius E i) i ≤ key (center d l E i + radius E i) i := by
      by_cases zi : E i = 0
      · simp [radius,zi]
      exact (sep (by simp [radius,zi]; omega) i i).le
    rw [if_neg (by omega),zj]; simp
  by_cases zi : E i = 0
  · have z : center d l E i = if i.val < d i then 4*(l i:ℤ) else -8 := by simp [center,zi]
    have rs : radius E i = 0 := by simp [radius,zi]
    have rt : radius E j = 3 := by simp [radius,zj]
    rw [rs,rt,z,sub_zero,add_zero]
    rcases h.form j with z0|⟨a,ea⟩|⟨a,b,eb,ab⟩
    · contradiction
    · have c : center d l E j = 4*(l a:ℤ) := by simp [center,ea]
      have da := (h.source (i:=a) (Or.inr ⟨j,by simp [ea]⟩)).2
      simp only [c,compare (if i.val < d i then 4*(l i:ℤ) else -8) (4*(l a:ℤ)) i j
        (by split <;> omega) (by split <;> omega)]
      rw [ea,Multiset.count_singleton]
      by_cases eq : i = a
      · subst i; unfold Don at da; simp only [if_pos da]; split_ifs <;> omega
      have ng : ¬ (i.val < d i ∧ l i = l a) :=
        fun f => eq (h.inj i a i.isLt a.isLt f.1 da f.2)
      rw [if_neg eq]; split_ifs <;> omega
    · have c : center d l E j = 2*((l a:ℤ)+l b) := by simp [center,eb]
      have da := (h.source (i:=a) (Or.inr ⟨j,by simp [eb]⟩)).2
      have db := (h.source (i:=b) (Or.inr ⟨j,by simp [eb]⟩)).2
      unfold near at ab
      simp only [c,compare (if i.val < d i then 4*(l i:ℤ) else -8) (2*((l a:ℤ)+l b)) i j
        (by split <;> omega) (by split <;> omega)]
      rw [eb,
        Multiset.count_add,Multiset.count_singleton,Multiset.count_singleton]
      have ne : a ≠ b := by intro e; subst a; omega
      by_cases ia : i = a
      · subst i; unfold Don at da; simp only [if_pos da,if_neg ne]; split_ifs <;> omega
      by_cases ib : i = b
      · subst i; unfold Don at db; simp only [if_pos db,if_neg ne.symm]; split_ifs <;> omega
      have na : ¬ (i.val < d i ∧ l i = l a) :=
        fun f => ia (h.inj i a i.isLt a.isLt f.1 da f.2)
      have nb : ¬ (i.val < d i ∧ l i = l b) :=
        fun f => ib (h.inj i b i.isLt b.isLt f.1 db f.2)
      rw [if_neg ia,if_neg ib]; split_ifs <;> omega
  have no : i ∉ E j := fun e => zi (h.donor i (h.source (Or.inr ⟨j,e⟩)).2)
  rw [Multiset.count_eq_zero.mpr no]
  simp only [radius,zj,zi,if_false,key,mul_add,mul_sub]
  rw [if_neg (by omega)]

end WinPath

theorem unit_transfer_keys_of_deficit_two (n : ℕ) (d : Fin n → ℕ) (hs : Monotone d)
    (h : ∀ k : ℕ, 0 ≤ ∑ i : Fin n, if i.val < k then (d i : ℤ) - i.val else 0)
    (z : (∑ i : Fin n, ((d i : ℤ) - i.val)) = 0) (cap : ∀ i, i.val ≤ d i + 2) :
    ∃ lo hi : Fin n → ℤ, Function.Injective lo ∧ Function.Injective hi ∧
      (∀ x y, lo y < lo x → hi x < hi y → x < y) ∧
      ∀ x, (d x : ℤ) - x.val =
        ∑ y : Fin n, ((if lo y < lo x ∧ hi x < hi y then (1 : ℤ) else 0) -
          (if lo x < lo y ∧ hi y < hi x then (1 : ℤ) else 0)) := by
  have hz : WinPath.slack d n = 0 := by
    unfold WinPath.slack
    simpa only [Fin.isLt,if_true] using z
  obtain ⟨l,P,U,E,H⟩ := WinPath.complete hs cap h hz
  let lo := WinPath.low d l E
  let hi := WinPath.high d l E
  have arc (x y) : ((E y).count x : ℤ) =
      if lo y < lo x ∧ hi x < hi y then 1 else 0 := by
    rw [H.arc]
    simp [lo,hi]
  refine ⟨lo,hi,WinPath.key_inj _,WinPath.key_inj _,?_,?_⟩
  · intro x y l1 l2
    have e := arc x y
    rw [if_pos ⟨l1,l2⟩] at e
    exact H.before _ _ (Multiset.count_pos.mp (by omega))
  intro x
  have hp : WinPath.tokens P U = 0 := by
    rw [H.mass] at hz
    exact Multiset.card_eq_zero.mp (by omega)
  have hh := H.supply x
  rw [hp,Multiset.count_zero,zero_add,if_pos x.isLt] at hh
  have pp := H.paid x
  rw [if_pos x.isLt] at pp
  simp only [← arc,Finset.sum_sub_distrib,← Nat.cast_sum,hh,WinPath.total_count,pp]
  omega
