import AFTD.Prelude

/-!
# additive_layered_cycle_lengths

Topic: graphs   Node: 0e9e808bc55f

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1. Lifting a coarse tour to prescribed powers of p in the additive fibres.

Let D be a finite abelian group killed by a prime p, and m a positive integer. In layer i modulo m allow moves to the next layer by any displacement in a prescribed coset a_i+A_i. If the m subgroups generate D, there is a closed sequence with distinct layer and group pairs before return of length m times p^j for every positive j with p^j at most |D|. The same holds at j=0 if the offsets sum to zero.
-/

namespace WGLayer
open AddSubgroup
variable {D : Type*} [AddCommGroup D] [Finite D] {p m L s : ℕ}
  {a : ℕ → D} {A : ℕ → AddSubgroup D}

def Step (m : ℕ) (a : ℕ → D) (A : ℕ → AddSubgroup D) (x : ℕ → D) (L : ℕ) :=
  ∀ i < L, x (i+1) - x i - a (i%m) ∈ A (i%m)

def Distinct (m : ℕ) (H : AddSubgroup D) (x : ℕ → D) (L : ℕ) :=
  ∀ i < L, ∀ j < L, i%m = j%m → x i - x j ∈ H ∧ (x i = x j → i = j)

def Tour (m : ℕ) (a : ℕ → D) (A : ℕ → AddSubgroup D) (s : ℕ) :=
  ∃ (H : AddSubgroup D) (x : ℕ → D), Nat.card H ≤ s ∧
    x (m*s) = x 0 ∧ Step m a A x (m*s) ∧ Distinct m H x (m*s)

lemma sizes (H : AddSubgroup D) (b : D) (hb : addOrderOf b = p) :
    Nat.card ↥(H ⊔ zmultiples b) ≤ Nat.card H * p := by
  let f : H × zmultiples b → ↥(H ⊔ zmultiples b) := fun u =>
    ⟨u.1.val + u.2.val, AddSubgroup.mem_sup'.mpr ⟨u.1,u.2,rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨v,hv⟩
    obtain ⟨x,y,rfl⟩ := AddSubgroup.mem_sup'.mp hv
    exact ⟨(x,y),rfl⟩
  simpa only [Nat.card_prod, Nat.card_zmultiples, hb] using
    Nat.card_le_card_of_surjective f hf

omit [Finite D] in
lemma separate [Fact p.Prime] {H : AddSubgroup D} {b x y : D}
    (ht : p • b = 0) (hb : b ∉ H) (h : x-y ∈ H) (i j : ℕ)
    (he : x + i • b = y + j • b) : x=y := by
  let q := QuotientAddGroup.mk' H
  have hq : q b ≠ 0 := by
    intro e
    apply hb
    rw [← QuotientAddGroup.ker_mk' H]
    exact e
  have ho := addOrderOf_eq_prime (show p • q b = 0 by rw [← map_nsmul,ht,map_zero]) hq
  have heq : q x = q y := by
    rw [← sub_eq_zero, ← map_sub]
    change x-y ∈ q.ker
    simpa only [q, QuotientAddGroup.ker_mk'] using h
  have e := congrArg q he
  simp only [map_add, map_nsmul, heq, add_right_inj] at e
  have hv (z : D) (hz : addOrderOf z = p) (r : ℕ) : (r%p) • z = r • z := by
    rw [← hz, mod_addOrderOf_nsmul]
  have er : i%p = j%p := by
    apply nsmul_injOn_Iio_addOrderOf (x := q b)
    · change i%p < _
      rw [ho]
      exact Nat.mod_lt _ (Fact.out : p.Prime).pos
    · change j%p < _
      rw [ho]
      exact Nat.mod_lt _ (Fact.out : p.Prime).pos
    change (i%p) • q b = (j%p) • q b
    rw [← ho,mod_addOrderOf_nsmul,mod_addOrderOf_nsmul,e]
  have hz := addOrderOf_eq_prime ht (show b ≠ 0 from fun ez => hb (ez ▸ H.zero_mem))
  rw [← hv b hz i, er, hv b hz] at he
  exact add_right_cancel he

lemma extend [Fact p.Prime] (hm : 0 < m) (hs : 0 < s) {b : D}
    (ht : p • b = 0) (H : AddSubgroup D) (hc : Nat.card H ≤ s) (hb : b ∉ H)
    (x : ℕ → D) (hd : Distinct m H x (m*s)) (g : ℕ → ℕ)
    (f : ℕ → D) (hf : ∀ i < m*s, f i = x i + g i • b)
    (he : f (m*s) = f 0 + b) (ha : Step m a A f (m*s)) :
    Tour m a A (s*p) := by
  let L := m*s
  have hL : 0 < L := Nat.mul_pos hm hs
  have hdiv : m ∣ L := dvd_mul_right _ _
  have hz := addOrderOf_eq_prime ht (show b ≠ 0 from fun ez => hb (ez ▸ H.zero_mem))
  let y : ℕ → D := fun i => f (i%L) + (i/L) • b
  have hval (i : ℕ) : y i = x (i%L) + (g (i%L) + i/L) • b := by
    dsimp [y]
    rw [hf _ (Nat.mod_lt i hL),add_smul,add_assoc]
  refine ⟨H ⊔ zmultiples b, y, (sizes H b hz).trans (Nat.mul_le_mul_right p hc), ?_⟩
  rw [← mul_assoc]
  change y (L*p) = y 0 ∧ Step m a A y (L*p) ∧ Distinct m _ y (L*p)
  refine ⟨?_,?_,?_⟩
  · simp [y,Nat.mul_div_cancel_left _ hL,ht]
  · intro i _
    have hi := Nat.mod_lt i hL
    have a0 := ha (i%L) hi
    rw [Nat.mod_mod_of_dvd _ hdiv] at a0
    have em : (i+1)%L = (i%L+1)%L := (Nat.mod_add_mod i L 1).symm
    dsimp [y]
    by_cases hj : i%L+1 = L
    · have hdv : L ∣ i+1 := Nat.dvd_of_mod_eq_zero (by rw [em,hj,Nat.mod_self])
      rw [em,hj,Nat.mod_self,Nat.succ_div_of_dvd hdv,add_smul,one_smul]
      rw [hj,he] at a0
      convert a0 using 2
      abel
    · have hlt : i%L+1 < L := by omega
      rw [Nat.mod_eq_of_lt hlt] at em
      have hdv : ¬ L ∣ i+1 := fun e => by
        have := Nat.mod_eq_zero_of_dvd e
        omega
      rw [em,Nat.succ_div_of_not_dvd hdv,add_sub_add_right_eq_sub]
      exact a0
  · intro i hi j hj e
    have hsame : i%L%m = j%L%m := by rw [Nat.mod_mod_of_dvd _ hdiv,Nat.mod_mod_of_dvd _ hdiv,e]
    obtain ⟨hsub,hin⟩ := hd (i%L) (Nat.mod_lt _ hL) (j%L) (Nat.mod_lt _ hL) hsame
    rw [hval,hval]
    constructor
    · have hb' : b ∈ zmultiples b := mem_zmultiples b
      rw [add_sub_add_comm]
      exact AddSubgroup.mem_sup.mpr ⟨_,hsub,_,(zmultiples b).sub_mem
        ((zmultiples b).nsmul_mem hb' _) ((zmultiples b).nsmul_mem hb' _),rfl⟩
    · intro eq
      have er := hin (separate ht hb hsub _ _ eq)
      rw [er,add_smul,add_smul] at eq
      have eq' := add_left_cancel (add_left_cancel eq)
      have lo : i/L < p := (Nat.div_lt_iff_lt_mul hL).mpr (by rwa [mul_comm])
      have ro : j/L < p := (Nat.div_lt_iff_lt_mul hL).mpr (by rwa [mul_comm])
      have eqd : i/L = j/L := nsmul_injOn_Iio_addOrderOf
        (show i/L < addOrderOf b by rwa [hz]) (show j/L < addOrderOf b by rwa [hz]) eq'
      calc i = i%L + L*(i/L) := (Nat.mod_add_div i L).symm
           _ = j := by rw [er,eqd,Nat.mod_add_div]

lemma grow [hp : Fact p.Prime] (hm : 0 < m) (hs : 0 < s)
    (ht : ∀ b : D, p • b = 0) (hc : s < Nat.card D)
    (hg : ∀ H : AddSubgroup D, (∀ i < m, A i ≤ H) → H = ⊤)
    (h : Tour m a A s) : Tour m a A (s*p) := by
  obtain ⟨H,x,hsz,he,ha,hd⟩ := h
  obtain ⟨r,hr,b,hb,hout⟩ : ∃ r < m, ∃ b ∈ A r, b ∉ H := by
    by_contra! hn
    have htop := hg H (fun i h z hz => hn i h z hz)
    rw [htop, AddSubgroup.card_top] at hsz
    exact (not_le_of_gt hc) hsz
  let g := fun i : ℕ => if r < i then 1 else 0
  let f := fun i : ℕ => x i + g i • b
  refine extend hm hs (ht b) H hsz hout x hd g f (fun _ _ => rfl) ?_ ?_
  · have hr' := hr.trans_le (Nat.le_mul_of_pos_right m hs)
    simp [f,g,he,hr']
  · intro i hi
    have h := ha i hi
    rcases lt_trichotomy i r with hlt|rfl|hgt
    · simpa [f,g,show ¬ r < i+1 by omega,show ¬ r < i by omega] using h
    · simp only [f,g,Nat.lt_succ_self, ↓reduceIte,lt_self_iff_false,one_smul,zero_smul,add_zero]
      rw [Nat.mod_eq_of_lt hr] at h ⊢
      convert (A i).add_mem h hb using 2
      abel
    · simpa [f,g,hgt,hgt.trans (Nat.lt_succ_self i)] using h

lemma make [hp : Fact p.Prime] (hm : 0 < m) (ht : ∀ b : D, p • b = 0)
    (hg : ∀ H : AddSubgroup D, (∀ i < m, A i ≤ H) → H = ⊤)
    (j : ℕ) (hc : p^j ≤ Nat.card D) (hj : 0 < j ∨ ∑ i ∈ Finset.range m, a i = 0) :
    Tour m a A (p^j) := by
  let f := fun i => ∑ t ∈ Finset.range i, a t
  have ha : Step m a A f m := by
    intro i hi
    simp [f,Finset.sum_range_succ,Nat.mod_eq_of_lt hi]
  let H : AddSubgroup D := ⊥
  let x := fun i => if i < m then f i else f 0
  have hd : Distinct m H x m := by
    intro i hi u hu e
    rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hu] at e
    subst u
    simp
  have init (h : f m = 0) : Tour m a A 1 := by
    refine ⟨H,f,by simp [H],?_⟩
    rw [mul_one]
    refine ⟨by simp [h,show f 0 = 0 by simp [f]],ha,?_⟩
    intro i hi u hu e
    rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hu] at e
    subst u
    simp
  induction j with
  | zero =>
    rw [pow_zero]
    exact init (hj.resolve_left (by omega))
  | succ j ih =>
    rw [pow_succ] at hc ⊢
    have hlt : p^j < p^j*p := lt_mul_of_one_lt_right (pow_pos hp.out.pos _) hp.out.one_lt
    by_cases hz : 0 < j ∨ ∑ i ∈ Finset.range m, a i = 0
    · exact grow hm (pow_pos hp.out.pos _) ht (hlt.trans_le hc) hg (ih (hlt.le.trans hc) hz)
    push Not at hz
    obtain ⟨hj0,hz⟩ := hz
    have ej : j=0 := by omega
    subst j
    rw [pow_zero]
    refine extend hm (by decide : 0 < 1) (ht (f m)) H (by simp [H])
      (by simpa [H] using (show f m ≠ 0 from hz)) x (by simpa using hd) (fun _ => 0) f ?_ ?_ ?_
    · intro i hi
      rw [mul_one] at hi
      simp [x,hi]
    · simp [show f 0 = 0 by simp [f]]
    · simpa using ha

end WGLayer

theorem additive_layered_cycle_lengths {D : Type*} [AddCommGroup D] [Finite D]
    (p m : ℕ) [Fact p.Prime] (hm : 0 < m) (ht : ∀ b : D, p • b = 0)
    (a : ℕ → D) (A : ℕ → AddSubgroup D)
    (hg : ∀ H : AddSubgroup D, (∀ i < m, A i ≤ H) → H = ⊤)
    (j : ℕ) (hc : p^j ≤ Nat.card D) (hj : 0 < j ∨ ∑ i ∈ Finset.range m, a i = 0) :
    ∃ x : ℕ → D, x (m*p^j) = x 0 ∧
      (∀ i < m*p^j, x (i+1) - x i - a (i%m) ∈ A (i%m)) ∧
      Set.InjOn (fun i => (i%m,x i)) (Set.Iio (m*p^j)) := by
  obtain ⟨H,x,_,he,ha,hd⟩ := WGLayer.make hm ht hg j hc hj
  exact ⟨x,he,ha,fun i hi u hu e => (hd i hi u hu (congrArg Prod.fst e)).2 (congrArg Prod.snd e)⟩
