import AFTD.Prelude

/-!
# op_3013_monotone_probe_cost

Topic: automata   Node: 67ae31c9c8b0

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. IN-3219, fractional.md, experiment 87033. Tests of interpolation with the ordinary and two-visit pulse probes.

Let J be natural, R≥16384(J+1) and L a positive multiple of R^(J+65). A fixed finite set D of launch and jump pairs must have at least JL members if the following holds for every pulse stream with arbitrarily late pulses. There is a nondecreasing output w on natural launches with w(0)≥16L and w(64L)≤66L. At each a<64L one can select (a,δ) in D. One may output a, any value if a or a+δ is a pulse, or any point from p+δ through the next pulse inclusive, with p the first pulse from a. This bounds a monotone interpolation rule for fixed jumps. It does not constrain a cover that selects isolated successful probes.
-/

namespace GateWidth.Curve
open Finset
open scoped Classical

def first (F : ℕ → Prop) (a p : ℕ) : Prop :=
  a ≤ p ∧ F p ∧ ∀ b, a ≤ b → b < p → ¬ F b

/-- A pulse search may output any time between its second arrival and
the next pulse. For the opposite polarity, allow any output if one of
the two searches could have a nonzero wait. -/
def possible (F : ℕ → Prop) (a δ w : ℕ) : Prop :=
  F a ∨ F (a+δ) ∨ ∃ p, first F a p ∧ p+δ ≤ w ∧ ∀ b, p+δ ≤ b → b < w → ¬ F b

def interpolate (L : ℕ) (D : Finset (ℕ × ℕ)) : Prop :=
  ∀ F : ℕ → Prop, (∀ a, ∃ p, a ≤ p ∧ F p) →
    ∃ w δ : ℕ → ℕ, Monotone w ∧ 16*L ≤ w 0 ∧ w (64*L) ≤ 66*L ∧
      ∀ a < 64*L, (a,δ a) ∈ D ∧ (w a = a ∨ possible F a (δ a) (w a))

def contact (L : ℕ) (w : ℕ → ℕ) (a : ℕ) : Prop :=
  a < 64*L ∧ a+4*L ≤ w a ∧
    ∀ b, a < b → b ≤ 64*L → 8*w b + 7*a ≤ 8*w a + 7*b

def H (R L s a : ℕ) := R^(1+s+(64-a/L))
def pulse (R L s u a : ℕ) := a % H R L s a = u

def exc (R u : ℕ) (z : ℕ × ℕ) := z.1%R=u ∨ (z.1+z.2)%R=u

end GateWidth.Curve

namespace GateWidth.Curve
open Finset
open scoped Classical

lemma contacts {L : ℕ} {w : ℕ → ℕ} (mw : Monotone w) (start : 16*L ≤ w 0)
    (stop : w (64*L) ≤ 66*L) :
    4*L ≤ ((range (64*L)).filter (contact L w)).card := by
  let T := (range (64*L)).filter (contact L w)
  have atIndex (i : Fin (4*L)) : ∃ a ∈ T,
      7*a + 96*L + 8*i.val ≤ 8*w a ∧ 8*w a < 7*a + 96*L + 8*i.val + 7 := by
    have hi := i.isLt
    let S := (range (64*L + 1)).filter (fun b => 7*b + 96*L + 8*i.val ≤ 8*w b)
    have ne : S.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩⟩
    let a := S.max' ne
    have ma : a ∈ S := max'_mem S ne
    obtain ⟨ra, lo⟩ := mem_filter.mp ma
    have ba := mem_range.mp ra
    have ha : a < 64*L := by
      by_contra h
      have eq : a = 64*L := by omega
      rw [eq] at lo
      omega
    have after (b : ℕ) (ab : a < b) (hb : b ≤ 64*L) :
        8*w b < 7*b + 96*L + 8*i.val := by
      by_contra! h
      have mb : b ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩
      exact (not_le_of_gt ab) (le_max' S b mb)
    have step := after (a+1) (by omega) (by omega)
    have inc : w a ≤ w (a+1) := mw (Nat.le_succ a)
    refine ⟨a, mem_filter.mpr ⟨mem_range.mpr ha, ha, by omega, ?_⟩, lo, by omega⟩
    intro b ab hb
    have := after b ab hb
    omega
  choose A memA lo hi using atIndex
  let pick : Fin (4*L) → ↥T := fun i => ⟨A i, memA i⟩
  have inj : Function.Injective pick := by
    intro i j eq
    have e : A i = A j := congrArg Subtype.val eq
    have li := lo i
    have ui := hi i
    have lj := lo j
    have uj := hi j
    rw [e] at li ui
    apply Fin.ext
    omega
  simpa [T] using Fintype.card_le_of_injective pick inj

lemma offset (D : Finset (ℕ × ℕ)) (R : ℕ) (rp : 0 < R) :
    ∃ u < R, R*(D.filter (exc R u)).card ≤ 2*D.card := by
  have count (z : ℕ × ℕ) : ((range R).filter (fun u => exc R u z)).card ≤ 2 := by
    have sub : (range R).filter (fun u => exc R u z) ⊆
        ({z.1%R, (z.1+z.2)%R} : Finset ℕ) := by
      intro u hu
      rcases (mem_filter.mp hu).2 with h | h
      · exact mem_insert.mpr (Or.inl h.symm)
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr h.symm))
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
  have total : ∑ u ∈ range R, (D.filter (exc R u)).card ≤ 2*D.card := by
    calc
      _ = ∑ u ∈ range R, ∑ z ∈ D, if exc R u z then (1 : ℕ) else 0 := by
        simp only [sum_boole, Nat.cast_id]
      _ = ∑ z ∈ D, ∑ u ∈ range R, if exc R u z then (1 : ℕ) else 0 := sum_comm
      _ ≤ ∑ _z ∈ D, 2 := by
        apply sum_le_sum
        intro z _
        simpa only [sum_boole, Nat.cast_id] using count z
      _ = 2*D.card := by simp [Nat.mul_comm]
  have bound : ∑ u ∈ range R, R*(D.filter (exc R u)).card ≤
      ∑ _u ∈ range R, 2*D.card := by
    rw [← Finset.mul_sum, sum_const, card_range, smul_eq_mul]
    exact Nat.mul_le_mul_left R total
  obtain ⟨u, hu, h⟩ := exists_le_of_sum_le ⟨0, mem_range.mpr rp⟩ bound
  exact ⟨u, mem_range.mp hu, h⟩

end GateWidth.Curve

namespace GateWidth.Curve
open Finset
open scoped Classical

private lemma nextResidue {m u : ℕ} (hu : u < m) (a : ℕ) :
    ∃ p, a ≤ p ∧ p < a+m ∧ p%m=u := by
  have hm := Nat.mod_add_div a m
  have hr := Nat.mod_lt a (by omega : 0 < m)
  by_cases side : a%m ≤ u
  · refine ⟨u+m*(a/m), by omega, by omega, ?_⟩
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
  refine ⟨u+m*(a/m+1), ?_, ?_, ?_⟩
  · rw [Nat.mul_succ]
    omega
  · rw [Nat.mul_succ]
    omega
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]

private lemma sizeH (R L s a : ℕ) : R ≤ H R L s a := by
  unfold H
  exact Nat.le_self_pow (by omega) _

lemma reach {R L s u : ℕ} (rp : 2 ≤ R) (ur : u < R) (a : ℕ) :
    ∃ p, a ≤ p ∧ p < a+H R L s a ∧ pulse R L s u p := by
  obtain ⟨p,ap,bd,hit⟩ := nextResidue (ur.trans_le (sizeH R L s a)) a
  refine ⟨p, ap, bd, ?_⟩
  have aq : a/L ≤ p/L := Nat.div_le_div_right ap
  have dv : H R L s p ∣ H R L s a := by
    unfold H
    exact (Nat.pow_dvd_pow_iff_le_right rp).mpr (by omega)
  unfold pulse
  rw [← Nat.mod_mod_of_dvd p dv, hit, Nat.mod_eq_of_lt (ur.trans_le (sizeH R L s p))]

private lemma pulseResidue {R L s u a : ℕ} (ur : u < R) (h : pulse R L s u a) :
    a%R=u := by
  have dv : R ∣ H R L s a := by
    unfold H
    have hpow : R^1 ∣ R^(1+s+(64-a/L)) := Nat.pow_dvd_pow R (by omega)
    simpa only [pow_one] using hpow
  unfold pulse at h
  rw [← Nat.mod_mod_of_dvd a dv, h, Nat.mod_eq_of_lt ur]

lemma good {R L s u a δ w : ℕ} (rp : 2 ≤ R) (lp : 0 < L) (ur : u<R)
    (lt : a < 64*L) (sz : H R L s a ≤ L) (slow : a+4*L ≤ w)
    (h : possible (pulse R L s u) a δ w) (ex : ¬ exc R u (a,δ)) :
    ∃ p, first (pulse R L s u) a p ∧ p < a+H R L s a ∧ p+δ ≤ w ∧
      R*(w-(p+δ)) ≤ H R L s a := by
  rcases h with ha | hd | ⟨p, hp, pw, nohit⟩
  · exact False.elim (ex (Or.inl (pulseResidue ur ha)))
  · exact False.elim (ex (Or.inr (pulseResidue ur hd)))
  refine ⟨p,hp,?_,pw,?_⟩
  · obtain ⟨q,aq,bd,hit⟩ := reach (L:=L) (s:=s) rp ur a
    have pq : p ≤ q := le_of_not_gt fun hq => hp.2.2 q aq hq hit
    exact lt_of_le_of_lt pq bd
  obtain ⟨q,aq,bd,hit⟩ := reach (L:=L) (s:=s) rp ur (p+δ)
  have wq : w ≤ q := le_of_not_gt fun hq => nohit q aq hq hit
  have ap : a ≤ p+δ := hp.1.trans (Nat.le_add_right _ _)
  have ord : a/L ≤ (p+δ)/L := Nat.div_le_div_right ap
  have down : H R L s (p+δ) ≤ H R L s a := by
    unfold H
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have far : a+L ≤ p+δ := by omega
  have adv : a/L + 1 ≤ (p+δ)/L := by
    rw [← Nat.add_div_right a lp]
    exact Nat.div_le_div_right far
  have row : a/L < 64 := (Nat.div_lt_iff_lt_mul lp).mpr lt
  calc
    R*(w-(p+δ)) ≤ R * H R L s (p+δ) := Nat.mul_le_mul_left R (by omega)
    _ ≤ H R L s a := by
      unfold H
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by omega)

lemma same {R L s u a b p q : ℕ} (lp : 0<L) (ab : a ≤ b) (row : a/L=b/L)
    (block : a/H R L s a=b/H R L s a)
    (side : (a%H R L s a ≤ u) ↔ (b%H R L s a ≤ u))
    (ha : first (pulse R L s u) a p) (hb : first (pulse R L s u) b q) : p=q := by
  have ap := ha.1
  have bq := hb.1
  have bp : b ≤ p := by
    by_contra! pb
    have low : a/L ≤ p/L := Nat.div_le_div_right ap
    have top : b < (a/L+1)*L := (Nat.div_lt_iff_lt_mul lp).mp (by omega)
    have high : p/L < a/L+1 := (Nat.div_lt_iff_lt_mul lp).mpr (pb.trans top)
    have eqH : H R L s p = H R L s a := by
      unfold H
      rw [show p/L = a/L by omega]
    have hit := ha.2.1
    unfold pulse at hit
    rw [eqH] at hit
    have left : a/H R L s a ≤ p/H R L s a := Nat.div_le_div_right ap
    have right : p/H R L s a ≤ b/H R L s a := Nat.div_le_div_right pb.le
    have mid : p/H R L s a = a/H R L s a := by omega
    have ma := Nat.mod_add_div a (H R L s a)
    have mp := Nat.mod_add_div p (H R L s a)
    have mb := Nat.mod_add_div b (H R L s a)
    rw [mid] at mp
    rw [← block] at mb
    have ub := side.mp (by omega)
    omega
  exact le_antisymm (le_of_not_gt fun hq => ha.2.2 q (ab.trans bq) hq hb.2.1)
    (le_of_not_gt fun hp => hb.2.2 p bp hp ha.2.1)

end GateWidth.Curve

namespace GateWidth.Curve
open Finset
open scoped Classical

lemma charge {L R J : ℕ} (rp : 16384*(J+1) ≤ R) (_lp : 0<L)
    (D : Finset (ℕ × ℕ)) (S : ℕ → Finset (ℕ × ℕ))
    (sub : ∀ i < J, S i ⊆ D) (sz : ∀ i < J, 3*L ≤ (S i).card)
    (pairBound : ∀ i j, i < j → j < J → R*(S i ∩ S j).card ≤ 6400*L) :
    J*L ≤ D.card := by
  have pos : 0 < R := by omega
  let U (j : ℕ) := (range j).biUnion S
  have overlap (j : ℕ) (hj : j < J) : (U j ∩ S j).card ≤ L := by
    let T (i : ℕ) := S i ∩ S j
    have hs : U j ∩ S j ⊆ (range j).biUnion T := by
      intro z hz
      obtain ⟨ha,hb⟩ := mem_inter.mp hz
      obtain ⟨i,hi,hz⟩ := mem_biUnion.mp ha
      exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hz,hb⟩⟩
    have cap : ∀ i ∈ range j, (T i).card ≤ 6400*L/R := by
      intro i hi
      apply (Nat.le_div_iff_mul_le pos).mpr
      rw [Nat.mul_comm]
      exact pairBound i j (mem_range.mp hi) hj
    refine (card_le_card hs).trans ((card_biUnion_le_card_mul _ T _ cap).trans ?_)
    rw [card_range]
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      R * (j * (6400*L/R)) = j * (6400*L/R * R) := by ring
      _ ≤ j * (6400*L) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = (6400*j) * L := by ring
      _ ≤ R * L := Nat.mul_le_mul_right _ (by omega)
  have grow : ∀ j ≤ J, j*L ≤ (U j).card := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have lt : j < J := hj
      have old := ih lt.le
      have large := sz j lt
      have small := overlap j lt
      have eq := card_union_add_card_inter (U j) (S j)
      have step : U (j+1) = U j ∪ S j := by
        unfold U
        rw [range_add_one,biUnion_insert,union_comm]
      rw [Nat.succ_mul,step]
      omega
  refine (grow J le_rfl).trans (card_le_card ?_)
  intro z hz
  obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
  exact sub i (mem_range.mp hi) hz

lemma crowded {L R h u r : ℕ} (lp : 0<L) (hp : 0<h) (hl : h ≤ L)
    (dvd : h ∣ L) (rh : R ≤ h) (rp : 0<R) (S : Finset ℕ)
    (row : ∀ a ∈ S, a/L=r)
    (diam : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → a/h=b/h → ((a%h ≤ u) ↔ (b%h ≤ u)) →
      R*(b-a) ≤ 24*h) : R*S.card ≤ 100*L := by
  let t := L/h
  have ht : h*t = L := Nat.mul_div_cancel' dvd
  have tp : 0 < t := by
    change 1 ≤ L/h
    rw [Nat.le_div_iff_mul_le hp,one_mul]
    exact hl
  let I := Ico (r*t) (r*t+t)
  let B (i : ℕ) := S.filter fun a => a/h = i
  have cov : S ⊆ I.biUnion B := by
    intro a ha
    have hq : a/h/t = r := by rw [Nat.div_div_eq_div_mul,ht,row a ha]
    have lo : r*t ≤ a/h := (Nat.le_div_iff_mul_le tp).mp hq.ge
    have hi := Nat.lt_mul_div_succ (a/h) tp
    rw [hq,Nat.mul_add,Nat.mul_one,Nat.mul_comm t r] at hi
    exact mem_biUnion.mpr ⟨a/h,mem_Ico.mpr ⟨lo,hi⟩,mem_filter.mpr ⟨ha,rfl⟩⟩
  have bound (i : ℕ) (_ : i ∈ I) : (B i).card ≤ 50*h/R := by
    have one (T : Finset ℕ) (sub : T ⊆ B i)
        (same : ∀ a ∈ T, ∀ b ∈ T, (a%h ≤ u) ↔ (b%h ≤ u)) :
        T.card ≤ 24*h/R+1 := by
      by_cases ne : T.Nonempty
      · let a := T.min' ne
        have ha : a ∈ T := min'_mem T ne
        obtain ⟨hsa,hia⟩ := mem_filter.mp (sub ha)
        have cover : T ⊆ Icc a (a+24*h/R) := by
          intro b hb
          obtain ⟨hsb,hib⟩ := mem_filter.mp (sub hb)
          have ab : a ≤ b := min'_le T b hb
          have hd := diam a hsa b hsb ab (hia.trans hib.symm) (same a ha b hb)
          have hd' : b-a ≤ 24*h/R := (Nat.le_div_iff_mul_le rp).mpr
            (by rw [Nat.mul_comm]; exact hd)
          exact mem_Icc.mpr ⟨ab,by omega⟩
        refine (card_le_card cover).trans ?_
        rw [Nat.card_Icc]
        rw [Nat.add_assoc,Nat.add_sub_cancel_left]
      rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
      exact Nat.zero_le _
    let A := (B i).filter fun a => a%h ≤ u
    let C := (B i).filter fun a => u < a%h
    have ha : A.card ≤ 24*h/R+1 := by
      refine one A (filter_subset _ _) ?_
      intro a h₁ b h₂
      exact iff_of_true (mem_filter.mp h₁).2 (mem_filter.mp h₂).2
    have hc : C.card ≤ 24*h/R+1 := by
      refine one C (filter_subset _ _) ?_
      intro a h₁ b h₂
      exact iff_of_false (not_le.mpr (mem_filter.mp h₁).2) (not_le.mpr (mem_filter.mp h₂).2)
    have allB : B i ⊆ A ∪ C := by
      intro a ha
      rcases le_or_gt (a%h) u with h₁|h₁
      · exact mem_union_left C (mem_filter.mpr ⟨ha,h₁⟩)
      exact mem_union_right A (mem_filter.mpr ⟨ha,h₁⟩)
    have size := (card_le_card allB).trans (card_union_le A C)
    have total : (B i).card ≤ (24*h/R+1)+(24*h/R+1) := size.trans (Nat.add_le_add ha hc)
    apply (Nat.le_div_iff_mul_le rp).mpr
    refine (Nat.mul_le_mul_right R total).trans ?_
    rw [Nat.add_mul,Nat.add_mul,one_mul]
    have cap := Nat.div_mul_le_self (24*h) R
    omega
  have size := (card_le_card cov).trans (card_biUnion_le_card_mul I B _ bound)
  have ic : I.card = t := by simp [I,Nat.card_Ico]
  rw [ic] at size
  calc
    R*S.card ≤ R*(t*(50*h/R)) := Nat.mul_le_mul_left R size
    _ = t*(50*h/R*R) := by ring
    _ ≤ t*(50*h) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = 50*(h*t) := by ring
    _ ≤ 100*L := by rw [ht]; omega

end GateWidth.Curve

namespace GateWidth.Curve
open Finset
open scoped Classical

set_option maxHeartbeats 2200000

variable {L R J s i j u a b : ℕ} {w δ : ℕ → ℕ} {D : Finset (ℕ × ℕ)}

noncomputable def used (R L u : ℕ) (w δ : ℕ → ℕ) :=
  ((range (64*L)).filter (fun a => contact L w a ∧ ¬exc R u (a,δ a))).image
    (fun a => (a,δ a))

lemma inUsed {a h : ℕ} :
    (a,h) ∈ used R L u w δ ↔ contact L w a ∧ ¬exc R u (a,δ a) ∧ δ a=h := by
  unfold used
  constructor
  · intro mem
    obtain ⟨z,hz,eq⟩ := mem_image.mp mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨(mem_filter.mp hz).2.1,(mem_filter.mp hz).2.2,rfl⟩
  · rintro ⟨hc,he,rfl⟩
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_range.mpr hc.1,hc,he⟩,rfl⟩

structure Path (L R s u : ℕ) (D : Finset (ℕ × ℕ)) (w δ : ℕ → ℕ) : Prop where
  rises : Monotone w
  start : 16*L ≤ w 0
  stop : w (64*L) ≤ 66*L
  data : ∀ a < 64*L, (a,δ a) ∈ D ∧ (w a = a ∨ possible (pulse R L s u) a (δ a) (w a))

lemma Path.sub (q : Path L R s u D w δ) : used R L u w δ ⊆ D := by
  rintro ⟨a,h⟩ ha
  obtain ⟨c,_,eq⟩ := inUsed.mp ha
  rw [←eq]
  exact (q.data a c.1).1

lemma Path.size (q : Path L R s u D w δ) (few : (D.filter (exc R u)).card ≤ L) :
    3*L ≤ (used R L u w δ).card := by
  let X := (range (64*L)).filter (contact L w)
  let f := fun a => (a,δ a)
  have inj : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have sub : X.image f ⊆ used R L u w δ ∪ D.filter (exc R u) := by
    intro z hz
    obtain ⟨a,ma,rfl⟩ := mem_image.mp hz
    have c := (mem_filter.mp ma).2
    by_cases ha : exc R u (a,δ a)
    · exact mem_union_right _ (mem_filter.mpr ⟨(q.data a c.1).1,ha⟩)
    exact mem_union_left _ (inUsed.mpr ⟨c,ha,rfl⟩)
  have ub := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_of_injective _ inj] at ub
  have lb : 4*L ≤ X.card := contacts q.rises q.start q.stop
  omega

lemma periodDiv (div : R^(J+65) ∣ L) (sj : s<J) (r : ℕ) :
    R^(1+s+(64-r)) ∣ L := dvd_trans (Nat.pow_dvd_pow R (by omega)) div

lemma Path.near (q : Path L R s u D w δ) (rp : 2 ≤ R) (lp : 0 < L) (ur : u < R)
    (div : R^(J+65) ∣ L) (sj : s<J) (ha : (a,δ a) ∈ used R L u w δ) :
    ∃ p, first (pulse R L s u) a p ∧ p < a+H R L s a ∧ p+δ a ≤ w a ∧
      R*(w a-(p+δ a)) ≤ H R L s a := by
  obtain ⟨c,ne,_⟩ := inUsed.mp ha
  have h := (q.data a c.1).2
  have slow := c.2.1
  exact good rp lp ur c.1 (Nat.le_of_dvd lp (periodDiv div sj (a/L))) slow
    (h.resolve_left (by omega)) ne

lemma Path.tight (q : Path L R s u D w δ) (rp : 2 ≤ R) (lp : 0 < L) (ur : u < R)
    (div : R^(J+65) ∣ L) (sj : s<J) (ha : (a,δ a) ∈ used R L u w δ) :
    a+δ a ≤ w a ∧ w a ≤ a+δ a+2*H R L s a := by
  obtain ⟨p,h,g,le,err⟩ := q.near rp lp ur div sj ha
  have := h.1
  have := le_trans (Nat.le_mul_of_pos_left _ (by omega : 0<R)) err
  omega

lemma Path.within (q : Path L R s u D w δ) (rp : 2 ≤ R) (lp : 0 < L) (ur : u < R)
    (div : R^(J+65) ∣ L) (sj : s<J)
    (ha : (a,δ a) ∈ used R L u w δ) (hb : (b,δ b) ∈ used R L u w δ)
    (ab : a ≤ b) (row : a/L=b/L) (block : a/H R L s a=b/H R L s a)
    (side : (a%H R L s a ≤ u) ↔ (b%H R L s a ≤ u)) :
    R*δ a ≤ R*δ b + H R L s a := by
  obtain ⟨p,h,_,le,_⟩ := q.near rp lp ur div sj ha
  obtain ⟨p',h',_,_,err⟩ := q.near rp lp ur div sj hb
  have eq := same lp ab row block side h h'
  have x : p+δ a ≤ w b := le.trans (q.rises ab)
  have y : δ a ≤ δ b+(w b-(p'+δ b)) := by omega
  have z := Nat.mul_le_mul_left R y
  rw [Nat.mul_add] at z
  rw [show H R L s b=H R L s a by unfold H; rw [row]] at err
  omega

variable {v ε : ℕ → ℕ}

lemma diameter (rp : 2 ≤ R) (lp : 0 < L) (ur : u < R)
    (div : R^(J+65) ∣ L) (ij : i<j) (jj : j<J)
    (q : Path L R i u D w δ) (q' : Path L R j u D v ε)
    (ha : (a,δ a) ∈ used R L u w δ ∩ used R L u v ε)
    (hb : (b,δ b) ∈ used R L u w δ ∩ used R L u v ε)
    (ab : a ≤ b) (row : a/L=b/L) (block : a/H R L j a=b/H R L j a)
    (side : (a%H R L j a ≤ u) ↔ (b%H R L j a ≤ u)) :
    R*(b-a) ≤ 24*H R L j a := by
  rcases ab.eq_or_lt with e|lt
  · subst b
    simp
  obtain ⟨a₁,a₂⟩ := mem_inter.mp ha
  obtain ⟨b₁,b₂⟩ := mem_inter.mp hb
  have ea := (inUsed.mp a₂).2.2
  have eb := (inUsed.mp b₂).2.2
  have localBound := q'.within rp lp ur div jj (a:=a) (b:=b)
    (by rw [ea]; exact a₂) (by rw [eb]; exact b₂) ab row block side
  rw [ea,eb] at localBound
  have ca := (inUsed.mp a₁).1
  have cb := (inUsed.mp b₁).1
  have slope := ca.2.2 b lt cb.1.le
  have ta := q.tight rp lp ur div (lt_trans ij jj) a₁
  have tb := q.tight rp lp ur div (lt_trans ij jj) b₁
  have x : b-a+8*δ b ≤ 8*δ a+16*H R L i a := by omega
  have y := Nat.mul_le_mul_left R x
  rw [Nat.mul_add,Nat.mul_add R (8*_),Nat.mul_left_comm R 8,
    Nat.mul_left_comm R 8,Nat.mul_left_comm R 16] at y
  have gap : R*H R L i a ≤ H R L j a := by
    unfold H
    rw [←pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by omega)
  omega

end GateWidth.Curve

namespace GateWidth.Curve
open Finset
open scoped Classical
set_option maxHeartbeats 2200000

lemma division {S : Finset ℕ} {N L : ℕ}
    (h : ∀ a ∈ S, a/L < N) :
    S ⊆ (range N).biUnion (fun r => S.filter (fun a => a/L=r)) := by
  intro a ha
  exact mem_biUnion.mpr ⟨a/L,mem_range.mpr (h a ha),mem_filter.mpr ⟨ha,rfl⟩⟩

lemma tabulate {S : Finset ℕ} {N L R : ℕ}
    (h : ∀ a ∈ S, a/L < N)
    (parts : ∀ r : ℕ, R*(S.filter (fun a => a/L=r)).card ≤ 100*L) :
    R*S.card ≤ N*(100*L) := by
  have k := Nat.mul_le_mul_left R ((card_le_card (division h)).trans card_biUnion_le)
  rw [Finset.mul_sum] at k
  refine k.trans ((sum_le_sum (s:=range N) (fun r _ => parts r)).trans ?_)
  simp only [sum_const,card_range,smul_eq_mul]
  exact le_rfl

lemma overlap {L R J i j u : ℕ} {w δ v ε : ℕ → ℕ} {D : Finset (ℕ × ℕ)}
    (rp : 2 ≤ R) (lp : 0 < L) (ur : u < R)
    (div : R^(J+65) ∣ L) (ij : i<j) (jj : j<J)
    (q : Path L R i u D w δ) (q' : Path L R j u D v ε) :
    R*(used R L u w δ ∩ used R L u v ε).card ≤ 6400*L := by
  let U := used R L u w δ ∩ used R L u v ε
  let S := U.image Prod.fst
  have inside (a : ℕ) (ha : a ∈ S) : (a,δ a) ∈ U := by
    obtain ⟨⟨b,t⟩,z,rfl⟩ := mem_image.mp ha
    have eq := (inUsed.mp (mem_inter.mp z).1).2.2
    change (b,δ b) ∈ U
    rwa [eq]
  have inj : Set.InjOn Prod.fst (↑U : Set (ℕ × ℕ)) := by
    rintro ⟨a,s⟩ ha ⟨b,t⟩ hb (h : a=b)
    subst b
    have e := (inUsed.mp (mem_inter.mp ha).1).2.2
    have e' := (inUsed.mp (mem_inter.mp hb).1).2.2
    rw [←e,←e']
  have sz : S.card = U.card := card_image_of_injOn inj
  let V := fun r => S.filter (fun a => a/L=r)
  have cov : ∀ a ∈ S, a/L < 64 := by
    intro a ha
    have lt := (inUsed.mp (mem_inter.mp (inside a ha)).1).1.1
    exact (Nat.div_lt_iff_lt_mul lp).mpr lt
  have row (r : ℕ) : R*(V r).card ≤ 100*L := by
    let h := R^(1+j+(64-r))
    have dvd : h ∣ L := periodDiv div jj r
    have rh : R ≤ h := Nat.le_self_pow (by omega) _
    refine crowded (r:=r) (h:=h) (u:=u) lp (by omega) (Nat.le_of_dvd lp dvd) dvd rh
      (by omega) (V r) (fun _ m => (mem_filter.mp m).2) ?_
    intro a ha b hb ab block side
    obtain ⟨sa,ea⟩ := mem_filter.mp ha
    obtain ⟨sb,eb⟩ := mem_filter.mp hb
    have he : H R L j a=h := by unfold H h; rw [ea]
    rw [←he] at block side ⊢
    exact diameter rp lp ur div ij jj q q' (inside a sa) (inside b sb) ab
      (ea.trans eb.symm) block side
  change R*U.card ≤ _
  rw [←sz]
  exact (tabulate (R:=R) cov row).trans (by omega)

end GateWidth.Curve

open GateWidth.Curve in
theorem op_3013_monotone_probe_cost (J R L : ℕ) (rp : 16384*(J+1) ≤ R)
    (lp : 0 < L) (div : R^(J+65) ∣ L) (D : Finset (ℕ × ℕ))
    (works : interpolate L D) : J*L ≤ D.card := by
  classical
  by_contra! small
  have two : 2 ≤ R := by omega
  obtain ⟨u,ur,ex⟩ := offset D R (by omega)
  have few : (D.filter (exc R u)).card ≤ L := by
    have pr := Nat.mul_le_mul_right L (show 2*J≤R by omega)
    rw [Nat.mul_assoc] at pr
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<R)
    exact ex.trans (by omega)
  have paths (s : ℕ) : ∃ w δ, Path L R s u D w δ := by
    have unbounded (a : ℕ) : ∃ p, a ≤ p ∧ pulse R L s u p := by
      obtain ⟨p,x,_,z⟩ := reach (L:=L) (s:=s) two ur a
      exact ⟨p,x,z⟩
    obtain ⟨w,δ,a,b,c,d⟩ := works _ unbounded
    exact ⟨w,δ,a,b,c,d⟩
  choose w δ ok using paths
  exact small.not_ge (charge rp lp D (fun i => used R L u (w i) (δ i))
    (fun i _ => (ok i).sub) (fun i _ => (ok i).size few)
    (fun i j ij jj => overlap two lp ur div ij jj (ok i) (ok j)))
