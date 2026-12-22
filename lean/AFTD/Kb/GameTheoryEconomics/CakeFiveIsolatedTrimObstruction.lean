import AFTD.Prelude

/-!
# cake_five_isolated_trim_obstruction

Topic: fair_division   Node: 97a77558b5dc

Provenance: original. Related work: Restriction of the initial trimming approach of arXiv:2611.30002 to a single core followed by one separate interval per slot. OP-4191, experiment 74018. The restriction is on a proposed route, not on the question itself.

On the cake [0,503], for agents i in Fin 5 let V i a b equal b minus a minus the sum over j in Fin 5 other than i and i+2 modulo 5 of max(0, min(b,100j+51)-max(a,100j+50)). For every cutter c, permutation e of Fin 5 assigning slot e(i) to agent i, q from naturals to reals and real arrays L,R,B,E indexed by Fin 5, the following conditions are inconsistent. The cuts q(0)=0 through q(5)=503 give V c q(j) q(j+1)=100 at every j=0,...,4. Each primary interval satisfies q(j) ≤ L(j) ≤ R(j) ≤ q(j+1), with at least one primary filling its whole slot. For all i,j either E(i) ≤ L(j) or R(j) ≤ B(i), and 0 ≤ B(i) ≤ E(i) ≤ 503 for each i. For every x in [0,503], the sum over j of min(x,R(j))-min(x,L(j)) plus the sum over j of min(x,E(j))-min(x,B(j)) equals x. Finally every agent i values its own primary [L(e(i)),R(e(i))] at least as much as every slot j's primary under V i, and the same comparisons hold after adding to each slot j the value V i B(j) E(j).
-/

namespace CakeGaps
open Finset
abbrev I := Fin 5

noncomputable def cost (i j : I) : ℝ :=
  if j=i ∨ j=i+2 then 0 else 1

noncomputable def mark (j : I) : ℝ := 100*(j.val:ℝ)+50

noncomputable def worth (i : I) (a b : ℝ) : ℝ :=
  b-a - ∑ j : I, cost i j * max 0 (min b (mark j+1) - max a (mark j))

lemma cn (i j : I) : 0 ≤ cost i j := by unfold cost; split <;> norm_num

lemma short (i : I) (a b : ℝ) : b-a-5 ≤ worth i a b ∧ worth i a b ≤ b-a := by
  have low (j : I) : 0 ≤ cost i j * max 0 (min b (mark j+1)-max a (mark j)) :=
    mul_nonneg (cn _ _) (le_max_left _ _)
  have hi (j : I) : cost i j * max 0 (min b (mark j+1)-max a (mark j)) ≤ 1 := by
    unfold cost
    split
    · norm_num
    rw [one_mul]
    exact max_le zero_le_one (by linarith [min_le_right b (mark j+1),le_max_right a (mark j)])
  unfold worth
  exact ⟨sub_le_sub_left (by simpa [I] using sum_le_sum (s:=univ) (fun j _ => hi j)) _,
    sub_le_self _ (sum_nonneg (fun j _ => low j))⟩

lemma hit {j : I} {a b : ℝ} (l : 100*(j.val:ℝ) ≤ a) (r : b ≤ 100*(j.val:ℝ)+103)
    (len : 95 ≤ b-a) : a ≤ mark j ∧ mark j+1 ≤ b := by
  unfold mark
  constructor <;> linarith

lemma slot (i j : I) (a b : ℝ) (l : 100*(j.val:ℝ) ≤ a)
    (r : b ≤ 100*(j.val:ℝ)+103) (len : 95 ≤ b-a) : worth i a b = b-a-cost i j := by
  unfold worth
  rw [sum_eq_single j]
  · obtain ⟨e,f⟩ := hit l r len
    rw [min_eq_right f,max_eq_right e]
    ring_nf
    norm_num
  · intro k _ h
    have hh : min b (mark k+1) ≤ max a (mark k) := by
      rcases lt_or_gt_of_ne h with t|t
      · have v : (k.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show k.val+1 ≤ j.val from t)
        exact (min_le_right _ _).trans (le_trans (by unfold mark; linarith : mark k+1 ≤ a) (le_max_left _ _))
      have v : (j.val:ℝ)+1 ≤ k.val := by exact_mod_cast (show j.val+1 ≤ k.val from t)
      exact (min_le_left _ _).trans (le_trans (by unfold mark; linarith : b ≤ mark k) (le_max_right _ _))
    rw [max_eq_left (sub_nonpos.mpr hh),mul_zero]
  · simp

lemma bounds (q : ℕ → ℝ) (q0 : q 0=0) (q5 : q 5=503)
    (low : ∀ i : I, 100 ≤ q (i.val+1)-q i.val) (j : ℕ) (hj : j ≤ 5) :
    100*(j:ℝ) ≤ q j ∧ q j ≤ 100*(j:ℝ)+3 := by
  have mono : MonotoneOn (fun k : ℕ => q k - 100*(k:ℝ)) (Set.Iic 5) := by
    intro a _ b hb hab
    induction b,hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih =>
      have h : b < 5 := hb
      have e := low ⟨b,h⟩
      simp only at e
      have w := ih (show b ≤ 5 by omega)
      dsimp only at w ⊢
      push_cast
      linarith
  have a := mono (show 0 ≤ 5 by decide) hj (Nat.zero_le j)
  have b := mono hj (show 5 ≤ 5 by decide) hj
  norm_num [q0,q5] at a b
  constructor <;> linarith

lemma uniform (e : Equiv.Perm I) (m : I → ℝ)
    (h : ∀ i j : I, m j - cost i j ≤ m (e i) - cost i (e i)) :
    ∀ i j, m i = m j := by
  have le (i : I) : m i ≤ m (e i) - cost i (e i) := by simpa [cost] using h i i
  have mn (i : I) : m i ≤ m (e i) := (le i).trans (sub_le_self _ (cn _ _))
  have eq : ∀ i, m i = m (e i) := by
    have z : (∑ i, (m (e i) - m i)) = 0 := by rw [sum_sub_distrib,Equiv.sum_comp e m,sub_self]
    exact fun i => (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun j _ =>
      sub_nonneg.mpr (mn j))).mp z i (mem_univ _))).symm
  have step (i : I) : m (i+2) ≤ m i := by
    have w : m (i+2) ≤ m (e i) - cost i (e i) := by simpa [cost] using h i (i+2)
    exact (w.trans (sub_le_self _ (cn _ _))).trans_eq (eq i).symm
  have a : m 2 ≤ m 0 := step 0
  have b : m 4 ≤ m 2 := step 2
  have c : m 1 ≤ m 4 := step 4
  have d : m 3 ≤ m 1 := step 1
  have f : m 0 ≤ m 3 := step 3
  have t : ∀ i : I, m i = m 0 := by
    intro i
    fin_cases i
    · rfl
    · change m 1 = m 0
      linarith only [a,b,c,d,f]
    · change m 2 = m 0
      linarith only [a,b,c,d,f]
    · change m 3 = m 0
      linarith only [a,b,c,d,f]
    · change m 4 = m 0
      linarith only [a,b,c,d,f]
  exact fun i j => (t i).trans (t j).symm

lemma offset (c : I) (q : ℕ → ℝ) (q0 : q 0 = 0)
    (lengths : ∀ j : I, q (j.val+1) - q j.val = 100 + cost c j) :
    ∃ j : I, cost c j = 0 ∧
      (q j.val = 100*(j.val:ℝ)+1 ∨ q j.val = 100*(j.val:ℝ)+2) := by
  have a := lengths 0
  have b := lengths 1
  have e := lengths 2
  fin_cases c
  · refine ⟨2,by simp (config := {decide := true}) [cost],Or.inl ?_⟩
    simp (config := {decide := true}) [cost] at a b ⊢
    norm_num at a b ⊢
    linarith
  · refine ⟨1,by simp [cost],Or.inl ?_⟩
    simp (config := {decide := true}) [cost] at a ⊢
    norm_num at a ⊢
    linarith
  · refine ⟨2,by simp (config := {decide := true}) [cost],Or.inr ?_⟩
    simp (config := {decide := true}) [cost] at a b ⊢
    norm_num at a b ⊢
    linarith
  · refine ⟨3,by simp (config := {decide := true}) [cost],Or.inr ?_⟩
    simp (config := {decide := true}) [cost] at a b e ⊢
    norm_num at a b e ⊢
    linarith
  · refine ⟨1,by simp (config := {decide := true}) [cost],Or.inl ?_⟩
    simp (config := {decide := true}) [cost] at a ⊢
    norm_num at a ⊢
    linarith

lemma prefixLength (x d : ℝ) (hd : 0 ≤ d) (l r : I → ℝ)
    (len : ∀ j, r j-l j=d)
    (apart : ∀ j, r j ≤ x ∨ x ≤ l j) :
    ∃ k : ℕ, k ≤ 5 ∧ ∑ j, (min x (r j) - min x (l j)) = (k:ℝ)*d := by
  classical
  refine ⟨(univ.filter fun j => r j ≤ x).card, (card_le_univ _).trans (by simp [I]),?_⟩
  calc
    _ = ∑ j : I, if r j ≤ x then d else 0 := by
      apply sum_congr rfl
      intro j _
      split
      · rename_i h
        rw [min_eq_right h,min_eq_right (by linarith [len j]),len j]
      · rename_i h
        rw [min_eq_left (le_of_not_ge h),min_eq_left ((apart j).resolve_left h),sub_self]
    _ = _ := by rw [←sum_filter,sum_const,nsmul_eq_mul]

lemma grid (x : ℝ) (L R B E : I → ℝ) (j : I)
    (m : ∀ i, R i-L i=100) (b : ∀ i, E i-B i=3/5)
    (ma : ∀ i, R i ≤ x ∨ x ≤ L i) (ba : ∀ i, E i ≤ x ∨ x ≤ B i)
    (cv : (∑ i, (min x (R i) - min x (L i))) +
        (∑ i, (min x (E i) - min x (B i))) = x)
    (bad : x = 100*(j.val:ℝ)+1 ∨ x = 100*(j.val:ℝ)+2) : False := by
  obtain ⟨s,hs,es⟩ := prefixLength x 100 (by norm_num) L R m ma
  obtain ⟨t,ht,et⟩ := prefixLength x (3/5) (by norm_num) B E b ba
  rw [es,et] at cv
  have eq : 500*s+3*t = 500*j.val+5 ∨ 500*s+3*t = 500*j.val+10 := by
    rcases bad with h|h
    · left
      exact_mod_cast (show (500:ℝ)*s+3*t = 500*(j.val:ℝ)+5 by linarith)
    right
    exact_mod_cast (show (500:ℝ)*s+3*t = 500*(j.val:ℝ)+10 by linarith)
  omega

lemma impossible (c : I) (e : Equiv.Perm I) (q : ℕ → ℝ) (L R B E : I → ℝ)
    (q0 : q 0=0) (q5 : q 5=503)
    (base : ∀ j : I, worth c (q j.val) (q (j.val+1)) = 100)
    (inside : ∀ j : I, q j.val ≤ L j ∧ L j ≤ R j ∧ R j ≤ q (j.val+1))
    (full : ∃ j : I, L j=q j.val ∧ R j=q (j.val+1))
    (apart : ∀ i j, E i ≤ L j ∨ R j ≤ B i)
    (cover : ∀ x : ℝ, 0 ≤ x → x ≤ 503 →
      (∑ i, (min x (R i) - min x (L i))) + (∑ i, (min x (E i) - min x (B i))) = x)
    (inb : ∀ i, 0 ≤ B i ∧ B i ≤ E i ∧ E i ≤ 503)
    (core : ∀ i j, worth i (L j) (R j) ≤ worth i (L (e i)) (R (e i)))
    (endgame : ∀ i j, worth i (L j) (R j) + worth i (B j) (E j) ≤
      worth i (L (e i)) (R (e i)) + worth i (B (e i)) (E (e i))) : False := by
  have low (j : I) : 100 ≤ q (j.val+1) - q j.val :=
    (base j).symm.le.trans (short _ _ _).2
  have bd := bounds q q0 q5 low
  have left (j : I) := (bd j.val j.isLt.le).1
  have right (j : I) : q (j.val+1) ≤ 100*(j.val:ℝ)+103 := by
    have h := (bd (j.val+1) j.isLt).2
    push_cast at h
    linarith
  have lengths (j : I) : q (j.val+1) - q j.val = 100 + cost c j := by
    have a := slot c j _ _ (left j) (right j) (by linarith [low j])
    linarith [base j]
  obtain ⟨u,hu,gu⟩ := full
  have big (j : I) : 95 ≤ R j - L j := by
    obtain ⟨i,rfl⟩ := e.surjective j
    have t := core i u
    rw [hu,gu] at t
    linarith [(short i (q u.val) (q (u.val+1))).1, low u, (short i (L (e i)) (R (e i))).2]
  have lo (j) := (left j).trans (inside j).1
  have hi (j) := (inside j).2.2.trans (right j)
  have body (i j) := slot i j _ _ (lo j) (hi j) (big j)
  have extra (i j) : worth i (B j) (E j) = E j - B j := by
    unfold worth
    rw [sum_eq_zero,sub_zero]
    intro k _
    obtain ⟨h,g⟩ := hit (lo k) (hi k) (big k)
    have a : min (E j) (mark k+1) ≤ max (B j) (mark k) := by
      rcases apart j k with f|f
      · exact (min_le_left _ _).trans ((f.trans h).trans (le_max_right _ _))
      exact (min_le_right _ _).trans ((g.trans f).trans (le_max_left _ _))
    rw [max_eq_left (sub_nonpos.mpr a),mul_zero]
  have un := uniform e (fun j => R j - L j) (by simpa only [body] using core)
  have tot := uniform e (fun j => R j - L j + (E j - B j)) (by
    intro i j
    have a := endgame i j
    rw [body,body,extra,extra] at a

    linarith only [a])
  have m (i) : R i - L i=100 := by
    have a := un i c
    have b := un i u
    have z : cost c c = 0 := by simp [cost]
    have y := lengths c
    have v := lengths u
    rw [hu,gu] at b

    linarith [cn c u,(inside c).1,(inside c).2.2]
  have b (i) : E i - B i = 3/5 := by
    have e0 (j) : E j - B j = E i - B i := by
      have h := tot j i

      linarith only [h,m j,m i]
    have all := cover 503 (by norm_num) le_rfl
    have r (j) : R j ≤ 503 := by
      have h : (j.val:ℝ) ≤ 4 := by exact_mod_cast (show j.val ≤ 4 by omega)
      linarith [hi j]
    simp_rw [fun j => min_eq_right (r j),fun j => min_eq_right ((inside j).2.1.trans (r j)),
      fun j => min_eq_right (inb j).2.2,
      fun j => min_eq_right ((inb j).2.1.trans (inb j).2.2),m] at all
    have t : (∑ j, (E j-B j)) = ∑ _j : I, (E i-B i) := sum_congr rfl (fun j _ => e0 j)
    rw [t] at all
    norm_num [I] at all
    linarith
  obtain ⟨j,hj,vj⟩ := offset c q q0 lengths
  have qL : L j = q j.val := by linarith [lengths j,m j,(inside j).1,(inside j).2.2]
  have qin : 0 ≤ q j.val ∧ q j.val ≤ 503 := by
    have h : (j.val:ℝ) ≤ 4 := by exact_mod_cast (show j.val ≤ 4 by omega)
    constructor <;> linarith [left j,right j,low j,Nat.cast_nonneg (α:=ℝ) j.val]
  apply grid (q j.val) L R B E j m b _ _ (cover _ qin.1 qin.2) vj
  · intro i
    rcases lt_or_ge i j with a|a
    · left
      have h : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from a)
      have mono : q (i.val+1) ≤ q j.val := by
        rcases eq_or_lt_of_le (show i.val+1 ≤ j.val from a) with g|g
        · rw [g]
        have t : (i.val:ℝ)+2 ≤ j.val := by exact_mod_cast (show i.val+2 ≤ j.val from g)
        linarith [right i,left j]
      exact (inside i).2.2.trans mono
    right
    rcases eq_or_lt_of_le a with rfl|t
    · exact qL.ge
    have b' : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from t)
    linarith [lo i,low j,right j]
  · intro i
    rcases apart i j with f|f
    · left; rw [←qL]; exact f
    right
    exact (inside j).1.trans ((inside j).2.1.trans f)
end CakeGaps

theorem cake_five_isolated_trim_obstruction :
    let V := fun (i : Fin 5) (a b : ℝ) => b-a - ∑ j : Fin 5,
      (if j=i ∨ j=i+2 then (0:ℝ) else 1) *
        max 0 (min b (100*(j.val:ℝ)+50+1) - max a (100*(j.val:ℝ)+50))
    ∀ (c : Fin 5) (e : Equiv.Perm (Fin 5)) (q : ℕ → ℝ) (L R B E : Fin 5 → ℝ),
    q 0=0 → q 5=503 →
    (∀ j : Fin 5, V c (q j.val) (q (j.val+1)) = 100) →
    (∀ j : Fin 5, q j.val ≤ L j ∧ L j ≤ R j ∧ R j ≤ q (j.val+1)) →
    (∃ j : Fin 5, L j=q j.val ∧ R j=q (j.val+1)) →
    (∀ i j, E i ≤ L j ∨ R j ≤ B i) →
    (∀ x : ℝ, 0 ≤ x → x ≤ 503 →
      (∑ i, (min x (R i) - min x (L i))) + (∑ i, (min x (E i) - min x (B i))) = x) →
    (∀ i, 0 ≤ B i ∧ B i ≤ E i ∧ E i ≤ 503) →
    (∀ i j, V i (L j) (R j) ≤ V i (L (e i)) (R (e i))) →
    (∀ i j, V i (L j) (R j) + V i (B j) (E j) ≤
      V i (L (e i)) (R (e i)) + V i (B (e i)) (E (e i))) → False := by
  exact CakeGaps.impossible
