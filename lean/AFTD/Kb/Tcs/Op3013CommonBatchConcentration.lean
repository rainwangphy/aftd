import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013ReverseBatches
import AFTD.Kb.Tcs.Op3013AlternatingGapConcentration
import AFTD.Kb.Tcs.Op3013BlockConcentration
import AFTD.Kb.Tcs.Op3013ConsecutiveWindowRule
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover

/-!
# op_3013_common_batch_concentration

Topic: automata   Node: 1a06ad4df432

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. IN-3245, experiment 87538. Combines op_3013_reverse_batches, the blank window of op_3013_block_concentration and the counting argument of op_3013_skew_marker_reduction.

In a terminal interval [A,R) of K blocks of B letters with R=n−2B−1, prescribe a nonempty set S of batch sizes between 1 and L with KL≤2B. With a marker in [R,R+e−B), a final miss, 3B+1 spare suffix steps and 2B+1<e≤min(E,R−A), a family of at most |S|KLB+20(E+1) admissible factors forces the following for every positive integer C. Except at most |S|e(C+1) sites i of [A,R), the first marker p from i starts an interval [p,q) ending by R+e with a positive number of markers divisible by every member of S and p−i>C(q−p).
-/

namespace GateWidth.Convoy
open GateWidth.Batches GateWidth.Alternate Finset
open scoped Classical
set_option maxHeartbeats 1800000

variable {α : Type} {A B K R n d Q H u j i c s p q k m e r D T x E C : ℕ}
    {f : ℕ → α → ℕ} {z : ℕ → Bool} {t : α → ℕ} {b : α → Bool} {w : List α}
    {S : Finset ℕ}

def num (z : ℕ → Bool) (i T : ℕ) := ((Ico i T).filter fun j => z j=true).card

lemma glue (z : ℕ → Bool) (h : p ≤ q) (l : q ≤ T) :
    num z p T = num z p q + num z q T := by
  unfold num
  rw [← Ico_union_Ico_eq_Ico h l,filter_union,card_union_of_disjoint]
  exact Disjoint.mono (filter_subset _ _) (filter_subset _ _)
    (disjoint_left.mpr fun i a b => by have := mem_Ico.mp a; have := mem_Ico.mp b; omega)

lemma zero (h : ∀ j, p ≤ j → j < q → z j=false) : num z p q=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨hg,he⟩ := mem_filter.mp hi
  have ⟨a,b⟩ := mem_Ico.mp hg
  simp [h i a b] at he

lemma step (h : p < T) (pulse : z p=true) : num z p T=num z (p+1) T+1 := by
  rw [glue z (Nat.le_succ p) h]
  simp [num,filter_singleton,pulse,add_comm]

def clear (z : ℕ → Bool) (T m i : ℕ) := z i=false ∧ m ∣ num z i T

noncomputable def gain (z : ℕ → Bool) (T m A q : ℕ) :=
  ((Ico A q).filter (clear z T m)).card

lemma more (z : ℕ → Bool) (h : p ≤ q) : gain z T m A p ≤ gain z T m A q := by
  apply card_le_card
  exact filter_subset_filter _ (Ico_subset_Ico_right h)

lemma join (z : ℕ → Bool) (a : A ≤ p) (l : p ≤ q)
    (h : ∀ i, p ≤ i → i < q → clear z T m i) :
    gain z T m A q=gain z T m A p+(q-p) := by
  unfold gain
  rw [← Ico_union_Ico_eq_Ico a l,filter_union,card_union_of_disjoint]
  · have h' : (Ico p q).filter (clear z T m) = Ico p q :=
      filter_true_of_mem fun i hi => h i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2
    rw [h',Nat.card_Ico]
  exact Disjoint.mono (filter_subset _ _) (filter_subset _ _)
    (disjoint_left.mpr fun i a b => by have := mem_Ico.mp a; have := mem_Ico.mp b; omega)

lemma prior {s p : ℕ} (st : s ≤ T) (ps : Prev b w p s) {i : ℕ} (pi : p < i)
    (is' : i ≤ s) :
    num (bits b w) i T = num (bits b w) s T := by
  rw [glue _ is' st,zero,zero_add]
  intro j l h
  unfold bits
  split
  next hw => exact ps.2.2 j (by omega) h hw
  rfl

lemma earn (bp : 0 < B) (esc : Escape b w A B (fun _ => m) j s c)
    (st : s < T) (ok : m ∣ num (bits b w) s T + (m-(c+1))) (cm : c < m) :
    (j+1)*B ≤ gain (bits b w) T m A (s+1) := by
  induction esc with
  | @more j s c p left ps inc esc ih =>
    have lt := ps.1
    have ⟨hw,hp⟩ := ps.2.1
    have t := step (z:=bits b w) (T:=T) (by omega : p<T) (by simp [bits,hw,hp])
    rw [prior st.le ps (by omega : p < p+1) lt] at t
    refine (ih (by omega) ?_ inc).trans (more _ (by omega))
    rwa [show num (bits b w) p T+(m-(c+1+1))=num (bits b w) s T+(m-(c+1)) by omega]
  | @back j s c p left ps done ker esc ih =>
    have lt := ps.1
    have ⟨hw,hp⟩ := ps.2.1
    have t := step (z:=bits b w) (T:=T) (by omega : p<T) (by simp [bits,hw,hp])
    rw [prior st.le ps (by omega : p < p+1) lt] at t
    have pulled : m ∣ num (bits b w) s T := by simpa [done] using ok
    have paid := ih (by omega) (by
      rw [show num (bits b w) p T+(m-(0+1))=num (bits b w) s T+m by omega]
      exact dvd_add pulled (dvd_refl m)) (by omega)
    have stay : ∀ i, p+1 ≤ i → i < s → clear (bits b w) T m i := by
      intro i lo hi
      refine ⟨?_,(prior st.le ps lo hi.le).symm ▸ pulled⟩
      unfold bits
      split
      next hw => exact ps.2.2 i lo hi hw
      rfl
    have eq := join (bits b w) (by omega : A ≤ p+1) lt stay
    apply le_trans _ (more _ (Nat.le_succ s))
    rw [eq]
    have := Nat.div_mul_le_self (s-p-1) B
    rw [Nat.add_mul,Nat.sub_mul,one_mul] at paid
    rw [Nat.add_mul,one_mul]
    omega
  | @out j s c p left ps done ker =>
    have lt := ps.1
    have pulled : m ∣ num (bits b w) s T := by simpa [done] using ok
    have stay : ∀ i, p+1 ≤ i → i < s → clear (bits b w) T m i := by
      intro i lo hi
      refine ⟨?_,?_⟩
      · unfold bits
        split
        next hw => exact ps.2.2 i lo hi hw
        rfl
      rwa [prior st.le ps lo hi.le]
    have eq := join (bits b w) (by omega : A ≤ p+1) lt stay
    have := (Nat.le_div_iff_mul_le bp).mp (show j+1 ≤ _ from ker)
    apply le_trans _ (more _ (Nat.le_succ s))
    omega


noncomputable def cost (z : ℕ → Bool) (A T m : ℕ) := ((Ico A T).filter fun i => ¬ clear z T m i).card

lemma single {f : ℕ → α → ℕ} (hf : ∀ q a, q+1 ≤ f q a)
    (t : α → ℕ) (b : α → Bool) (da : d < A) (bp : 0 < B) (rk : R=A+K*B)
    (pos : 0 < m) (sp : R+K*m < n) (rn : R+2*B+1=n) :
    Forces f n d (K*m*B) (fun w =>
      ∀ e r D, Ready f t w n d e r D → 3*B+1 ≤ d-r → B < e → A+e ≤ R →
      ∀ s, ∀ sw : s < w.length, R ≤ s → s < R+e-B → b w[s]=true →
        (∀ i, s < i → i < R+e → ∀ hi : i < w.length, b w[i]=false) →
        cost (bits b w) A (R+e) m < e) := by
  have priceEq : Batches.price K (fun _ => m)=K*m := by simp [Batches.price]
  have probe := op_3013_reverse_batches f t b (fun _ => m) n d A B K R hf da bp rk
    (fun j jk => pos) (by omega)
  refine probe.mono (by rw [priceEq]) ?_
  intro w rule e r D ready spare be ae s sw rs st hit blank
  let j := (s+B-e-A)/B
  have h1 : j*B ≤ s+B-e-A := Nat.div_mul_le_self _ _
  have h2 : s+B-e-A < j*B+B := by
    have := Nat.mod_lt (s+B-e-A) bp
    have := Nat.mod_add_div (s+B-e-A) B
    rw [Nat.mul_comm] at this
    unfold j
    omega
  have jk : j<K := (Nat.div_lt_iff_lt_mul bp).mpr (by omega)
  let u := A+j*B+e-(s+1)
  have adj : s+1+u=A+j*B+e := by unfold u; omega
  have ub : u<B := by unfold u; omega
  have esc := rule e r D ready j jk u ub (by omega) s sw (by omega) hit adj
    (fun i l h => blank i l (by omega))
  have none (i : ℕ) (lo : s+1 ≤ i) (hi : i < R+e) : bits b w i=false := by
    unfold bits
    split
    next hw => exact blank _ lo hi hw
    rfl
  have free (i : ℕ) (lo : s+1 ≤ i) (hi : i < R+e) : clear (bits b w) (R+e) m i := by
    exact ⟨none i lo hi, by rw [zero (fun j l h => none j (by omega) h)]; exact dvd_zero m⟩
  have hnum : num (bits b w) s (R+e)=1 := by
    rw [step (by omega) (by simp [bits,sw,hit]),zero none]
  have near := earn bp esc (by omega : s<R+e) (by rw [hnum,show 1+(m-(0+1))=m by omega]) pos
  have above := join (bits b w) (show A ≤ s+1 by omega) (show s+1 ≤ R+e by omega) free
  have cnt := card_filter_add_card_filter_not (s:=Ico A (R+e)) (clear (bits b w) (R+e) m)
  rw [Nat.card_Ico] at cnt
  change gain (bits b w) (R+e) m A (R+e)+cost (bits b w) A (R+e) m = _ at cnt
  rw [Nat.add_mul,one_mul] at near
  omega


def same (z : ℕ → Bool) (T : ℕ) (S : Finset ℕ) (i : ℕ) :=
  ∀ m ∈ S, clear z T m i

/-- There is a first hit p and a whole following interval with a positive
number of hits divisible by every member of S. The initial wait is more
than C times the length of that interval. -/
def packet (z : ℕ → Bool) (T C : ℕ) (S : Finset ℕ) (i : ℕ) :=
  ∃ p q, i < p ∧ p < q ∧ q ≤ T ∧ z p=true ∧
    (∀ j, i ≤ j → j < p → z j=false) ∧
    (∀ m ∈ S, m ∣ num z p q) ∧ C*(q-p)<p-i

noncomputable def sites (z : ℕ → Bool) (A R T C : ℕ) (S : Finset ℕ) :=
  (Ico A R).filter (packet z T C S)

def label (z : ℕ → Bool) (T C : ℕ) (S : Finset ℕ) (i j b : ℕ) :=
  (j=i ∧ b=0) ∨ ∃ p, i < p ∧ p ≤ j ∧ same z T S (p-1) ∧
    (∀ a, p ≤ a → a ≤ j → ¬same z T S a) ∧ b=1+(p-i-1)%C ∧ j=p+(p-i-1)/C

lemma inj {i' : ℕ} (l : label z T C S i j c) (r : label z T C S i' j c) :
    i=i' := by
  rcases l with h|⟨p,hp,lp,x,blk,pc,pj⟩
  · rcases r with h'|⟨p,_,_,_,_,_,_⟩ <;> omega
  rcases r with h|⟨q,hq,lq,y,blk',qc,qj⟩
  · omega
  have pq : p=q := by
    rcases lt_trichotomy p q with a|a|a
    · exact False.elim (blk (q-1) (by omega) (by omega) y)
    · exact a
    exact False.elim (blk' (p-1) (by omega) (by omega) x)
  subst q
  have d : (p-i-1)/C=(p-i'-1)/C := Nat.add_left_cancel (pj.symm.trans qj)
  have e : (p-i-1)%C=(p-i'-1)%C := Nat.add_left_cancel (pc.symm.trans qc)
  have w := Nat.mod_add_div (p-i-1) C
  rw [d,e,Nat.mod_add_div] at w
  omega

lemma assign (cp : 0<C) (hs : S.Nonempty) (l : A ≤ i)
    (pulse : ∃ j, i ≤ j ∧ j<T ∧ z j=true) (bad : ¬packet z T C S i) :
    ∃ j, A ≤ j ∧ j<T ∧ ¬same z T S j ∧ ∃ c, c<C+1 ∧ label z T C S i j c := by
  obtain ⟨t,lt,ht,zt⟩ := pulse
  by_cases ok : same z T S i
  · obtain ⟨m,hm⟩ := hs
    have xi := (ok m hm).1
    have ex : ∃ p, i ≤ p ∧ p<T ∧ z p=true := ⟨t,lt,ht,zt⟩
    let p := Nat.find ex
    have ⟨ip,pt,zp⟩ := show i≤p ∧ p<T ∧ z p=true from Nat.find_spec ex
    have prior : ∀ j, i ≤ j → j<p → z j=false := by
      intro j lo hi
      cases hj : z j
      · rfl
      exact False.elim (Nat.find_min ex hi ⟨lo,by omega,hj⟩)
    have ip' : i < p := lt_of_le_of_ne ip (by intro h; rw [h] at xi; simp_all)
    have flat (j : ℕ) (lo : i ≤ j) (hi : j ≤ p) : num z i T = num z j T := by
      rw [glue z lo (by omega : j ≤ T),zero (fun a l h => prior a l (by omega)),zero_add]
    have boundary : same z T S (p-1) := fun m hm =>
      ⟨prior _ (by omega) (by omega),by rw [←flat _ (by omega) (by omega)]; exact (ok m hm).2⟩
    have find : ∃ q, p≤q ∧ (q=T ∨ same z T S q) := ⟨T,pt.le,Or.inl rfl⟩
    let q := Nat.find find
    have ⟨pq,oq⟩ := show p ≤ q ∧ (q=T ∨ same z T S q) from Nat.find_spec find
    have qt := show q ≤ T from Nat.find_min' find ⟨pt.le,Or.inl rfl⟩
    have pq' : p<q := lt_of_le_of_ne pq (by
      rintro eq
      rcases oq with oq|oq
      · omega
      have := (oq m hm).1
      rw [←eq] at this
      simp_all)
    have div : ∀ m ∈ S, m ∣ num z p q := by
      intro k hk
      have kp := (ok k hk).2
      rw [flat p ip le_rfl,glue z pq qt] at kp
      have kq : k ∣ num z q T := by
        rcases oq with hq|h
        · simp [hq,num]
        exact (h k hk).2
      exact (Nat.dvd_add_left kq).mp kp
    have dist : p-i ≤ (q-p)*C := by
      rw [Nat.mul_comm]
      exact le_of_not_gt fun a => bad ⟨p,q,ip',pq',qt,zp,prior,div,a⟩
    have frac := (Nat.div_lt_iff_lt_mul cp).mpr (by omega : p-i-1 < (q-p)*C)
    have no (j : ℕ) (lo : p ≤ j) (hi : j < q) : ¬same z T S j :=
      fun h => Nat.find_min find hi ⟨lo,Or.inr h⟩
    let j := p+(p-i-1)/C
    have pj : p≤j := Nat.le_add_right _ _
    have jq : j<q := by unfold j; omega
    have := Nat.mod_lt (p-i-1) cp
    exact ⟨j,by omega,by omega,no j pj jq,1+(p-i-1)%C,by omega,
      Or.inr ⟨p,ip',pj,boundary,fun a l h => no a l (by omega),rfl,rfl⟩⟩
  exact ⟨i,l,by omega,ok,0,by omega,Or.inl ⟨rfl,rfl⟩⟩


lemma combine (hs : S.Nonempty) (cp : 0<C) (hits : ∃ j, R ≤ j ∧ j<T ∧ z j=true)
    (small : ∀ m ∈ S, cost z A T m ≤ e) :
    R-A ≤ (sites z A R T C S).card+S.card*e*(C+1) := by
  let P := (Ico A T).filter fun i => ¬same z T S i
  let L := fun m => (Ico A T).filter fun i => ¬clear z T m i
  have le : P.card ≤ S.card*e := by
    apply le_trans _ (card_biUnion_le_card_mul S L e small)
    apply card_le_card
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    unfold same at b
    push Not at b
    obtain ⟨m,hm,c⟩ := b
    exact mem_biUnion.mpr ⟨m,hm,mem_filter.mpr ⟨a,c⟩⟩
  let U := (Ico A R).filter fun i => ¬packet z T C S i
  let V := P ×ˢ range (C+1)
  have give : ∀ i ∈ U, ∃ y ∈ V, label z T C S i y.1 y.2 := by
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    obtain ⟨il,ih⟩ := mem_Ico.mp a
    obtain ⟨j,l,h,x⟩ := hits
    obtain ⟨q,lo,up,nq,c,hc,lab⟩ := assign cp hs il ⟨j,by omega,h,x⟩ b
    exact ⟨(q,c),mem_product.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,up⟩,nq⟩,mem_range.mpr hc⟩,lab⟩
  choose! u hu yu using give
  have inject : U.card ≤ V.card := by
    apply card_le_card_of_injOn u hu
    intro i hi j hj eq
    exact inj (yu i hi) (by rw [eq]; exact yu j hj)
  rw [show V=P ×ˢ range (C+1) from rfl,card_product,card_range] at inject
  have part := card_filter_add_card_filter_not (s:=Ico A R) (p:=packet z T C S)
  rw [Nat.card_Ico] at part
  change (sites z A R T C S).card + U.card = R-A at part
  exact part.ge.trans (Nat.add_le_add_left (inject.trans (Nat.mul_le_mul_right (C+1) le)) _)

end GateWidth.Convoy

open GateWidth GateWidth.Convoy GateWidth.Alternate Finset in

theorem op_3013_common_batch_concentration {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (b : α → Bool) (n d A B K R E L : ℕ) (S : Finset ℕ)
    (hf : ∀ i a, i+1 ≤ f i a) (da : d < A) (bp : 0 < B) (rk : R=A+K*B)
    (rn : R+2*B+1=n) (sp : K*L ≤ 2*B) (lo : d+E ≤ R)
    (hs : S.Nonempty) (fit : ∀ m ∈ S, 0 < m ∧ m ≤ L) :
    Forces f n d (S.card*(K*L*B)+(E+1)*20) (fun w =>
      ∀ e r D, Ready f t w n d e r D → 3*B+1 ≤ d-r → 2*B+1 < e → e ≤ E → A+e ≤ R →
      ∀ hu : n+e < w.length, b w[n+e]=false →
      (∃ i, R ≤ i ∧ i < R+e-B ∧ (bits b w) i=true) →
      ∀ C, 0 < C → R-A ≤ (Convoy.sites (bits b w) A R (R+e) C S).card+S.card*e*(C+1)) := by
  classical
  by_cases bd : 3*B+1 ≤ d
  · let tests (m : ℕ) (w : List α) :=
      ∀ e r D, Ready f t w n d e r D → 3*B+1 ≤ d-r → B < e → A+e ≤ R →
      ∀ s, ∀ sw : s < w.length, R ≤ s → s < R+e-B → b w[s]=true →
        (∀ i, s < i → i < R+e → ∀ hi : i < w.length, b w[i]=false) →
        cost (bits b w) A (R+e) m < e
    have all := Forces.allOf (f:=f) (n:=n) (d:=d) S (K*L*B) tests (by
      intro m hm
      obtain ⟨mp,ml⟩ := fit m hm
      have le := Nat.mul_le_mul_left K ml
      exact (Convoy.single hf t b da bp rk mp (by omega) rn).mono
        (Nat.mul_le_mul_right _ le) (fun _ h => h))
    let P (e : ℕ) (w : List α) :=
      ∀ r D, Ready f t w n d e r D → 2*B+1 < e → 3*B+1 ≤ d-r →
        ∀ hu : n+e < w.length, b w[n+e] = false →
        ∀ i, ∀ hi : i < w.length, R+e-B ≤ i → i < R+e → b w[i] = false
    have gaps := Forces.ranged (f:=f) (n:=n) (d:=d) (E+1) 20 P (by
      intro e he
      by_cases h : 2*B+1 < e
      · exact (Tiles.window (by omega : d<n) hf t b bp rn (e:=e) (by omega) (by omega)
          (by omega)).mono le_rfl (fun w q r D a _ s => q r D a (by omega))
      exact Forces.pure (fun w r D _ _ => False.elim (by omega)))
    refine (all.joint gaps).mono le_rfl ?_
    rintro w ⟨applyAll,allGap⟩ e r D ready spare be he ae hu miss ⟨i,il,ih,yes⟩ C cp
    let F := (Ico R (R+e-B)).filter fun i => bits b w i=true
    have ex : F.Nonempty := ⟨i,mem_filter.mpr ⟨mem_Ico.mpr ⟨il,ih⟩,yes⟩⟩
    let s := F.max' ex
    have ⟨h,on⟩ := mem_filter.mp (show s ∈ F from F.max'_mem ex)
    obtain ⟨rs,st⟩ := mem_Ico.mp h
    have sw : s < w.length := by omega
    have trueS : b w[s]=true := by simpa [bits,sw] using on
    have gap (p : ℕ) (a : s < p) (z : p<R+e) (ph : p<w.length) : b w[p]=false := by
      by_cases e1 : R+e-B ≤ p
      · exact allGap e (by omega) r D ready be spare hu miss p ph e1 z
      cases q : b w[p] with
      | false => rfl
      | true =>
        have h' : p ∈ F := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by simp [bits,ph,q]⟩
        exact False.elim (a.not_ge (le_max' F p h'))
    refine combine hs cp ⟨i,il,by omega,yes⟩ ?_
    exact fun m hm => (applyAll m hm e r D ready spare (by omega) ae s sw rs st trueS gap).le
  exact Forces.pure fun w e r D _ _ => False.elim (by omega)
