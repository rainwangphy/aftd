import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013BlockConcentration
import AFTD.Kb.Tcs.Op3013ConsecutiveWindowRule
import AFTD.Kb.Tcs.Op3013ShiftedMasks
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013SingleWaitResidualCover
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.MyhillNerodeIndex

/-!
# op_3013_reverse_batches

Topic: automata   Node: a63793f8d102

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. IN-3245, experiments 87389 and 87390. Combines the rounding in op_3013_block_concentration and cold states of op_3013_alternating_gap_concentration. The batch length can vary at every block.

Use a grid of K blocks of width B starting at A>d, ending at R. Assign a positive number m(j) to block j, with sum S<n−R. At price SB any Ready word must satisfy this backward trace. Start on a pulse s at nominal grid point q=A+jB, with delay e−u after reading it, 0≤u<B, n−R+u≤d−r, and no more pulses through the last step to R. Count m(j) pulses backwards including s, then take one more previous pulse p. All of those positions must be at least q. If there are g blanks immediately after p until the counted group, move back by ⌊g/B⌋ grid blocks and restart the count at p. The trace must eventually pass the left edge.
-/

namespace GateWidth.Batches
open scoped Classical
set_option maxHeartbeats 2000000
variable {α : Type} {A B K R n d Q H u j i c s p e r D : ℕ} {f : ℕ → α → ℕ}
    {t : α → ℕ} {b : α → Bool} {m : ℕ → ℕ} {w : List α}

def price (K : ℕ) (m : ℕ → ℕ) := ∑ j ∈ Finset.range K, m j

def menu (A B K : ℕ) (m : ℕ → ℕ) :=
  (Finset.range K).biUnion fun j =>
    (Finset.range (m j)).image fun c => (A+j*B,c+1)

lemma bound : (menu A B K m).card ≤ price K m := by
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun j _ => ?_))
  exact Finset.card_image_le.trans (Finset.card_range _).le

lemma mem : (Q,H) ∈ menu A B K m ↔ ∃ j < K, Q=A+j*B ∧ 0 < H ∧ H ≤ m j := by
  simp only [menu,Finset.mem_biUnion,Finset.mem_range,Finset.mem_image,Prod.mk.injEq]
  constructor
  · rintro ⟨j,hj,c,hc,eq,rfl⟩
    exact ⟨j,hj,eq.symm,by omega,by omega⟩
  rintro ⟨j,hj,eq,l,h⟩
  exact ⟨j,hj,H-1,by omega,eq.symm,by omega⟩

def step (f : ℕ → α → ℕ) (b : α → Bool) (m : ℕ → ℕ)
    (n d A B Q H R u : ℕ) (z : ℕ × ℕ) (x : α) : ℕ × ℕ :=
  let q := z.1
  if q < d then (if f q x=q+1 then (q+1,0) else (n,0))
  else if q=n then (n,0)
  else if q=R then (d-(n-R+u),0)
  else if d < q ∧ 0 < z.2 then (q,if b x then z.2-1 else z.2)
  else if q+1=Q then (Q,H)
  else if Q ≤ q ∧ b x=true then (A+(q-A)/B*B,m ((q-A)/B)-1)
  else (q+1,0)

def lang (f : ℕ → α → ℕ) (b : α → Bool) (m : ℕ → ℕ)
    (n d A B Q H R u : ℕ) : Language α :=
  {v | (v.foldl (step f b m n d A B Q H R u) (0,0)).1 ≠ d}

lemma smallSet {g : ℕ × ℕ → α → ℕ × ℕ} (S : Finset (ℕ × ℕ))
    (sz : S.card ≤ n+1) (zero : (0,0) ∈ S)
    (cl : ∀ z ∈ S, ∀ x, g z x ∈ S) (d : ℕ) :
    let L : Language α := {v | (v.foldl g (0,0)).1 ≠ d}
    Language.IsRegular L ∧ myhill_nerode_index L ≤ n+1 := by
  intro L
  let U : ℕ × ℕ → Language α := fun q => {v | (v.foldl g q).1 ≠ d}
  have sub : Set.range L.leftQuotient ⊆ U '' (S : Set (ℕ × ℕ)) := by
    rintro _ ⟨v,rfl⟩
    have h : v.foldl g (0,0) ∈ S := by
      induction v using List.reverseRecOn with
      | nil => exact zero
      | append_singleton v x ih => simpa using cl _ ih x
    refine ⟨_,h,Language.ext fun w => ?_⟩
    change (w.foldl g (v.foldl g (0,0))).1 ≠ d ↔ ((v++w).foldl g (0,0)).1 ≠ d
    rw [List.foldl_append]
  have fin := (Finset.finite_toSet S).image U
  refine ⟨Language.IsRegular.of_finite_range_leftQuotient (fin.subset sub),?_⟩
  unfold myhill_nerode_index
  rw [Nat.card_coe_set_eq]
  apply (Set.ncard_le_ncard sub fin).trans
  exact (Set.ncard_image_le (f:=U) (Finset.finite_toSet S)).trans (by simpa using sz)

lemma safe (hf : ∀ q x, q+1 ≤ f q x) (da : d < A) (bp : 0 < B)
    (eq : R=A+K*B) (sp : R+price K m < n) (test : (Q,H) ∈ menu A B K m)
    (ud : n-R+u ≤ d) :
    admissible f n d (lang f b m n d A B Q H R u) := by
  let g := step f b m n d A B Q H R u
  let S := insert (n,0) (((Finset.range (R+1)).image fun i => (i,0)) ∪ menu A B K m)
  have size : S.card ≤ n+1 := by
    have h := Finset.card_union_le ((Finset.range (R+1)).image fun i => (i,0)) (menu A B K m)
    have h1 := Finset.card_image_le (f:=fun i : ℕ => (i,(0:ℕ))) (s:=Finset.range (R+1))
    rw [Finset.card_range] at h1
    have h2 := bound (A:=A) (B:=B) (K:=K) (m:=m)
    unfold S
    exact (Finset.card_insert_le _ _).trans (by omega)
  obtain ⟨j,jk,qj,pos,_⟩ := mem.mp test
  have := Nat.mul_lt_mul_of_pos_right jk bp
  have qr : Q < R := by omega
  have low (q : ℕ) (le : q ≤ R) : (q,0) ∈ S := by simp [S,le]
  have sink : (n,0) ∈ S := Finset.mem_insert_self _ _
  have cold (q c : ℕ) (hj : ∃ i < K, q=A+i*B ∧ c ≤ m i) : (q,c) ∈ S := by
    obtain ⟨i,ik,qi,cm⟩ := hj
    by_cases cp : c=0
    · have := Nat.mul_lt_mul_of_pos_right ik bp
      rw [cp]
      exact low _ (by omega)
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _
      (mem.mpr ⟨i,ik,qi,by omega,cm⟩))
  have closed : ∀ z ∈ S, ∀ x, g z x ∈ S := by
    rintro ⟨q,c⟩ zS x
    have entry : q=n ∧ c=0 ∨ q ≤ R ∧ c=0 ∨ ∃ i < K, q=A+i*B ∧ 0 < c ∧ c ≤ m i := by
      simpa [S,mem,Nat.lt_succ_iff,eq_comm] using zS
    simp only [g,step]
    split
    · split
      · exact low _ (by omega)
      exact sink
    split
    · exact sink
    split
    · exact low _ (by omega)
    split
    · obtain ⟨i,ik,qi,_,cm⟩ := entry.resolve_left (by omega) |>.resolve_left (by omega)
      exact cold q _ ⟨i,ik,qi,by split <;> omega⟩
    have qr' : q < R := by
      rcases entry with h | h | ⟨i,ik,qi,_⟩
      · omega
      · omega
      have := Nat.mul_lt_mul_of_pos_right ik bp
      omega
    split
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ test)
    split
    · exact cold _ _ ⟨(q-A)/B,(Nat.div_lt_iff_lt_mul bp).mpr (by omega),rfl,by omega⟩
    exact low _ (by omega)
  have sm := smallSet S size (low _ (by omega)) closed d
  let rel (q z : ℕ) := n < z ∨ q=n ∨ (q=z ∧ q ≤ d) ∨
    (d < q ∧ q ≤ z) ∨ (q ≤ d ∧ n+q < z+d)
  have keep (q c z : ℕ) (x : α) (h : rel q z) : rel (g (q,c) x).1 (f z x) := by
    have grow := hf z x
    have hq := Nat.div_mul_le_self (q-A) B
    unfold rel at *
    simp only [g,step]
    by_cases lt : q < d
    · rw [if_pos lt]
      by_cases unit : f q x=q+1
      · rw [if_pos unit]
        by_cases same : q=z
        · subst q; omega
        omega
      rw [if_neg unit]
      exact Or.inr (Or.inl rfl)
    rw [if_neg lt]
    have dq : d < Q := by omega
    have dr : d < R := by omega
    have ra : A ≤ R := by omega
    have rlt : R < n := by omega
    by_cases out : q=R
    · subst q
      rw [if_neg rlt.ne,if_pos rfl]
      omega
    by_cases sinkq : q=n
    · rw [if_pos sinkq]; exact Or.inr (Or.inl rfl)
    rw [if_neg sinkq,if_neg out]
    split_ifs <;> simp only <;> omega
  have track (v : List α) : rel (v.foldl g (0,0)).1 (v.foldl f 0) := by
    induction v using List.reverseRecOn with
    | nil => exact Or.inr (Or.inr (Or.inl ⟨rfl,Nat.zero_le _⟩))
    | append_singleton v x ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact keep _ _ _ x ih
  refine ⟨sm.1,sm.2,?_⟩
  intro v live ne
  change (v.foldl g (0,0)).1 ≠ d
  have h := track v
  unfold rel at h
  omega


def Prev (b : α → Bool) (w : List α) (p s : ℕ) :=
  p < s ∧ (∃ hp : p < w.length, b w[p] = true) ∧
    ∀ i, p < i → i < s → ∀ hi : i < w.length, b w[i]=false

/-- Trace the successful discharges backwards, counting c additional
pulses still needed after s in the forward direction. Only falling off
the left edge of the grid terminates this trace. -/
inductive Escape (b : α → Bool) (w : List α) (A B : ℕ) (m : ℕ → ℕ) :
    ℕ → ℕ → ℕ → Prop
  | more {j s c p : ℕ} : A+j*B ≤ p → Prev b w p s → c+1 < m j →
      Escape b w A B m j p (c+1) → Escape b w A B m j s c
  | back {j s c p : ℕ} : A+j*B ≤ p → Prev b w p s → c+1 = m j →
      (s-p-1)/B ≤ j → Escape b w A B m (j-(s-p-1)/B) p 0 →
      Escape b w A B m j s c
  | out {j s c p : ℕ} : A+j*B ≤ p → Prev b w p s → c+1 = m j →
      j < (s-p-1)/B → Escape b w A B m j s c

def run (f : ℕ → α → ℕ) (b : α → Bool) (w : List α) (m : ℕ → ℕ)
    (n d A B Q H R u i : ℕ) :=
  (w.take i).foldl (step f b m n d A B Q H R u) (0,0)

def Reach (f : ℕ → α → ℕ) (b : α → Bool) (w : List α) (m : ℕ → ℕ)
    (n d A B K R u j s c : ℕ) :=
  ∃ Q H, (Q,H) ∈ menu A B K m ∧ Q ≤ A+j*B ∧
    run f b w m n d A B Q H R u (s+1) = (A+j*B,c)

lemma launch (ready : Ready f t w n d e r D) (dq : d < Q) (qr : Q < R) (rn : R < n) :
    run f b w m n d A B Q H R u Q = (Q,H) := by
  let g := step f b m n d A B Q H R u
  have len := ready.len
  have before : (w.take (Q-1)).foldl g (0,0) = (Q-1,0) := by
    have part (i : ℕ) (hi : i < Q) : (w.take i).foldl g (0,0)=(i,0) := by
      induction i with
      | zero => simp
      | succ i ih =>
        have iw : i < w.length := by omega
        rw [List.take_succ_eq_append_getElem iw,List.foldl_append,ih (by omega),
          List.foldl_cons,List.foldl_nil]
        simp only [g,step]
        split
        · rw [if_pos (ready.pre i iw (by omega))]
        rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
          if_neg (by omega)]
    exact part _ (by omega)
  have h : w.take Q=w.take (Q-1)++[w[Q-1]'(by omega)] := by
    conv => lhs; rw [← Nat.sub_add_cancel (show 1 ≤ Q by omega)]
    rw [List.take_succ_eq_append_getElem (by omega : Q-1 < w.length)]
  change (w.take Q).foldl g (0,0)=_
  rw [h,List.foldl_append,before,List.foldl_cons,List.foldl_nil]
  simp only [g,step]
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]

lemma one {q : ℕ} (atq : run f b w m n d A B Q H R u i = (q,c))
    (iw : i < w.length) :
    run f b w m n d A B Q H R u (i+1) =
      step f b m n d A B Q H R u (q,c) w[i] := by
  unfold run at *
  rw [List.take_succ_eq_append_getElem iw,List.foldl_append,atq,List.foldl_cons,List.foldl_nil]

lemma waitHit {q a : ℕ} (dq : d < q) (qr : q < R) (rn : R < n)
    (init : run f b w m n d A B Q H R u a = (q,c+1)) (as' : a ≤ s)
    (blank : ∀ i, a ≤ i → i < s → ∀ hi : i < w.length, b w[i]=false)
    (sw : s < w.length) (pulse : b w[s]=true) :
    run f b w m n d A B Q H R u (s+1) = (q,c) := by
  have mid (i : ℕ) (lo : a ≤ i) (hi : i ≤ s) :
      run f b w m n d A B Q H R u i = (q,c+1) := by
    induction i,lo using Nat.le_induction with
    | base => exact init
    | succ i lo ih =>
      have iw : i < w.length := by omega
      rw [one (ih (by omega)) iw]
      simp [step,show ¬q < d by omega,show q≠n by omega,qr.ne,dq,blank i lo (by omega) iw]
  rw [one (mid _ as' le_rfl) sw]
  simp [step,show ¬q < d by omega,show q≠n by omega,qr.ne,dq,pulse]

lemma hotRun {q a : ℕ} (dq : d < Q) (qr : Q ≤ q) (rn : R < n)
    (init : run f b w m n d A B Q H R u a = (q,0)) (as' : a ≤ s)
    (blank : ∀ i, a ≤ i → i < s → ∀ hi : i < w.length, b w[i]=false)
    (sw : s ≤ w.length) (endQ : q+(s-a) ≤ R) :
    run f b w m n d A B Q H R u s = (q+(s-a),0) := by
  induction s,as' using Nat.le_induction with
  | base => simpa using init
  | succ s lo ih =>
    have iw : s < w.length := by omega
    rw [one (ih (fun i a h => blank i a (by omega)) iw.le (by omega)) iw]
    simp only [step]
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
        if_neg (by omega),if_neg (by simp [blank _ lo (Nat.lt_succ_self _) iw])]
    congr 1
    omega

lemma prior (_qs : Q ≤ s) (_sw : s < w.length) :
    (∀ i, Q ≤ i → i < s → ∀ hi : i < w.length, b w[i]=false) ∨
    ∃ p, Q ≤ p ∧ Prev b w p s := by
  by_cases no : ∀ i, Q ≤ i → i < s → ∀ hi : i < w.length, b w[i]=false
  · exact Or.inl no
  push Not at no
  obtain ⟨a,qa,as',aw,an⟩ := no
  let I := (Finset.Ico Q s).filter fun i => ∃ hi : i < w.length, b w[i]=true
  have ne : I.Nonempty := ⟨a,Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨qa,as'⟩,aw,by cases h : b w[a] <;> simp_all⟩⟩
  have h := Finset.mem_filter.mp (I.max'_mem ne)
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp h.1
  refine Or.inr ⟨_,lo,hi,h.2,?_⟩
  intro i pi is' iw
  cases h' : b w[i] with
  | false => rfl
  | true =>
    exact False.elim (pi.not_ge (I.le_max' i
      (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,is'⟩,iw,h'⟩)))


lemma jumpBack (da : d < A) (bp : 0 < B) (rk : R=A+K*B) (rn : R < n)
    (jk : j < K) (cm : c+1=m j) (pr : Prev b w p s)
    (sw : s < w.length) (pulse : b w[s]=true)
    (ok : (s-p-1)/B ≤ j)
    (prev : Reach f b w m n d A B K R u (j-(s-p-1)/B) p 0) :
    Reach f b w m n d A B K R u j s c := by
  let g := s-p-1
  let a := A+(j-g/B)*B
  obtain ⟨Q,H,paid,old,init⟩ := prev
  change Q ≤ a at old
  have dq : d < Q := by obtain ⟨i,_,h,_⟩ := mem.mp paid; omega
  have eq : a+g/B*B=A+j*B := by
    unfold a
    rw [Nat.add_assoc,← Nat.add_mul,Nat.sub_add_cancel ok]
  have hi := pr.1
  have rem := Nat.mod_add_div g B
  rw [Nat.mul_comm B (g/B)] at rem
  have rb := Nat.mod_lt g bp
  have low : A+j*B ≤ a+(s-(p+1)) := by unfold g at *; omega
  have q : a+(s-(p+1)) < A+(j+1)*B := by
    rw [Nat.succ_mul]
    unfold g at *
    omega
  have lt := Nat.mul_le_mul_right B (show j+1 ≤ K by omega)
  have div : (a+(s-(p+1))-A)/B=j := by
    apply Nat.le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul bp).mpr (by rw [Nat.succ_eq_add_one]; omega))
    exact (Nat.le_div_iff_mul_le bp).mpr (by omega)
  have lead := hotRun dq old rn init (by omega : p+1 ≤ s)
    (fun _ lo h => pr.2.2 _ lo h) sw.le (by omega)
  refine ⟨Q,H,paid,by omega,?_⟩
  rw [one lead sw]
  simp only [step]
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_pos ⟨by omega,pulse⟩,div,←cm,Nat.add_sub_cancel]

lemma reverse (ready : Ready f t w n d e r D) (da : d < A) (bp : 0 < B) (rk : R=A+K*B)
    (rn : R < n) (pos : ∀ j < K, 0 < m j) (jk : j < K) (cm : c < m j)
    (qs : A+j*B ≤ s) (sw : s < w.length) (pulse : b w[s]=true)
    (u : ℕ) :
    Reach f b w m n d A B K R u j s c ∨ Escape b w A B m j s c := by
  induction s using Nat.strong_induction_on generalizing j c with
  | h s ih =>
    have qr := Nat.mul_lt_mul_of_pos_right jk bp
    rcases prior (b:=b) qs sw with no | ⟨p,qp,pr⟩
    · refine Or.inl ⟨A+j*B,c+1,mem.mpr ⟨j,jk,rfl,by omega,by omega⟩,le_rfl,?_⟩
      exact waitHit (by omega) (by omega) rn (launch ready (by omega) (by omega) rn)
        qs no sw pulse
    have ps := pr.1
    obtain ⟨pw,hp⟩ := pr.2.1
    by_cases more : c+1 < m j
    · rcases ih p ps jk more qp pw hp with ⟨Q,H,paid,old,init⟩ | esc
      · exact Or.inl ⟨Q,H,paid,old,waitHit (by omega) (by omega) rn init ps
          (fun _ a h => pr.2.2 _ a h) sw pulse⟩
      exact Or.inr (.more qp pr more esc)
    have eq : c+1=m j := by omega
    by_cases ok : (s-p-1)/B ≤ j
    · have jk' : j-(s-p-1)/B < K := lt_of_le_of_lt (Nat.sub_le _ _) jk
      have := Nat.mul_le_mul_right B (Nat.sub_le j ((s-p-1)/B))
      rcases ih p ps jk' (pos _ jk') (by omega) pw hp with h | h
      · exact Or.inl (jumpBack da bp rk rn jk eq pr sw pulse ok h)
      exact Or.inr (.back qp pr eq ok h)
    exact Or.inr (.out qp pr eq (by omega))


lemma reject (ready : Ready f t w n d e r D) (da : d < A) (bp : 0 < B)
    (rk : R=A+K*B) (rn : R < n) (jk : j < K) (spare : n-R+u ≤ d-r)
    (adj : s+1+u=A+j*B+e)
    (gap : ∀ i, s < i → i < R+e-u → ∀ hi : i < w.length, b w[i]=false)
    (arrive : Reach f b w m n d A B K R u j s 0) :
    ∃ Q H, (Q,H) ∈ menu A B K m ∧ w ∉ lang f b m n d A B Q H R u := by
  obtain ⟨Q,H,paid,old,init⟩ := arrive
  obtain ⟨a,_,qeq,_⟩ := mem.mp paid
  have len := ready.len
  have balance := ready.eqn
  have := Nat.mul_lt_mul_of_pos_right jk bp
  have last := hotRun (by omega : d < Q) old rn init (by omega : s+1 ≤ R+e-u)
    (fun _ lo h => gap _ lo h) (by omega) (by omega)
  rw [show A+j*B+(R+e-u-(s+1))=R by omega] at last
  have start := one last (by omega)
  simp only [step,if_neg (by omega : ¬R < d),if_neg rn.ne,↓reduceIte] at start
  have tail (i : ℕ) (hi : R+e-u+1 ≤ i) (iw : i ≤ w.length) :
      run f b w m n d A B Q H R u i = (d+i-w.length,0) := by
    induction i,hi using Nat.le_induction with
    | base =>
      rw [start]
      congr 1
      have len1 : w.length=n+e+1 := ready.len
      have hu : u ≤ R+e := by omega
      omega
    | succ i lo ih =>
      have hw : i < w.length := by omega
      have hh := ready.tail i hw (by omega)
      have unit := ready.ht w[i] (d+i-w.length) (by omega) (by omega)
      rw [one (ih hw.le) hw]
      simp only [step,if_pos (by omega : d+i-w.length < d),if_pos unit]
      congr 1
      omega
  have out := tail w.length (by omega) le_rfl
  unfold run at out
  rw [List.take_length,Nat.add_sub_cancel] at out
  refine ⟨Q,H,paid,?_⟩
  change ¬(w.foldl (step f b m n d A B Q H R u) (0,0)).1 ≠ d
  rw [out]
  simp

end GateWidth.Batches

open GateWidth GateWidth.Batches in

theorem op_3013_reverse_batches {α : Type} (f : ℕ → α → ℕ) (t : α → ℕ)
    (b : α → Bool) (m : ℕ → ℕ) (n d A B K R : ℕ)
    (hf : ∀ q x, q+1 ≤ f q x) (da : d < A) (bp : 0 < B) (rk : R=A+K*B)
    (pos : ∀ j < K, 0 < m j) (sp : R+price K m < n) :
    Forces f n d (price K m * B) (fun w =>
      ∀ e r D, Ready f t w n d e r D → ∀ j < K, ∀ u < B, n-R+u ≤ d-r →
      ∀ s, ∀ sw : s < w.length, A+j*B ≤ s → b w[s]=true → s+1+u=A+j*B+e →
        (∀ i, s < i → i < R+e-u → ∀ hi : i < w.length, b w[i]=false) →
        Escape b w A B m j s 0) := by
  classical
  let I := menu A B K m ×ˢ (Finset.range B).filter fun u => n-R+u ≤ d
  let L := fun z : (ℕ × ℕ) × ℕ => lang f b m n d A B z.1.1 z.1.2 R z.2
  refine ⟨I.image L,Finset.card_image_le.trans ?_,?_,?_⟩
  · unfold I
    rw [Finset.card_product]
    exact Nat.mul_le_mul bound ((Finset.card_filter_le _ _).trans (Finset.card_range _).le)
  · intro S hS
    obtain ⟨⟨⟨Q,H⟩,u⟩,h,rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨a,b'⟩ := Finset.mem_product.mp h
    exact safe hf da bp rk sp a (Finset.mem_filter.mp b').2
  intro w pay e r D ready j jk u ub us s sw l pulse adj gap
  rcases Batches.reverse ready da bp rk (by omega) pos jk (pos j jk) l sw pulse u with h|h
  · obtain ⟨Q,H,paid,miss⟩ := Batches.reject ready da bp rk (by omega) jk us adj gap h
    exact False.elim (miss (pay _ (Finset.mem_image_of_mem L (Finset.mem_product.mpr
      ⟨paid,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ub,by omega⟩⟩ :
        ((Q,H),u) ∈ I))))
  exact h
