import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Wt

/-!
# op1056_balanced_pair_rectangle_schedule

Topic: combinatorics   Node: c8fd0ca04d8a

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. Enumerate a component with p≤q by 0≤e<p·min(s,q), assigning the left endpoint floor(e/min(s,q)), its row e mod s, and the right endpoint (e+floor(e/lcm(s,q))) mod q. Equal row and right labels determine the integer by congruence modulo gcd(s,q) and then modulo lcm(s,q). Concatenate the component streams and truncate at su. Assign columns to each row in turn by Hall; at most 2s old incidences conflict on either side and each edge has at most p+q conflicts in total. Experiments 54942 and 54986 verify the constructors.

Let b be a sorted finite list of nonnegative integer deficits. In each pair i<k form the complete bipartite graph with part sizes b_i and b_k, keeping different pairs disjoint. Suppose s is positive, u is at least s plus the sum of all deficits, and s times u is at most the sum of b_i times min(s,b_k) over all pairs i<k. Then an s by u array of distinct edges exists in which every row and every column restricts to a matching in each component.
-/

namespace WCPSchedule

def columnLabel (s q e : ℕ) := (e+e/(Nat.lcm s q))%q

private theorem in_block {d m e f : ℕ} (neg : 0 < m) (width : m ≤ d)
    (same : e/m=f/m) (cong : e ≡ f [MOD d]) : e=f := by
  have a := Nat.mod_add_div e m
  have b := Nat.mod_add_div f m
  rw [←a,←b] at cong
  rw [same] at cong
  have eq := (Nat.ModEq.add_right_cancel' _ cong).eq_of_lt_of_lt
    ((Nat.mod_lt e neg).trans_le width) ((Nat.mod_lt f neg).trans_le width)
  rw [eq,same] at a
  exact a.symm.trans b

theorem row_columns_injective (s q : ℕ) (hs : 0 < s) (hq : 0 < q)
    (e f : ℕ) (he : e < s*q) (hf : f < s*q)
    (row : e%s=f%s) (col : columnLabel s q e=columnLabel s q f) : e=f := by
  let L := Nat.lcm s q
  let g := s.gcd q
  have gc : g*L=s*q := Nat.gcd_mul_lcm ..
  have lp : 0 < L := by
    by_contra! h
    have hz : L=0 := by omega
    rw [hz,Nat.mul_zero] at gc
    exact (Nat.mul_pos hs hq).ne' gc.symm
  have eqrow : e ≡ f [MOD s] := row
  have eqcol : e+e/L ≡ f+f/L [MOD q] := col
  have small (z : ℕ) (hz : z < s*q) : z/L < g := (Nat.div_lt_iff_lt_mul lp).mpr (gc ▸ hz)
  have ge := eqrow.of_dvd (Nat.gcd_dvd_left s q)
  have gh := eqcol.of_dvd (Nat.gcd_dvd_right s q)
  have quot : e/L=f/L := (ge.add_left_cancel gh).eq_of_lt_of_lt (small e he) (small f hf)
  rw [quot] at eqcol
  have cr : e ≡ f [MOD q] := Nat.ModEq.add_right_cancel' _ eqcol
  have mod : e%L=f%L := Nat.mod_lcm eqrow cr
  have h := Nat.mod_add_div e L
  rw [mod,quot] at h
  exact h.symm.trans (Nat.mod_add_div f L)

theorem component_rows (s q e f : ℕ) (hs : 0 < s) (hq : 0 < q)
    (row : e%s=f%s) (left : e/min s q=f/min s q) : e=f :=
  in_block (lt_min hs hq) (min_le_left _ _) left row

theorem component_columns (s q e f : ℕ) (hs : 0 < s) (hq : 0 < q)
    (col : columnLabel s q e=columnLabel s q f) (left : e/min s q=f/min s q) : e=f := by
  let m := min s q
  have div : m ∣ s.lcm q := by
    dsimp [m]; rcases le_total s q with le|le
    · rw [min_eq_left le]; exact Nat.dvd_lcm_left ..
    · rw [min_eq_right le]; exact Nat.dvd_lcm_right ..
  obtain ⟨d,ed⟩ := div
  have eq : e/(s.lcm q)=f/(s.lcm q) := by rw [ed,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,left]
  change e+e/(s.lcm q) ≡ f+f/(s.lcm q) [MOD q] at col
  rw [eq] at col
  exact in_block (lt_min hs hq) (min_le_right _ _) left (Nat.ModEq.add_right_cancel' _ col)

end WCPSchedule

namespace WCPRowPlan

abbrev Pair (n : ℕ) := Fin n × Fin n
abbrev E (n : ℕ) := Fin n × Fin n × ℕ × ℕ
def pair {n : ℕ} (v : E n) : Pair n := (v.1,v.2.1)
def fits {n : ℕ} (b : Fin n → ℕ) (v : E n) :=
    v.1<v.2.1 ∧ v.2.2.1<b v.1 ∧ v.2.2.2<b v.2.1
def apart {n : ℕ} (v w : E n) := pair v=pair w → v.2.2.1≠w.2.2.1 ∧ v.2.2.2≠w.2.2.2

theorem apart_symm {n : ℕ} {v w : E n} (h : apart v w) : apart w v :=
  fun eq => ⟨Ne.symm (h eq.symm).1,Ne.symm (h eq.symm).2⟩

def volume {n : ℕ} (b : Fin n → ℕ) (s : ℕ) (c : Pair n) := b c.1*min s (b c.2)
def validRows {n : ℕ} (b : Fin n → ℕ) (s : ℕ) (S : Finset (Pair n)) (F : ℕ → E n) :=
  let N := ∑ c∈S,volume b s c
  (∀ i,i<N → pair (F i)∈S ∧ fits b (F i)) ∧
  (∀ i,i<N → ∀ j,j<N → F i=F j → i=j) ∧
  ∀ i,i<N → ∀ j,j<N → i≠j → i%s=j%s → apart (F i) (F j)

theorem single_rows {n : ℕ} (b : Fin n → ℕ) (s : ℕ) (pos : 0<s) (c : Pair n)
    (order : c.1 < c.2) (mono : Monotone b) :
    ∃ F : ℕ → E n,validRows b s {c} F := by
  classical
  let p := b c.1
  let q := b c.2
  let m := min s q
  let F (i : ℕ) : E n := (c.1,c.2,i/m,WCPSchedule.columnLabel s q i)
  have count : (∑ k∈({c} : Finset (Pair n)),volume b s k)=p*m := by simp [volume,p,q,m]
  have le := mono order.le
  have nonzero (i : ℕ) (hi : i<p*m) : 0<q := by
    by_contra! h
    have eq : q=0 := by omega
    simp [m,eq] at hi
  have bound (i : ℕ) (hi : i<p*m) : i<s*q :=
    hi.trans_le (by calc p*m ≤ q*s := Nat.mul_le_mul le (min_le_left _ _)
                         _ = _ := Nat.mul_comm ..)
  refine ⟨F,?_⟩
  dsimp only [validRows]; rw [count]
  constructor
  · intro i hi
    exact ⟨Finset.mem_singleton_self _,order,(Nat.div_lt_iff_lt_mul (lt_min pos (nonzero i hi))).mpr hi,
      Nat.mod_lt _ (nonzero i hi)⟩
  constructor
  · intro i hi j _ eq
    exact WCPSchedule.component_columns s q i j pos (nonzero i hi)
      (congrArg (fun e : E n => e.2.2.2) eq) (congrArg (fun e : E n => e.2.2.1) eq)
  · intro i hi j hj ne row _
    exact ⟨fun l => ne (WCPSchedule.component_rows s q i j pos (nonzero i hi) row l),
      fun v => ne (WCPSchedule.row_columns_injective s q pos (nonzero i hi) i j (bound _ hi) (bound _ hj) row v)⟩

theorem append_rows {n : ℕ} (b : Fin n → ℕ) (s : ℕ) (S : Finset (Pair n)) (c : Pair n)
    (fresh : c∉S) {F G : ℕ → E n} (old : validRows b s S F) (new : validRows b s {c} G) :
    ∃ H : ℕ → E n,validRows b s (insert c S) H := by
  classical
  let A := ∑ k∈S,volume b s k
  let B := volume b s c
  let H (i : ℕ) := if i<A then F i else G (i-A)
  change (∀ i,i<A → _) ∧ (∀ i,i<A → ∀ j,j<A → _) ∧ (∀ i,i<A → ∀ j,j<A → _) at old
  dsimp only [validRows] at new
  simp only [Finset.sum_singleton] at new
  have disj (i j : ℕ) (hi : i<A) (hj : j<B) : pair (F i)≠pair (G j) := by
    have a := (old.1 i hi).1
    have h := Finset.mem_singleton.mp (new.1 j hj).1
    intro e; rw [e,h] at a; exact fresh a
  refine ⟨H,?_⟩
  dsimp only [validRows]; rw [Finset.sum_insert fresh]
  change (∀ i,i<B+A → _) ∧ (∀ i,i<B+A → ∀ j,j<B+A → _) ∧ (∀ i,i<B+A → ∀ j,j<B+A → _)
  constructor
  · intro i hi
    by_cases il : i<A
    · rw [show H i=F i from if_pos il]
      exact ⟨Finset.mem_insert_of_mem (old.1 i il).1,(old.1 i il).2⟩
    · rw [show H i=G (i-A) from if_neg il]
      have h := new.1 (i-A) (show i-A<B by omega)
      exact ⟨Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h.1)),h.2⟩
  constructor
  · intro i hi j hj eq
    by_cases il : i<A <;> by_cases jl : j<A <;> simp only [H,il,jl,↓reduceIte] at eq
    · exact old.2.1 _ il _ jl eq
    · exact False.elim (disj i (j-A) il (by omega) (congrArg pair eq))
    · exact False.elim (disj j (i-A) jl (by omega) (congrArg pair eq.symm))
    · have := new.2.1 (i-A) (show i-A<B by omega) (j-A) (show j-A<B by omega) eq
      omega
  · intro i hi j hj ne row
    by_cases il : i<A <;> by_cases jl : j<A <;> simp only [H,il,jl,↓reduceIte]
    · exact old.2.2 _ il _ jl ne row
    · exact fun eq => False.elim (disj i (j-A) il (by omega) eq)
    · exact fun eq => False.elim (disj j (i-A) jl (by omega) eq.symm)
    · have congr : A+(i-A) ≡ A+(j-A) [MOD s] := by simpa [Nat.add_sub_of_le (Nat.le_of_not_gt il),Nat.add_sub_of_le (Nat.le_of_not_gt jl)] using (show i ≡ j [MOD s] from row)
      exact new.2.2 (i-A) (by omega) (j-A) (by omega) (by omega) (Nat.ModEq.add_left_cancel' A congr)

theorem all_rows {n : ℕ} (b : Fin n → ℕ) (s : ℕ) (pos : 0<s) (mono : Monotone b)
    (i : Fin n) (S : Finset (Pair n)) (lt : ∀ c∈S,c.1<c.2) : ∃ F : ℕ → E n,validRows b s S F := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => (i,i,0,0),?_⟩
    simp [validRows]
  | @insert c T fresh ih =>
    obtain ⟨F,hF⟩ := ih (fun z hz => lt z (Finset.mem_insert_of_mem hz))
    obtain ⟨G,hG⟩ := single_rows b s pos c (lt c (Finset.mem_insert_self ..)) mono
    exact append_rows b s T c fresh hF hG

end WCPRowPlan

namespace WCPRowPlan

theorem array_rows (n s u : ℕ) (b : Fin n → ℕ) (pos : 0<s) (mono : Monotone b)
    (us : s≤u) (cap : s*u ≤ ∑ k,∑ i∈Finset.Iio k,b i*min s (b k)) :
    ∃ F : Fin s × Fin u → E n, Function.Injective F ∧ (∀ z,fits b (F z)) ∧
      ∀ r x y,x≠y → apart (F (r,x)) (F (r,y)) := by
  classical
  let S := Finset.univ.filter (fun c : Pair n => c.1<c.2)
  have sum : (∑ c∈S,volume b s c)=∑ k,∑ i∈Finset.Iio k,b i*min s (b k) := by
    simp only [S,Finset.sum_filter,Fintype.sum_prod_type,volume]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [show Finset.Iio k=Finset.univ.filter (fun i => i<k) by ext; simp,Finset.sum_filter]
  have npos : 0<n := by
    by_contra! zero
    have ne : n=0 := by omega
    subst n; simp at cap
    omega
  obtain ⟨G,hG⟩ := all_rows b s pos mono ⟨0,npos⟩ S (fun c h => (Finset.mem_filter.mp h).2)
  dsimp only [validRows] at hG; rw [sum] at hG
  let e (z : Fin s × Fin u) := z.1.val+s*z.2.val
  have bound (z : Fin s × Fin u) : e z < s*u := by
    have h := Nat.mul_le_mul_left s z.2.isLt
    dsimp only [e]; have := z.1.isLt
    rw [Nat.mul_succ] at h
    omega
  have row (z : Fin s × Fin u) : e z%s=z.1.val := by
    dsimp [e]; rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt z.1.isLt]
  refine ⟨fun z => G (e z),?_,fun z => (hG.1 _ ((bound z).trans_le cap)).2,?_⟩
  · intro x y eq
    have h := hG.2.1 _ ((bound x).trans_le cap) _ ((bound y).trans_le cap) eq
    have r : x.1.val=y.1.val := by rw [←row x,←row y,h]
    have col : x.2.val=y.2.val := by
      dsimp only [e] at h
      rw [r] at h
      exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel h)
    exact Prod.ext (Fin.ext r) (Fin.ext col)
  · intro r x y ne
    have diff : e (r,x)≠e (r,y) := by
      intro eq; apply ne; apply Fin.ext; apply Nat.eq_of_mul_eq_mul_left pos; exact Nat.add_left_cancel eq
    exact hG.2.2 _ ((bound _).trans_le cap) _ ((bound _).trans_le cap) diff ((row (r,x)).trans (row (r,y)).symm)

theorem pairs_identity {n : ℕ} (b : Fin n → ℕ) :
    2*(∑ k,∑ i∈Finset.Iio k,b i*b k)+(∑ i,b i^2)=(∑ i,b i)^2 := by
  classical
  have partition (k : Fin n) : (∑ i,b i*b k)=
      (∑ i∈Finset.Iio k,b i*b k)+b k^2+(∑ i∈Finset.Ioi k,b i*b k) := by
    have sep (i : Fin n) : b i*b k =
        (if i<k then b i*b k else 0)+(if i=k then b i*b k else 0)+(if k < i then b i*b k else 0) := by
      rcases lt_trichotomy i k with h|h|h
      · simp [h,h.ne,h.not_gt]
      · simp [h]
      · simp [h,h.ne',h.not_gt]
    rw [Finset.sum_congr rfl (fun i _ => sep i),Finset.sum_add_distrib,Finset.sum_add_distrib]
    have io : Finset.Iio k=Finset.univ.filter (fun i : Fin n => i<k) := by ext; simp
    have oi : Finset.Ioi k=Finset.univ.filter (fun i : Fin n => k < i) := by ext; simp
    simp [io,oi,Finset.sum_filter,pow_two]
  have eq : (∑ k,∑ i∈Finset.Ioi k,b i*b k)=∑ k,∑ i∈Finset.Iio k,b i*b k := by
    have io (k : Fin n) : Finset.Iio k=Finset.univ.filter (fun i : Fin n => i<k) := by ext; simp
    have oi (k : Fin n) : Finset.Ioi k=Finset.univ.filter (fun i : Fin n => k < i) := by ext; simp
    simp only [io,oi,Finset.sum_filter]
    rw [Finset.sum_comm]; simp_rw [Nat.mul_comm]
  have total : (∑ i,b i)^2=∑ k,∑ i,b i*b k := by
    rw [pow_two,Finset.mul_sum]; simp_rw [Finset.sum_mul]
  rw [total,Finset.sum_congr rfl (fun k _ => partition k),Finset.sum_add_distrib,Finset.sum_add_distrib,eq]
  omega

end WCPRowPlan

namespace WCPRowPlan

def left {n : ℕ} (v : E n) := (pair v,v.2.2.1)
def right {n : ℕ} (v : E n) := (pair v,v.2.2.2)

theorem apart_labels {n : ℕ} {v w : E n} :
    apart v w ↔ left v≠left w ∧ right v≠right w := by
  constructor
  · intro h
    exact ⟨fun e => (h (congrArg Prod.fst e)).1 (congrArg (fun z : Pair n × ℕ => z.2) e),
      fun e => (h (congrArg Prod.fst e)).2 (congrArg (fun z : Pair n × ℕ => z.2) e)⟩
  · intro h e
    exact ⟨fun l => h.1 (Prod.ext e l),fun r => h.2 (Prod.ext e r)⟩

theorem count_union {ι τ κ : Type*} [Fintype τ] [DecidableEq τ] [DecidableEq ι] [DecidableEq κ]
    (S : Finset ι) (l r : ι → τ → κ) (v w : ι → κ)
    (il : ∀ i,Function.Injective (l i)) (ir : ∀ i,Function.Injective (r i)) :
    (Finset.univ.filter (fun z => ∃ i∈S,l i z=v i ∨ r i z=w i)).card ≤ 2*S.card := by
  classical
  let A (i : ι) := Finset.univ.filter (fun z => l i z=v i)
  let B (i : ι) := Finset.univ.filter (fun z => r i z=w i)
  have one (f : τ → κ) (inj : Function.Injective f) (x : κ) :
      (Finset.univ.filter (fun z => f z=x)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact inj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have sub : Finset.univ.filter (fun z => ∃ i∈S,l i z=v i ∨ r i z=w i) ⊆ S.biUnion (fun i => A i ∪ B i) := by
    intro z h; obtain ⟨i,hi,h⟩ := (Finset.mem_filter.mp h).2
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_union.mpr (h.imp
      (fun p => Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩)
      (fun p => Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩))⟩
  calc _ ≤ _ := Finset.card_le_card sub
       _ ≤ ∑ i∈S,(A i ∪ B i).card := Finset.card_biUnion_le
       _ ≤ ∑ _∈S,(2:ℕ) := Finset.sum_le_sum (fun i _ =>
         (Finset.card_union_le ..).trans (Nat.add_le_add (one _ (il i) _) (one _ (ir i) _)))
       _ = _ := by simp [Nat.mul_comm]

theorem conflict_total {n : ℕ} (b : Fin n → ℕ) {α : Type*} [Fintype α] (g : α → E n) (v : E n)
    (good : ∀ z,fits b (g z)) (inj : Function.Injective g)
    (conf : ∀ z,left (g z)=left v ∨ right (g z)=right v) :
    Fintype.card α ≤ b v.1+b v.2.1 := by
  classical
  have same (z : α) : pair (g z)=pair v := (conf z).elim (congrArg Prod.fst) (congrArg Prod.fst)
  have fst (z : α) : (g z).1=v.1 := congrArg (fun t : Pair n => t.1) (same z)
  have snd (z : α) : (g z).2.1=v.2.1 := congrArg (fun t : Pair n => t.2) (same z)
  have other (z : α) (h : (g z).2.2.1≠v.2.2.1) : (g z).2.2.2=v.2.2.2 := by
    rcases conf z with e|e
    · exact (h (congrArg (fun z : Pair n × ℕ => z.2) e)).elim
    · exact congrArg (fun z : Pair n × ℕ => z.2) e
  let tag (z : α) : Fin (b v.1) ⊕ Fin (b v.2.1) := if (g z).2.2.1=v.2.2.1 then
    Sum.inr ⟨(g z).2.2.2,by rw [←snd z]; exact (good z).2.2⟩ else
    Sum.inl ⟨(g z).2.2.1,by rw [←fst z]; exact (good z).2.1⟩
  have ii : Function.Injective tag := by
    intro x y eq
    apply inj
    refine Prod.ext ((fst x).trans (fst y).symm) (Prod.ext ((snd x).trans (snd y).symm) (Prod.ext ?_ ?_))
    · by_cases hx : (g x).2.2.1=v.2.2.1 <;> by_cases hy : (g y).2.2.1=v.2.2.1 <;>
        simp [tag,hx,hy,Fin.ext_iff] at eq
      · exact hx.trans hy.symm
      · exact eq
    · by_cases hx : (g x).2.2.1=v.2.2.1 <;> by_cases hy : (g y).2.2.1=v.2.2.1 <;>
        simp [tag,hx,hy,Fin.ext_iff] at eq
      · exact eq
      · exact (other x hx).trans (other y hy).symm
  simpa using Fintype.card_le_of_injective tag ii

end WCPRowPlan

namespace WCPSchedule

theorem dense_row_permutation (u p q : ℕ) (sum : p+q ≤ u) (A : Fin u → Finset (Fin u))
    (row : ∀ i,(A i)ᶜ.card ≤ p) (col : ∀ j,(Finset.univ.filter (fun i => j∉A i)).card ≤ q) :
    ∃ f : Equiv.Perm (Fin u),∀ i,f i∈A i := by
  classical
  obtain ⟨f,inject,mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective A).mp (by
    intro S
    by_cases small : S.card ≤ q
    · rcases S.eq_empty_or_nonempty with e|⟨i,hi⟩
      · simp [e]
      · have h := row i
        rw [Finset.card_compl,Fintype.card_fin] at h
        have sub : A i ⊆ S.biUnion A := fun z hz => Finset.mem_biUnion.mpr ⟨i,hi,hz⟩
        exact (show S.card ≤ (A i).card by omega).trans (Finset.card_le_card sub)
    · have all : S.biUnion A=Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro j; by_contra bad
        have sub : S ⊆ Finset.univ.filter (fun i => j∉A i) := by
          intro i hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun mem => bad (Finset.mem_biUnion.mpr ⟨i,hi,mem⟩)⟩
        exact small ((Finset.card_le_card sub).trans (col j))
      rw [all]; exact Finset.card_le_card (Finset.subset_univ _))
  exact ⟨Equiv.ofBijective f ⟨inject,Finite.surjective_of_injective inject⟩,mem⟩

theorem support_missing_degree (B s u p h Q : ℕ) (su : B+s ≤ u) (xy : p+h ≤ B)
    (square : p^2+h^2 ≤ Q) (feasible : 2*(s*u)+Q ≤ B^2) :
    min (2*s) (p+h)+2*s ≤ u := by
  by_cases large : 3*s ≤ B
  · have z := min_le_left (2*s) (p+h)
    omega
  have sb : s ≤ B := by
    by_contra! small
    have z := Nat.mul_le_mul_left s su
    nlinarith [Nat.mul_self_lt_mul_self small]
  have plus : p+h ≤ B-s := by
    have xb : (p+h)^2 ≤ 2*Q := by
      have z := sq_nonneg ((p:ℤ)-(h:ℤ))
      zify at square ⊢; nlinarith
    have dif : (B-s)+s=B := Nat.sub_add_cancel sb
    by_contra! no
    have bad := Nat.mul_self_lt_mul_self no
    have z := Nat.mul_le_mul_left s su
    nlinarith [Nat.mul_le_mul_right B (show B ≤ 3*s by omega),
      Nat.mul_le_mul_left s (show B ≤ 3*s by omega),congrArg (fun x : ℕ => x*x) dif,
      congrArg (fun x : ℕ => x*s) dif,congrArg (fun x : ℕ => x*B) dif]
  have z := min_le_right (2*s) (p+h)
  omega

end WCPSchedule

namespace WCPRowPlan

theorem vertical_permutations (n s u : ℕ) (b : Fin n → ℕ) (two : 2*s ≤ u)
    (room : ∀ i j : Fin n,i<j → min (2*s) (b i+b j)+2*s ≤ u)
    (F : Fin s × Fin u → E n) (inj : Function.Injective F) (fitsF : ∀ z,fits b (F z))
    (rows : ∀ r x y,x≠y → apart (F (r,x)) (F (r,y))) :
    ∃ p : Fin s → Equiv.Perm (Fin u),∀ i j : Fin s,i≠j → ∀ z,apart (F (i,p i z)) (F (j,p j z)) := by
  classical
  let L (i : Fin s) (z : Fin u) := left (F (i,z))
  let R (i : Fin s) (z : Fin u) := right (F (i,z))
  have il (i : Fin s) : Function.Injective (L i) := by
    intro x y h; by_contra ne; exact (apart_labels.mp (rows i x y ne)).1 h
  have ir (i : Fin s) : Function.Injective (R i) := by
    intro x y h; by_contra ne; exact (apart_labels.mp (rows i x y ne)).2 h
  let ok (T : Finset (Fin s)) (p : Fin s → Equiv.Perm (Fin u)) :=
    ∀ i∈T,∀ j∈T,i≠j → ∀ z,apart (F (i,p i z)) (F (j,p j z))
  have induction_step (T : Finset (Fin s)) : ∃ p,ok T p := by
    induction T using Finset.induction_on with
    | empty => exact ⟨fun _ => 1,by simp [ok]⟩
    | @insert r T fresh ih =>
      obtain ⟨p,prev⟩ := ih
      let G (i : Fin s) (z : Fin u) := F (i,p i z)
      let bad (x z : Fin u) := ∃ i∈T,left (G i z)=L r x ∨ right (G i z)=R r x
      let A (x : Fin u) := (Finset.univ.filter (bad x))ᶜ
      have tlim : T.card ≤ s := by simpa using Finset.card_le_univ T
      have bound₁ (x : Fin u) : (A x)ᶜ.card ≤ u-2*s := by
        let Z := Finset.univ.filter (bad x)
        have prelim := (count_union T (fun i z => left (G i z)) (fun i z => right (G i z))
          (fun _ => L r x) (fun _ => R r x) (fun i => (il i).comp (p i).injective)
          (fun i => (ir i).comp (p i).injective)).trans (Nat.mul_le_mul_left 2 tlim)
        have small : Z.card ≤ 2*s := by
          convert! prelim using 2 <;> ext z <;> simp [Z,bad]
        have witness (z : Z) : ∃ i∈T,left (G i z.val)=L r x ∨ right (G i z.val)=R r x :=
          (Finset.mem_filter.mp z.property).2
        choose w wt hit using witness
        let g (z : Z) := G (w z) z.val
        have gg : Function.Injective g := by
          intro y z e
          have eq := inj e
          have i : w y=w z := congrArg Prod.fst eq
          have j : p (w y) y.val=p (w z) z.val := congrArg Prod.snd eq
          rw [i] at j; exact Subtype.ext ((p _).injective j)
        have degree : Z.card ≤ b (F (r,x)).1+b (F (r,x)).2.1 := by
          simpa using conflict_total b g (F (r,x)) (fun z => fitsF _) gg hit
        have h := room _ _ (fitsF (r,x)).1
        have le := (Nat.le_min.mpr ⟨small,degree⟩)
        change (Zᶜ)ᶜ.card ≤ _; rw [compl_compl]; omega
      have bound₂ (z : Fin u) : (Finset.univ.filter (fun x => z∉A x)).card ≤ 2*s := by
        let Y := Finset.univ.filter (fun x => ∃ i∈T,L r x=left (G i z) ∨ R r x=right (G i z))
        have prelim := count_union T (fun _ => L r) (fun _ => R r)
          (fun i => left (G i z)) (fun i => right (G i z)) (fun _ => il r) (fun _ => ir r)
        have h : Y.card≤2*T.card := by
          convert! prelim using 2 <;> ext x <;> simp [Y]
        have eq : Finset.univ.filter (fun x => z∉A x)=Y := by
          ext x; simp only [Y,A,bad,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_compl,not_not]
          constructor <;> rintro ⟨i,hi,v⟩ <;> exact ⟨i,hi,v.imp Eq.symm Eq.symm⟩
        rw [eq]; exact h.trans (Nat.mul_le_mul_left 2 tlim)
      obtain ⟨f,legal⟩ := WCPSchedule.dense_row_permutation u (u-2*s) (2*s) (by omega) A bound₁ bound₂
      let p' := Function.update p r f.symm
      have old (i : Fin s) (hi : i∈T) : p' i=p i :=
        Function.update_of_ne (show i≠r by rintro rfl; exact fresh hi) _ _
      have new : p' r=f.symm := Function.update_self ..
      have cross (i : Fin s) (hi : i∈T) (z : Fin u) : apart (F (i,p i z)) (F (r,f.symm z)) := by
        have lic := legal (f.symm z)
        rw [f.apply_symm_apply] at lic
        have nbad : ¬bad (f.symm z) z := by simpa [A] using lic
        apply apart_labels.mpr
        exact ⟨fun e => nbad ⟨i,hi,Or.inl e⟩,fun e => nbad ⟨i,hi,Or.inr e⟩⟩
      refine ⟨p',?_⟩
      intro i hi j hj ne z
      rcases Finset.mem_insert.mp hi with ei|hi <;> rcases Finset.mem_insert.mp hj with ej|hj
      · exact (ne (ei.trans ej.symm)).elim
      · subst i; rw [new,old _ hj]; exact apart_symm (cross j hj z)
      · subst j; rw [new,old _ hi]; exact cross i hi z
      · rw [old _ hi,old _ hj]; exact prev _ hi _ hj ne z
  obtain ⟨p,h⟩ := induction_step Finset.univ
  exact ⟨p,fun i j ne z => h _ (Finset.mem_univ _) _ (Finset.mem_univ _) ne z⟩

end WCPRowPlan

open WCPRowPlan

theorem op1056_balanced_pair_rectangle_schedule (n s u : ℕ) (b : Fin n → ℕ) (pos : 1 ≤ s)
    (mono : Monotone b) (room : (∑ i,b i)+s ≤ u)
    (capacity : s*u ≤ ∑ k,∑ i∈Finset.Iio k,b i*min s (b k)) :
    ∃ f : Fin s × Fin u → Fin n × Fin n × ℕ × ℕ,
      Function.Injective f ∧
      (∀ z,(f z).1 < (f z).2.1 ∧ (f z).2.2.1 < b (f z).1 ∧ (f z).2.2.2 < b (f z).2.1) ∧
      ∀ z z',z≠z' → (z.1=z'.1 ∨ z.2=z'.2) → (f z).1=(f z').1 → (f z).2.1=(f z').2.1 →
        (f z).2.2.1≠(f z').2.2.1 ∧ (f z).2.2.2≠(f z').2.2.2 := by
  classical
  let B := ∑ i,b i
  let Q := ∑ i,b i^2
  have feasible : 2*(s*u)+Q ≤ B^2 := by
    have raw : (∑ k,∑ i∈Finset.Iio k,b i*min s (b k)) ≤ ∑ k,∑ i∈Finset.Iio k,b i*b k :=
      Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (min_le_right _ _)))
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (capacity.trans raw)) Q).trans (pairs_identity b).le
  have sb : s ≤ B := by
    by_contra! lt
    change B+s ≤ u at room
    have h := Nat.mul_le_mul_left s room
    have zz := Nat.mul_self_lt_mul_self lt
    nlinarith
  have two : 2*s ≤ u := by change B+s ≤ u at room; omega
  have sum_pair (f : Fin n → ℕ) (i j : Fin n) (ij : i<j) : f i+f j ≤ ∑ k,f k := by
    have s₁ := Finset.single_le_sum (s:=Finset.univ.erase j) (f:=f) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨ij.ne,Finset.mem_univ _⟩)
    have s₂ := Finset.sum_erase_add Finset.univ f (Finset.mem_univ j)
    omega
  have constraints (i j : Fin n) (ij : i<j) : min (2*s) (b i+b j)+2*s ≤ u :=
    WCPSchedule.support_missing_degree B s u (b i) (b j) Q room (sum_pair b i j ij)
      (sum_pair (fun k => b k^2) i j ij) feasible
  obtain ⟨F,inj,good,rows⟩ := array_rows n s u b pos mono (by omega) capacity
  obtain ⟨p,cols⟩ := vertical_permutations n s u b two constraints F inj good rows
  let e (z : Fin s × Fin u) := (z.1,p z.1 z.2)
  refine ⟨fun z => F (e z),?_,fun z => good _,?_⟩
  · intro x y eq
    have h := inj eq
    have h₁ := congrArg (fun v : Fin s × Fin u => v.1) h
    have hr : x.1=y.1 := h₁
    have c : p x.1 x.2=p y.1 y.2 := congrArg Prod.snd h
    rw [hr] at c
    exact Prod.ext hr ((p _).injective c)
  · intro z z' ne align i j
    obtain ⟨r,x⟩ := z; obtain ⟨r',y⟩ := z'
    have eq : WCPRowPlan.pair (F (e (r,x)))=WCPRowPlan.pair (F (e (r',y))) := Prod.ext i j
    by_cases rr : r=r'
    · subst r'
      have xy : x≠y := fun h => ne (Prod.ext rfl h)
      exact rows r _ _ ((p r).injective.ne xy) eq
    · have xy : x=y := align.resolve_left rr
      subst y; exact cols r r' rr x eq
