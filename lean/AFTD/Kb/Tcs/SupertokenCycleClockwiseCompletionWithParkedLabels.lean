import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraph

/-!
# supertoken_cycle_clockwise_completion_with_parked_labels

Topic: graphs   Node: 9da299938e3c

Provenance: helper lemma. Independent routing argument for odd-cycle Conjecture 4.5 in arXiv:2611.06275 (OP-1169).

Suppose active labels on a cycle have a common clockwise travel budget, a running progress counter whose order agrees with clockwise separation, and prescribed goals at the remaining clockwise distance. Already parked labels leave at least one slot at every vertex, and there is a vacancy. The active labels finish in exactly the sum of their remaining distances.
-/

open SimpleGraph Finset Fin.CommRing
namespace TokenCycleFIFO
variable {n k s m : ℕ} [NeZero n]
private abbrev load (x : Fin k → Fin n) (v : Fin n) := (univ.filter fun i => x i = v).card
private abbrev C (n k s : ℕ) := {x : Fin k → Fin n // ∀ v, load x v ≤ s}
private abbrev ordered (A : Finset (Fin k)) (x : Fin k → Fin n) (r : Fin k → ℕ) :=
  ∀ i ∈ A, ∀ j ∈ A, x i ≠ x j → r j ≤ r i + (x j - x i).val
private abbrev parked (A : Finset (Fin k)) (x : Fin k → Fin n) (s : ℕ) :=
  ∀ v, (univ.filter fun i => i ∉ A ∧ x i = v).card < s
private abbrev rem (A : Finset (Fin k)) (m : ℕ) (r : Fin k → ℕ) := ∑ i ∈ A, (m-r i)

theorem oneVal (hn : 2 ≤ n) : (1 : Fin n).val = 1 := by
  simp [Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n)]

private theorem nextAdj (hn : 2 ≤ n) (v : Fin n) : (cycleGraph n).Adj v (v+1) := by
  rw [cycleGraph_adj']
  exact Or.inr (by simpa only [add_sub_cancel_left] using oneVal hn)

theorem minusVal {u v : Fin n} (ne : v ≠ u) :
    (v-(u+1)).val + 1 = (v-u).val := by
  have hn : v-u ≠ 0 := sub_ne_zero.mpr ne
  have hp : 0 < (v-u).val := Nat.pos_of_ne_zero (fun h => hn (Fin.ext h))
  rw [show v-(u+1) = (v-u)-1 by abel, Fin.val_sub_one_of_ne_zero hn]
  omega

theorem wrapVal (hn : 2 ≤ n) (u : Fin n) : (u-(u+1)).val + 1 = n := by
  rw [show u-(u+1) = -1 by abel,Fin.val_neg]
  have ne : (1 : Fin n) ≠ 0 := fun e => by have h := congrArg Fin.val e; rw [oneVal hn] at h; contradiction
  rw [if_neg ne,oneVal hn]
  omega

private theorem ordered_update (hn : 2 ≤ n) (hm : m < n) (A : Finset (Fin k))
    (x : Fin k → Fin n) (r : Fin k → ℕ) (i : Fin k) (hi : i ∈ A)
    (bound : ∀ j ∈ A, r j ≤ m) (ord : ordered A x r)
    (first : ∀ j ∈ A, x j = x i → r i ≤ r j) :
    ordered A (Function.update x i (x i+1)) (Function.update r i (r i+1)) := by
  intro a ha b hb ne
  by_cases eq : a = i
  · subst a
    have eb : b ≠ i := fun h => ne (h ▸ rfl)
    simp only [Function.update_self,Function.update_of_ne eb] at ne ⊢
    by_cases co : x b = x i
    · rw [co]
      have := wrapVal hn (x i)
      have := bound b hb
      omega
    · have := minusVal co
      have := ord i hi b hb (Ne.symm co)
      omega
  · simp only [Function.update_of_ne eq] at ne ⊢
    by_cases eb : b = i
    · subst b
      simp only [Function.update_self] at ne ⊢
      by_cases co : x a = x i
      · rw [co,add_sub_cancel_left,oneVal hn]
        have := first a ha co
        omega
      · have h : (x i - x a).val + 1 = ((x i + 1) - x a).val := by
          have e := minusVal (u := x a) (v := x i+1) ne.symm
          rwa [show (x i+1)-(x a+1)=x i-x a by abel] at e
        have := ord a ha i hi co
        omega
    · simp only [Function.update_of_ne eb] at ne ⊢
      exact ord a ha b hb ne

private theorem noEntry (y : C n k s) {S : Finset (Fin k)} (sc : S.card=s) {w : Fin n}
    (keep : ∀ l ∈ S, y.val l=w) (i : Fin k) (hi : i ∉ S) : y.val i ≠ w := by
  classical
  intro eq
  have sub : insert i S ⊆ univ.filter (fun j => y.val j=w) := by
    intro l hl
    apply mem_filter.mpr
    exact ⟨mem_univ _, (mem_insert.mp hl).elim (fun h => h ▸ eq) (keep l)⟩
  have hle := (card_le_card sub).trans (y.property w)
  simp [hi,sc] at hle

private theorem movable (hn : 2 ≤ n) (x y : C n k s) (A : Finset (Fin k))
    (r : Fin k → ℕ) (bound : ∀ i ∈ A, r i ≤ m) (ord : ordered A x.val r)
    (target : ∀ i ∈ A, y.val i=x.val i+((m-r i : ℕ):Fin n))
    (still : ∀ i ∉ A, x.val i=y.val i) (pk : parked A x.val s)
    (hole : ∃ v, load x.val v < s) (todo : ∃ i ∈ A, r i < m) :
    ∃ i ∈ A, r i < m ∧ load x.val (x.val i+1) < s ∧
      ∀ j ∈ A, x.val j=x.val i → r i ≤ r j := by
  classical
  let U (v : Fin n) := ∃ i ∈ A, x.val i=v ∧ r i < m
  have can : ∃ v, U v ∧ load x.val (v+1) < s := by
    by_contra! dead
    have prop (v : Fin n) (uv : U v) : U (v+1) := by
      have full := le_antisymm (x.property (v+1)) (dead v uv)
      by_contra none
      have fixed (j : Fin k) (hj : x.val j=v+1) : y.val j=v+1 := by
        by_cases ja : j ∈ A
        · have h : r j=m := by
            have := bound j ja
            by_contra! e
            exact none ⟨j,ja,hj,by omega⟩
          simp [target j ja,h,hj]
        · exact (still j ja).symm.trans hj
      obtain ⟨i,ia,iv,un⟩ := uv
      have active : ∃ j ∈ A, x.val j=v+1 := by
        by_contra! e
        have eq : (univ.filter fun j => j ∉ A ∧ x.val j=v+1) =
            (univ.filter fun j => x.val j=v+1) := by
          ext j
          simp only [mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
          exact fun hv ja => e j ja hv
        have := pk (v+1)
        rw [eq] at this
        exact (Nat.ne_of_lt this) full
      obtain ⟨j,ja,jv⟩ := active
      have ne := (nextAdj hn v).ne
      have ord' := ord i ia j ja (by simpa only [iv,jv] using ne)
      rw [iv,jv,add_sub_cancel_left,oneVal hn] at ord'
      have fin : r j=m := by
        have := bound j ja
        by_contra! e
        exact none ⟨j,ja,jv,by omega⟩
      have d : m-r i=1 := by omega
      have yi : y.val i=v+1 := by simpa [target i ia,d,iv]
      exact noEntry y (S := univ.filter fun j => x.val j=v+1) full
        (fun l hl => fixed l (mem_filter.mp hl).2) i
        (fun h => ne (iv.symm.trans (mem_filter.mp h).2)) yi
    obtain ⟨i,ia,ri⟩ := todo
    have all (t : ℕ) : U (x.val i+(t:Fin n)) := by
      induction t with
      | zero => simpa using (show U (x.val i) from ⟨i,ia,rfl,ri⟩)
      | succ t ih => simpa [Nat.cast_succ,add_assoc] using prop _ ih
    obtain ⟨v,hv⟩ := hole
    have hu := all (v-1-x.val i).val
    rw [Fin.cast_val_eq_self,show x.val i + (v-1-x.val i) = v-1 by abel] at hu
    have := dead (v-1) hu
    rw [sub_add_cancel] at this
    omega
  obtain ⟨v,⟨i,ia,iv,ri⟩,room⟩ := can
  let S := A.filter fun j => x.val j=v
  have im : i∈S := mem_filter.mpr ⟨ia,iv⟩
  obtain ⟨l,hl,min⟩ := exists_min_image S r ⟨i,im⟩
  obtain ⟨la,lv⟩ := mem_filter.mp hl
  exact ⟨l,la,lt_of_le_of_lt (min i im) ri,lv ▸ room,
    fun j ja jv => min j (mem_filter.mpr ⟨ja,jv.trans lv⟩)⟩

private theorem upd (x : Fin k → Fin n) (i : Fin k) (w v : Fin n) :
    load (Function.update x i w) v + (if x i = v then 1 else 0) =
    load x v + (if w = v then 1 else 0) := by
  classical
  simp only [load,card_filter]
  rw [← insert_erase (mem_univ i) (s := (univ : Finset (Fin k)))]
  simp only [sum_insert, notMem_erase, not_false_eq_true, Function.update_self]
  have he : ∀ j ∈ (univ : Finset (Fin k)).erase i,
      (if Function.update x i w j = v then 1 else 0 : ℕ) = (if x j = v then 1 else 0) := by
    intro j hj; rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [sum_congr rfl he]
  omega

private def move (x : C n k s) (i : Fin k) (w : Fin n) (hw : load x.val w < s) : C n k s :=
  ⟨Function.update x.val i w, by
    classical
    intro v
    have hh := upd x.val i w v
    have hv := x.property v
    split_ifs at hh with a b b <;> subst_vars <;> omega⟩

private theorem legal (x : C n k s) (i : Fin k) (w : Fin n) (hw : load x.val w < s)
    (ha : (cycleGraph n).Adj (x.val i) w) :
    (supertoken_graph (cycleGraph n) k s).Adj x (move x i w hw) := by
  exact ⟨i,by simpa [move] using ha,fun j ne => by simp [move,Function.update_of_ne ne]⟩

private theorem complete (hn : 2 ≤ n) (hm : m < n) (y : C n k s) (A : Finset (Fin k))
    (N : ℕ) (x : C n k s) (r : Fin k → ℕ) (total : rem A m r=N)
    (bound : ∀ i ∈ A, r i ≤ m) (ord : ordered A x.val r)
    (target : ∀ i ∈ A, y.val i=x.val i+((m-r i : ℕ):Fin n))
    (still : ∀ i ∉ A, x.val i=y.val i) (pk : parked A x.val s)
    (hole : ∃ v, load x.val v < s) :
    ∃ p : (supertoken_graph (cycleGraph n) k s).Walk x y, p.length=N := by
  classical
  induction N generalizing x r with
  | zero =>
    have all : ∀ i ∈ A, m-r i=0 := Finset.sum_eq_zero_iff.mp total
    have eq : x=y := Subtype.ext (funext fun i => by
      by_cases ia : i ∈ A
      · simpa [all i ia] using (target i ia).symm
      · exact still i ia)
    subst y
    exact ⟨.nil,rfl⟩
  | succ N ih =>
    have todo : ∃ i ∈ A, r i < m := by
      by_contra! e
      have z : rem A m r=0 := sum_eq_zero fun i hi => Nat.sub_eq_zero_of_le (e i hi)
      omega
    obtain ⟨i,ia,ri,room,first⟩ := movable hn x y A r bound ord target still pk hole todo
    let w := x.val i+1
    let z := move x i w room
    let f := Function.update r i (r i+1)
    have diag := nextAdj hn (x.val i)
    have adj := legal x i w room diag
    have fsum : rem A m f=N := by
      have e : ∑ j ∈ A.erase i, (m-f j) = ∑ j ∈ A.erase i, (m-r j) := by
        apply sum_congr rfl
        intro j hj
        simp [f,Function.update_of_ne (ne_of_mem_erase hj)]
      unfold rem at total ⊢
      rw [← insert_erase ia] at total ⊢
      simp only [notMem_erase,sum_insert,not_false_eq_true] at total ⊢
      rw [e]
      simp only [f,Function.update_self]
      omega
    obtain ⟨walk,len⟩ := ih z f fsum (by
      intro j ja
      by_cases e : j=i
      · subst j; simpa [f] using (show r i+1 ≤ m by omega)
      · simpa [f,Function.update_of_ne e] using bound j ja)
      (ordered_update hn hm A x.val r i ia bound ord first) (by
        intro j ja
        by_cases e : j=i
        · subst j
          have d : m-r i=(m-(r i+1))+1 := by omega
          rw [target i ia,d]
          simp [z,move,w,f,Nat.cast_succ,add_comm,add_left_comm,add_assoc]
        · simpa [z,move,f,Function.update_of_ne e] using target j ja) (by
        intro j ja
        have e : j ≠ i := fun h => ja (h ▸ ia)
        simpa [z,move,Function.update_of_ne e] using still j ja) (by
        intro v
        have e : (univ.filter fun j => j ∉ A ∧ z.val j=v) =
            (univ.filter fun j => j ∉ A ∧ x.val j=v) := by
          ext j
          by_cases ji : j=i
          · subst j; simp [ia]
          · simp [z,move,Function.update_of_ne ji]
        rw [e]
        exact pk v) (by
        refine ⟨x.val i,?_⟩
        have h := upd x.val i w (x.val i)
        have nw : w ≠ x.val i := diag.ne.symm
        rw [if_pos rfl,if_neg nw] at h
        have := x.property (x.val i)
        change load (Function.update x.val i w) (x.val i) < s
        omega)
    exact ⟨.cons adj walk,by simp [len]⟩

end TokenCycleFIFO

theorem supertoken_cycle_clockwise_completion_with_parked_labels (n k s m : ℕ) [NeZero n]
    (hn : 2 ≤ n) (hm : m < n)
    (x y : {f : Fin k → Fin n // ∀ v, (Finset.univ.filter (fun i => f i=v)).card ≤ s})
    (A : Finset (Fin k)) (r : Fin k → ℕ) (bound : ∀ i ∈ A, r i ≤ m)
    (ord : ∀ i ∈ A, ∀ j ∈ A, x.val i ≠ x.val j → r j ≤ r i+(x.val j-x.val i).val)
    (target : ∀ i ∈ A, y.val i=x.val i+Fin.ofNat n (m-r i))
    (still : ∀ i ∉ A, x.val i=y.val i)
    (parked : ∀ v, (Finset.univ.filter (fun i => i ∉ A ∧ x.val i=v)).card < s)
    (hole : ∃ v, (Finset.univ.filter (fun i => x.val i=v)).card < s) :
    ∃ p : (supertoken_graph (SimpleGraph.cycleGraph n) k s).Walk x y,
      p.length=∑ i ∈ A, (m-r i) := by
  exact TokenCycleFIFO.complete hn hm y A _ x r rfl bound ord target still parked hole
