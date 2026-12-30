import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_adaptive_linked_repairs

Topic: social_choice   Node: 4cb3121cb880

Provenance: helper lemma. IN-3506, OP-22. Approval rankings, arXiv:2007.01795 §7.1 Q2. Construction for the residual case of ejr_adaptive_high_purchases using ejr_three_purchase_lists. When the early marks have affordable fresh union one must still justify the hypotheses for every subsequent J. The auxiliary EJRThree.fromLinked permits a single suitable Q.

For natural n,a,t with t≥4 let S be a voter set among n, D and J disjoint subsets, F a family of subsets of S of size at least (t+1)n/(ta) in cross-multiplied form, and M a disjoint list in F avoiding J and meeting every member of F. Start voters in D with two hits, in J with one, others with zero. Write b for the initial count, m for mark multiplicity. A list is packed if its marked intersections are pairwise disjoint and it avoids marked voters in D. Let U be unmarked voters outside D, including each such voter in S occurring more than t/2 times in some packed list from F. Require each member of F avoiding marked voters in D to meet U in at most n/a voters in cross-multiplied form. Consider any packed list Q from F of degrees q with 2q≤t on unmarked voters in D and 2q+b≤t+1 on other unmarked voters in S. Call a demand unmet if every voter in it has b+(t−1)m+2q below t+1. Suppose whenever each unmet demand contains an unmarked voter outside D with b+2q=t, every pair of unmet demands intersecting on a mark shares such a voter. Then a list from F containing every mark gives every demand a voter at t+1 hits or more with n times its length plus a times the sizes of D and J at most a times the sum on S of final hits clipped at t.
-/

namespace EJRThree
open Finset
set_option maxHeartbeats 1600000
variable {n a t : ℕ} {S D J : Finset (Fin n)} {F : Finset (Finset (Fin n))}
variable {M Q R : Blocks n}

lemma more (L : Blocks n) (H : Finset (Fin n)) (i : Fin n) :
    deg (H::L) i = deg L i + if i ∈ H then 1 else 0 := by
  by_cases g : i ∈ H <;> simp [deg,g]

lemma nil (i : Fin n) : deg [] i = 0 := by simp [deg]

lemma priceSum (L : Blocks n) (c : Fin n → ℕ) (k : ℕ)
    (h : ∀ G ∈ L, G ⊆ S ∧ k ≤ (∑ i ∈ G, c i)*a) :
    L.length*k ≤ (∑ i ∈ S, c i*deg L i)*a := by
  induction L with
  | nil => simp [nil]
  | cons G L ih =>
    have h0 := h G (by simp)
    have e : S.filter (fun i => i ∈ G) = G := by
      ext i
      exact mem_filter.trans ⟨And.right,fun a => ⟨h0.1 a,a⟩⟩
    have h1 := ih (fun B b => h B (by simp [b]))
    simp only [List.length_cons,more,mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,
      ← sum_filter,e,Nat.succ_mul,add_mul]
    linarith only [h1,h0.2]

lemma valid (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (l : inside F M) : claim S a t M := by
  have k := priceSum (a:=a) (S:=S) M (fun _ => t) ((t+1)*n) (by
    intro G g
    obtain ⟨u,w⟩ := h G (l G g)
    refine ⟨u,?_⟩
    rw [sum_const,smul_eq_mul,mul_assoc]
    exact w)
  rw [← mul_sum] at k
  unfold claim
  linarith only [k]

def price (t : ℕ) (U : Finset (Fin n)) (i : Fin n) := if i ∈ U then t-1 else t

lemma funded {U : Finset (Fin n)}
    (ht : 4≤t) (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (l : inside F R) (y : ∀ G ∈ R, (G ∩ U).card*a ≤ n) :
    pay S (price t U) R a t := by
  have k := priceSum (a:=a) (S:=S) R (price t U) (t*n) (by
    intro G g
    obtain ⟨u,z⟩ := h G (l G g)
    have e : (∑ i ∈ G, price t U i) + (G ∩ U).card = G.card*t := by
      have eq : G.filter (fun i => i ∈ U) = G ∩ U := by ext; simp
      have v : (∑ i ∈ G, if i ∈ U then (1:ℕ) else 0) = (G ∩ U).card := by
        rw [← sum_filter,eq,sum_const,smul_eq_mul,mul_one]
      rw [← v,← sum_add_distrib]
      calc
        _ = ∑ _i ∈ G, t := sum_congr rfl (fun i _ => by unfold price; split_ifs <;> omega)
        _ = _ := by rw [sum_const,smul_eq_mul]
    refine ⟨u,?_⟩
    linarith only [z,congrArg (fun b => b*a) e,y G g])
  unfold pay
  linarith only [k]

def room (t m b q : ℕ) :=
  if m = 1 then (if b = 2 then q=0 else q≤1) else if b=2 then 2*q≤t else 2*q+b≤t+1

def allowed (t m b q r : ℕ) :=
  if m = 1 then (if b = 2 then r=0 else q+r≤1)
  else if b=2 then q+r<t else q+r+b≤t+1

lemma allow_zero (ht : 4≤t) (m b q : ℕ) (_hb : b≤2) (h : room t m b q) :
    allowed t m b q 0 := by
  unfold allowed
  unfold room at h
  split_ifs at * <;> omega

lemma fill (ht : 4≤t) (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (cross : ∀ G ∈ F, ∃ i ∈ G, deg M i=1)
    (_mark : ∀ i ∈ S, deg M i=1 → start D J i≠1)
    (w : ∀ i ∈ S, room t (deg M i) (start D J i) (deg Q i)) :
    ∃ R, inside F R ∧ (∀ i ∈ S, allowed t (deg M i) (start D J i) (deg Q i) (deg R i)) ∧
       meets F D J t (second t M Q R) := by
  let ok (R : Blocks n) := inside F R ∧
    ∀ i ∈ S, allowed t (deg M i) (start D J i) (deg Q i) (deg R i)
  have walk (k : ℕ) (L : Blocks n) (hL : ok L)
      (bd : (S.filter fun i => deg L i=0).card ≤ k) :
      ∃ R, ok R ∧ meets F D J t (second t M Q R) := by
    induction k using Nat.strong_induction_on generalizing L with
    | h k ih =>
      by_cases solved : meets F D J t (second t M Q L)
      · exact ⟨L,hL,solved⟩
      unfold meets at solved
      push Not at solved
      obtain ⟨G,g,bad⟩ := solved
      have up (i) (ig : i ∈ G) :
          start D J i + (t*deg M i+deg Q i+deg L i) < t+1 := by
        simpa only [second,plus,often] using bad i ig
      have ol : ok (G::L) := by
        refine ⟨?_,?_⟩
        · intro B z
          rcases List.mem_cons.mp z with e|e
          · exact e.symm ▸ g
          exact hL.1 B e
        intro i hi
        have x := hL.2 i hi
        rw [more]
        by_cases s : i ∈ G
        · have b := up i s
          rw [if_pos s]
          unfold allowed at x ⊢
          by_cases h1 : deg M i=1
          · rw [h1,mul_one] at b
            rw [if_pos h1]
            split_ifs <;> omega
          rw [if_neg h1]
          split_ifs <;> omega
        simpa only [if_neg s,add_zero] using x
      have smaller : (S.filter fun i => deg (G::L) i=0).card <
          (S.filter fun i => deg L i=0).card := by
        obtain ⟨i,ig,h1⟩ := cross G g
        have u := up i ig
        rw [h1,mul_one] at u
        apply card_lt_card
        constructor
        · intro j z
          simp only [mem_filter,more] at z ⊢
          exact ⟨z.1,by omega⟩
        · intro sub
          have va := sub (show i ∈ S.filter (fun i => deg L i=0) from
            mem_filter.mpr ⟨(h _ g).1 ig,by omega⟩)
          simp [more,ig] at va
      exact ih _ (smaller.trans_le bd) (G::L) ol le_rfl
  have z : ok [] := by
    refine ⟨by simp [inside],?_⟩
    intro i hi
    rw [nil]
    exact allow_zero ht _ _ _ (by unfold start; split_ifs <;> omega) (w i hi)
  obtain ⟨L,⟨u,v⟩,g⟩ := walk _ [] z le_rfl
  exact ⟨L,u,v,g⟩

def blocked (M Q : Blocks n) (D J : Finset (Fin n)) (t : ℕ) (G : Finset (Fin n)) :=
  G.filter fun i => deg M i=0 ∧ start D J i≤1 ∧ start D J i + 2*deg Q i=t

def ready (M Q : Blocks n) (D J : Finset (Fin n)) (F : Finset (Finset (Fin n))) (t : ℕ) :=
  ∀ G ∈ F, (∀ i ∈ G, start D J i + ((t-1)*deg M i + 2*deg Q i) < t+1) →
    (blocked M Q D J t G).Nonempty

lemma firstRound (ht : 4≤t) (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (cross : ∀ G ∈ F, ∃ i ∈ G, deg M i=1)
    (w : ∀ i ∈ S, deg M i ≤ 1) (D J : Finset (Fin n)) :
    ∃ Q, inside F Q ∧ (∀ i ∈ S, room t (deg M i) (start D J i) (deg Q i)) ∧
       ready M Q D J F t := by
  let ok (L : Blocks n) := inside F L ∧
    ∀ i ∈ S, room t (deg M i) (start D J i) (deg L i)
  have walk (k : ℕ) (L : Blocks n) (hL : ok L)
      (bd : (S.filter fun i => deg L i=0).card ≤ k) :
      ∃ Q, ok Q ∧ ready M Q D J F t := by
    induction k using Nat.strong_induction_on generalizing L with
    | h k ih =>
      by_cases solved : ready M L D J F t
      · exact ⟨L,hL,solved⟩
      unfold ready at solved
      push Not at solved
      obtain ⟨G,g,up,never⟩ := solved
      have ol : ok (G::L) := by
        refine ⟨?_,?_⟩
        · intro B z
          rcases List.mem_cons.mp z with e|e
          · subst B; exact g
          exact hL.1 B e
        intro i hi
        rw [more]
        by_cases s : i ∈ G
        · have b := up i s
          rw [if_pos s]
          have lt : start D J i ≤ 2 := by unfold start; split_ifs <;> omega
          unfold room
          by_cases h1 : deg M i=1
          · rw [h1,mul_one] at b
            rw [if_pos h1]; split_ifs <;> omega
          rw [if_neg h1]
          have zero : deg M i=0 := by have := w i hi; omega
          rw [zero,mul_zero] at b
          split_ifs
          · omega
          have ne : start D J i + 2*deg L i ≠ t := by
            intro e
            have z : i ∈ blocked M L D J t G := mem_filter.mpr ⟨s,zero,by omega,e⟩
            rw [never] at z
            exact notMem_empty i z
          omega
        simpa only [if_neg s,add_zero] using hL.2 i hi
      have smaller : (S.filter fun i => deg (G::L) i=0).card <
          (S.filter fun i => deg L i=0).card := by
        obtain ⟨i,ig,h1⟩ := cross G g
        have u := up i ig
        rw [h1,mul_one] at u
        apply card_lt_card
        constructor
        · intro j z
          simp only [mem_filter,more] at z ⊢
          exact ⟨z.1,by omega⟩
        · intro sub
          have va := sub (show i ∈ S.filter (fun i => deg L i=0) from
            mem_filter.mpr ⟨(h _ g).1 ig,by omega⟩)
          simp [more,ig] at va
      exact ih _ (smaller.trans_le bd) (G::L) ol le_rfl
  have z : ok [] := by
    refine ⟨by simp [inside],?_⟩
    intro i hi
    rw [nil]
    have lt : start D J i ≤ 2 := by unfold start; split_ifs <;> omega
    unfold room; split_ifs <;> omega
  obtain ⟨L,⟨u,v⟩,g⟩ := walk _ [] z le_rfl
  exact ⟨L,u,v,g⟩

def enough (t m b q p : ℕ) :=
  if m=1 then (if b=2 then p=0 else q+p≤1)
  else if b=2 then (p=0 ∨ 2*q+p<t) else 2*q+p+b≤t+1

def packed (M L : Blocks n) (S D : Finset (Fin n)) :=
  ∀ i ∈ S, deg M i=1 → deg L i ≤ 1 ∧ (i ∈ D → deg L i=0)

def linked (M Q : Blocks n) (D J : Finset (Fin n))
    (F : Finset (Finset (Fin n))) (t : ℕ) :=
  ∀ G ∈ F, ∀ H ∈ F, (∃ i ∈ G, i ∈ H ∧ deg M i=1) →
    (∀ i ∈ G, start D J i + ((t-1)*deg M i + 2*deg Q i) < t+1) →
    (∀ i ∈ H, start D J i + ((t-1)*deg M i + 2*deg Q i) < t+1) →
    ∃ j ∈ blocked M Q D J t G, j ∈ blocked M Q D J t H

lemma patch (ht : 4≤t) (hQ : ∀ i ∈ S, room t (deg M i) (start D J i) (deg Q i))
    (hq : ready M Q D J F t) (comp : linked M Q D J F t) :
    ∃ P, inside F P ∧ (∀ i ∈ S, enough t (deg M i) (start D J i) (deg Q i) (deg P i)) ∧
       meets F D J t (first t M Q P) := by
  classical
  let missing (L : Blocks n) := F.filter fun G =>
    ∀ i ∈ G, start D J i + ((t-1)*deg M i + 2*deg Q i + deg L i) < t+1
  let ok (L : Blocks n) := inside F L ∧
    (∀ i ∈ S, enough t (deg M i) (start D J i) (deg Q i) (deg L i)) ∧
    ∀ H ∈ missing L, ∀ i ∈ H, deg M i=1 → deg L i=0
  have walk (k : ℕ) (L : Blocks n) (hL : ok L) (bd : (missing L).card ≤ k) :
      ∃ P, ok P ∧ meets F D J t (first t M Q P) := by
    induction k using Nat.strong_induction_on generalizing L with
    | h k ih =>
      by_cases miss : (missing L).Nonempty
      swap
      · refine ⟨L,hL,?_⟩
        intro G g
        by_contra! bad
        apply miss
        refine ⟨G,mem_filter.mpr ⟨g,?_⟩⟩
        intro i ig
        have l := bad i ig
        simp only [first,plus,often] at l
        omega
      obtain ⟨G,gsmall⟩ := miss
      obtain ⟨g,up⟩ := mem_filter.mp gsmall
      have sub : missing (G::L) ⊆ missing L := by
        intro H v
        obtain ⟨u,bad⟩ := mem_filter.mp v
        refine mem_filter.mpr ⟨u,?_⟩
        intro i s
        have j := bad i s
        rw [more] at j
        omega
      have shortG (i) (ig : i ∈ G) :
          start D J i + ((t-1)*deg M i + 2*deg Q i) < t+1 := by
        have := up i ig; omega
      obtain ⟨j,jb⟩ := hq G g shortG
      have served (j) (jb : j ∈ blocked M Q D J t G) (H) (u : H ∈ missing (G::L)) (b : j ∈ blocked M Q D J t H) : False := by
        obtain ⟨jg,jm,_,jq⟩ := mem_filter.mp jb
        have v := (mem_filter.mp u).2 j (mem_filter.mp b).1
        rw [more,if_pos jg,jm,mul_zero] at v
        omega
      have ol : ok (G::L) := by
        refine ⟨?_,?_,?_⟩
        · intro B z
          rcases List.mem_cons.mp z with e|e
          · subst B; exact g
          exact hL.1 B e
        · intro i hi
          rw [more]
          by_cases s : i ∈ G
          · have b := up i s
            rw [if_pos s]
            unfold enough
            by_cases h1 : deg M i=1
            · rw [h1,mul_one] at b
              rw [if_pos h1,hL.2.2 G gsmall i s h1]
              split_ifs <;> omega
            rw [if_neg h1]
            split_ifs <;> omega
          simpa only [if_neg s,add_zero] using hL.2.1 i hi
        intro H u i iH mi
        have e := sub u
        have mh := mem_filter.mp e
        rw [more,hL.2.2 H e i iH mi]
        by_cases s : i ∈ G
        · obtain ⟨v,hv,hv'⟩ := comp G g H mh.1 ⟨i,s,iH,mi⟩ shortG (by
            intro k kh
            have := mh.2 k kh
            omega)
          exact (served v hv H u hv').elim
        rw [if_neg s]
      have smaller : (missing (G::L)).card < (missing L).card := by
        apply card_lt_card
        exact ⟨sub,fun z => served j jb G (z gsmall) jb⟩
      exact ih _ (smaller.trans_le bd) (G::L) ol le_rfl
  have z : ok [] := by
    refine ⟨by simp [inside],?_,by simp [nil]⟩
    intro i hi
    have l := hQ i hi
    unfold room at l
    rw [nil]
    unfold enough
    split_ifs at * <;> omega
  obtain ⟨L,⟨u,v,_⟩,g⟩ := walk _ [] z le_rfl
  exact ⟨L,u,v,g⟩

lemma join_cfg (_ht : 4≤t) (m b q p r : ℕ) (_hb : b≤2) (h : room t m b q)
    (u : enough t m b q p) (k : allowed t m b q r) : good t m b q p r := by
  unfold good
  unfold room at h
  unfold enough at u
  unfold allowed at k
  split_ifs at * <;> omega

lemma priceOK {U : Finset (Fin n)} {L : Blocks n}
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (y : ∀ G ∈ F, (∀ i ∈ G, deg M i=1 → i ∉ D) → (G ∩ U).card*a ≤ n)
    (l : inside F L) (pack : packed M L S D) (G) (g : G ∈ L) : (G ∩ U).card*a ≤ n := by
  apply y G (l G g)
  intro i ig mi d
  have z := (pack i ((h G (l G g)).1 ig) mi).2 d
  have he : G ∈ L.filter (fun U => decide (i ∈ U)) :=
    List.mem_filter.mpr ⟨g,decide_eq_true ig⟩
  have v : 0 < deg L i := List.length_pos_iff.mpr (fun e => by rw [e] at he; exact List.not_mem_nil he)
  omega

end EJRThree
open EJRThree Finset

lemma EJRThree.fromLinked {n a t : ℕ} (ht : 4≤t)
    (S D J U : Finset (Fin n)) (F : Finset (Finset (Fin n))) (M : Blocks n)
    (ds : D ⊆ S) (js : J ⊆ S) (dj : Disjoint D J)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (ma : inside F M) (w : ∀ i ∈ S, deg M i ≤ 1)
    (mark : ∀ i ∈ S, deg M i=1 → i ∉ J)
    (cross : ∀ G ∈ F, ∃ i ∈ G, deg M i=1)
    (out : ∀ i ∈ U, deg M i=0 ∧ i ∉ D)
    (y : ∀ G ∈ F, (∀ i ∈ G, deg M i=1 → i ∉ D) → (G ∩ U).card*a ≤ n)
    (sparse : ∀ L, inside F L → packed M L S D →
      ∀ i ∈ S, deg M i=0 → i ∉ D → i ∉ U → 2*deg L i ≤ t)
    (Q : Blocks n) (q : inside F Q)
    (hq : ∀ i ∈ S, room t (deg M i) (start D J i) (deg Q i))
    (qr : ready M Q D J F t) (comp : linked M Q D J F t) :
    ∃ L : List (Finset (Fin n)), (∀ G ∈ L, G ∈ F) ∧ (∀ G ∈ M, G ∈ L) ∧
      let v := fun i => (if i ∈ D then 2 else if i ∈ J then 1 else 0) +
        (L.filter fun G => decide (i ∈ G)).length
      L.length*n + (D.card + J.card)*a ≤ ∑ i ∈ S, min t (v i)*a ∧
      ∀ G ∈ F, ∃ i ∈ G, t+1 ≤ v i := by
  have mn (i) (hi : i ∈ S) (u : deg M i=1) : start D J i≠1 := by
    by_cases d : i ∈ D <;> simp [start,d,mark i hi u]
  obtain ⟨P,p,hp,x⟩ := patch ht hq qr comp
  obtain ⟨R,r,hr,b⟩ := fill ht h cross mn hq
  have z : meets F D J t (third t M R) := by
    intro G g
    obtain ⟨i,ig,l⟩ := cross G g
    refine ⟨i,ig,?_⟩
    rw [third,plus,often,l,mul_one]
    omega
  have packs {L : Blocks n} (l : ∀ i ∈ S, deg M i=1 →
      if start D J i=2 then deg L i=0 else deg Q i+deg L i≤1) :
      packed M L S D ∧ packed M (Q++L) S D := by
    constructor <;> intro i hi mi
    · have ok := l i hi mi
      by_cases id' : i ∈ D
      · simp [start,id',mark i hi mi] at ok; omega
      simp [start,id',mark i hi mi] at ok
      exact ⟨by omega,fun a => (id' a).elim⟩
    rw [plus]
    have ok := l i hi mi
    have lq := hq i hi
    by_cases id' : i ∈ D
    · simp [room,mi,start,id'] at lq ok
      omega
    simp [start,id',mark i hi mi] at ok
    exact ⟨by omega,fun a => (id' a).elim⟩
  obtain ⟨pa,pq⟩ := packs (L:=P) (by
    intro i hi mi
    simpa only [enough,mi,if_true] using hp i hi)
  obtain ⟨ra,rq⟩ := packs (L:=R) (by
    intro i hi mi
    simpa only [allowed,mi,if_true] using hr i hi)
  have bound {L : Blocks n} (l : inside F L) (pk : packed M (Q++L) S D) (i)
      (hi : i ∈ S) (mi : deg M i=0) (d : i ∉ D) (iu : i ∉ U) :
      2*(deg Q i+deg L i)≤t := by
    rw [← plus]
    apply sparse _ _ pk i hi mi d iu
    intro G g
    rcases List.mem_append.mp g with l'|l'
    · exact q G l'
    exact l G l'
  apply ejr_three_purchase_lists ht S D J F M Q P R ds js dj ma q p r (price t U)
    (valid h ma) (valid h q) (funded ht h p (priceOK h y p pa))
    (funded ht h r (priceOK h y r ra)) _ x b z
  intro i hi
  refine ⟨w i hi,mn i hi,join_cfg ht _ _ _ _ _ (by unfold start; split_ifs <;> omega)
    (hq i hi) (hp i hi) (hr i hi),?_⟩
  unfold permitted price
  by_cases iu : i ∈ U
  · obtain ⟨m,d⟩ := out i iu
    by_cases j : i ∈ J <;> simp [m,d,start,iu,j]
  rw [if_neg iu]
  split
  · rfl
  next bad =>
    have mi : deg M i=0 := by have := w i hi; omega
    have d : i ∉ D := by intro id'; exact bad (.inr (by simp [start,id']))
    exact .inr ⟨rfl,bound p pq i hi mi d iu,bound r rq i hi mi d iu⟩

theorem ejr_adaptive_linked_repairs {n a t : ℕ} (ht : 4≤t)
    (S D J U : Finset (Fin n)) (F : Finset (Finset (Fin n))) (M : Blocks n)
    (ds : D ⊆ S) (js : J ⊆ S) (dj : Disjoint D J)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (ma : inside F M) (w : ∀ i ∈ S, deg M i ≤ 1)
    (mark : ∀ i ∈ S, deg M i=1 → i ∉ J)
    (cross : ∀ G ∈ F, ∃ i ∈ G, deg M i=1)
    (out : ∀ i ∈ U, deg M i=0 ∧ i ∉ D)
    (y : ∀ G ∈ F, (∀ i ∈ G, deg M i=1 → i ∉ D) → (G ∩ U).card*a ≤ n)
    (sparse : ∀ L, inside F L → packed M L S D →
      ∀ i ∈ S, deg M i=0 → i ∉ D → i ∉ U → 2*deg L i ≤ t)
    (comp : ∀ Q, inside F Q → (∀ i ∈ S, room t (deg M i) (start D J i) (deg Q i)) →
      ready M Q D J F t → linked M Q D J F t) :
    ∃ L : List (Finset (Fin n)), (∀ G ∈ L, G ∈ F) ∧ (∀ G ∈ M, G ∈ L) ∧
      let v := fun i => (if i ∈ D then 2 else if i ∈ J then 1 else 0) +
        (L.filter fun G => decide (i ∈ G)).length
      L.length*n + (D.card + J.card)*a ≤ ∑ i ∈ S, min t (v i)*a ∧
      ∀ G ∈ F, ∃ i ∈ G, t+1 ≤ v i := by
  obtain ⟨Q,q,hq,qr⟩ := firstRound ht h cross w D J
  exact EJRThree.fromLinked ht S D J U F M ds js dj h ma w mark cross out y sparse
    Q q hq qr (comp Q q hq qr)
