import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsBoundedDegreeWordGap
import AFTD.Kb.GameTheoryEconomics.MmsMatchingProtectedLossCollision
import AFTD.Kb.GameTheoryEconomics.MmsRobustProtectedLossCollision
import AFTD.Kb.GameTheoryEconomics.MmsLargeProtectedLossCollision
import AFTD.Kb.GameTheoryEconomics.MmsIntersectingWordGap
import AFTD.Kb.GameTheoryEconomics.MmsCrossIntersectionReveal
import AFTD.Kb.GameTheoryEconomics.MmsForbiddenLightReveal

/-!
# mms_bounded_degree_star_concentration

Topic: fair_division   Node: df612b8c2595

Provenance: helper lemma. OP-4106, session 4 of subadditive_half_mms. Derived here for the protected loss argument in state/campaigns/subadditive_half_mms/session4.md. Compare arXiv:2612.31277 §4, arXiv:1904.02595 and arXiv:2610.29044 on direct products and arXiv:2203.13379 on spread families.

Assume q ≥ 2000000, 20000000 log²(100q) ≤ q, 100000000D ≤ q and 128(D+1) log(q+1) ≤ q with natural logs. Take words of length q+1 on q symbols. A label is a coordinate and a symbol. R is a symmetric relation on labels at different coordinates, including both orders, with at most D partners for each label. A word is valid when it avoids R. Let p be a map of the coordinates, d a distinguished coordinate and f a coloring of words by coordinates, independent of the entry at d, assigning d exactly to the invalid words. Suppose two words of the same color i other than d which agree at i must agree somewhere outside i and p(i). Then some coordinate h other than d and a set of at least 1999q²/2000 labels have the following property. For each such label (i,a), h differs from i and p(i), and all words of color i taking a at i have the same prescribed symbol at h, which may depend on the label.
-/

set_option maxHeartbeats 2700000
set_option maxRecDepth 24000

namespace MmsLarge
noncomputable section
open Classical Finset

lemma unfil {α : Type} {s : Finset α} {a : α} {P : α → Prop} {dec : DecidablePred P}
    (h : a ∈ @Finset.filter α P dec s) : P a := by
  letI : DecidablePred P := dec
  exact (Finset.mem_filter.mp h).2

structure Sparse (I : Type) [Fintype I] (q D : ℕ) where
  rel : I → Fin q → I → Fin q → Prop
  ne : ∀ i a j b, rel i a j b → i ≠ j
  rev : ∀ i a j b, rel i a j b → rel j b i a
  deg : ∀ i a, (univ.filter fun k : L I q => rel i a k.1 k.2).card ≤ D

structure Room (q D : ℕ) : Prop where
  big : 2000000 ≤ q
  log : 20000000*(Real.log (100*(q:ℝ)))^2 ≤ q
  deg : 100000000*D ≤ q
  size : 128*((D:ℝ)+1)*Real.log ((q:ℝ)+1) ≤ q

namespace Sparse
variable {I : Type} {q D : ℕ} [Fintype I] [DecidableEq I] [NeZero q]
variable (M : Sparse I q D)

def net : MmsNetwork.Net I q D where
  adj i a := univ.filter fun k => M.rel i a k.1 k.2
  sym i a j b h := mem_filter.mpr ⟨mem_univ _,M.rev _ _ _ _ (mem_filter.mp h).2⟩
  ne i a j b h := M.ne _ _ _ _ (mem_filter.mp h).2
  deg := M.deg

def free (x : X I q) := ∀ i j, ¬ M.rel i (x i) j (x j)
def G (x : X I q) := flag (M.free x)

lemma mem_allowed (x : X I q) : x ∈ M.net.allowed ↔ M.free x := by
  simp [MmsNetwork.Net.allowed,MmsNetwork.Net.domain,net,free]

lemma weights (s : Finset (X I q)) (f : X I q → ℝ)
    (e : ∀ x, f x = flag (x ∈ s)) :
    av f = (s.card:ℝ) / Fintype.card (X I q) := by
  unfold av
  congr 1
  simp only [e,flag_eq,←sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter]

lemma avg : av M.G = (M.net.allowed.card:ℝ) / Fintype.card (X I q) :=
  weights _ _ fun x => by rw [M.mem_allowed]; rfl

lemma some_free (room : Room q D) : 0 < av M.G := by
  have pq0 : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have deg : 1000*D ≤ q := by have := room.deg; omega
  let B : MmsNetwork.Lists I q := fun _ => ∅
  have step (S : Finset I) (u : X I q) : 0 < MmsNetwork.mass (M.net.domain S B u) := by
    induction S using Finset.strongInductionOn generalizing u with
    | _ S ih =>
      rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
      · have a : u ∈ M.net.domain ∅ B u := by simp [MmsNetwork.Net.domain]
        unfold MmsNetwork.mass
        exact_mod_cast card_pos.mpr ⟨_,a⟩
      have e := (M.net.fiber_bound deg S B (by simp [B]) u i hi 0).2
      have r := ih _ (erase_ssubset hi) (Function.update u i 0)
      simp only [B,card_empty,Nat.cast_zero,sub_zero] at e r
      exact lt_of_lt_of_le (by positivity) e
  have a : 0 < (M.net.allowed.card:ℝ) := step univ (fun _ => 0)
  rw [avg]
  positivity

lemma one_mass (room : Room q D) (l : L I q) :
    av (fun x => flag (x l.1 = l.2) * M.G x) ≤ 2/(q:ℝ)*av M.G := by
  have deg : 1000*D ≤ q := by have := room.deg; omega
  have e := (M.net.star deg l.1 l.2).2
  rw [M.avg,←mul_div_assoc,weights (MmsNetwork.fiber M.net.allowed l.1 l.2)]
  · exact div_le_div_of_nonneg_right e (by positivity)
  intro x
  simp only [MmsNetwork.fiber,mem_filter,M.mem_allowed,G]
  by_cases h : x l.1 = l.2 <;> simp [flag,h]

lemma relative (room : Room q D) (size : Fintype.card I ≤ q+1)
    (P : X I q → Prop) (v : ∀ x, P x → M.free x)
    (hit : ∀ x y, P x → P y → ∃ i, x i = y i)
    (weak : ∀ i a, ∃ x, P x ∧ x i ≠ a) :
    av (fun x => flag (P x)) ≤ 99/100/(q:ℝ)*av M.G := by
  let F := univ.filter P
  have mem (x) : x ∈ F ↔ P x := by simp [F]
  have deg : 1000*D ≤ q := by have := room.deg; omega
  have sz : 8*((D:ℝ)+1)*Real.log ((q:ℝ)+1) ≤ q := by
    linarith only [room.size,show (0:ℝ) ≤ q by positivity]
  have t := MmsReveal.word_limit (by have := room.big; omega : 100 ≤ q) size room.log
    (Q:=M.net.admissible) (M.net.next_step deg sz) F M.net.allowed (M.net.ready size)
    (fun x hx => (M.mem_allowed x).mpr (v x ((mem _).mp hx))) (M.net.ready_slice size)
    (fun i a => (M.net.star deg i a).1) (M.net.two deg)
    (fun x hx y hy => hit _ _ ((mem _).mp hx) ((mem _).mp hy))
    (by simpa only [mem] using weak)
  rw [M.avg,←mul_div_assoc,weights F _ (fun x => by rw [mem])]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold MmsReveal.wt at t
  have pq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  field_simp
  linarith only [t]

def away (i j : I) : Sparse I q D where
  rel u a v b := u ≠ i ∧ u ≠ j ∧ v ≠ i ∧ v ≠ j ∧ M.rel u a v b
  ne _ _ _ _ h := M.ne _ _ _ _ h.2.2.2.2
  rev _ _ _ _ h := ⟨h.2.2.1,h.2.2.2.1,h.1,h.2.1,M.rev _ _ _ _ h.2.2.2.2⟩
  deg u a := le_trans (card_le_card fun _ h =>
    mem_filter.mpr ⟨mem_univ _,(unfil h).2.2.2.2⟩) (M.deg u a)

lemma away_agree (i j : I) (x y : X I q) (e : ∀ k, k ≠ i → k ≠ j → x k = y k)
    (h : M.free x) : (M.away i j).free y := by
  rintro u v ⟨ui,uj,vi,vj,w⟩
  apply h u v
  rw [e u ui uj,e v vi vj]
  exact w

lemma off (i j : I) (u : I) (hu : u = i ∨ u = j) (x : X I q) (a : Fin q) :
    (M.away i j).G (Function.update x u a) = (M.away i j).G x := by
  have e (k) (ki : k ≠ i) (kj : k ≠ j) : Function.update x u a k = x k :=
    Function.update_of_ne (fun r => hu.elim (fun t => ki (r.trans t)) (fun t => kj (r.trans t))) _ _
  apply congrArg flag
  apply propext
  constructor
  · rintro h b c ⟨bi,bj,ci,cj,w⟩
    exact h b c ⟨bi,bj,ci,cj,by rw [e _ bi bj,e _ ci cj]; exact w⟩
  rintro h b c ⟨bi,bj,ci,cj,w⟩
  rw [e _ bi bj,e _ ci cj] at w
  exact h b c ⟨bi,bj,ci,cj,w⟩


def cap := 1000001/1000000 * av M.G
lemma cap_pos (room : Room q D) : 0 < M.cap :=
  mul_pos (by norm_num) (M.some_free room)

def danger (N : Sparse I q D) (s : Finset (L I q)) (x : X I q) :=
  (∑ k ∈ s, flag (x k.1 = k.2)) * N.G x

lemma hazard (room : Room q D) (s : Finset (L I q)) (small : s.card ≤ D) :
    av (M.danger s) ≤ av M.G / 50000000 := by
  have h := sum_le_sum (s:=s) fun l _ => M.one_mass room l
  rw [sum_const,nsmul_eq_mul] at h
  unfold danger
  simp only [sum_mul,distribute]
  apply h.trans
  have big : 100000000 * (s.card:ℝ) ≤ q := by
    exact_mod_cast (Nat.mul_le_mul_left 100000000 small).trans room.deg
  have pos := M.some_free room
  have pq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  field_simp
  <;> nlinarith only [big,mul_le_mul_of_nonneg_right big pos.le]

lemma stable (s : Finset (L I q)) (i : I) (h : ∀ k ∈ s, k.1 ≠ i)
    (N : Sparse I q D) (offi : ∀ x b, N.G (Function.update x i b) = N.G x)
    (x : X I q) (b) : N.danger s (Function.update x i b) = N.danger s x := by
  unfold danger
  rw [offi]
  congr 1
  exact sum_congr rfl fun k hk => by rw [Function.update_of_ne (h _ hk)]

lemma costs (s : Finset (L I q)) (k : L I q) (m : k ∈ s) (x : X I q)
    (hit : x k.1 = k.2) : M.G x ≤ M.danger s x := by
  nth_rw 1 [←one_mul (M.G x)]
  refine mul_le_mul_of_nonneg_right ?_ (flag_nonneg _)
  have h := single_le_sum (s:=s) (f:=fun k : L I q => flag (x k.1=k.2))
    (fun _ _ => flag_nonneg _) m
  rwa [show flag _ = 1 from if_pos hit] at h

lemma danger_nn (s : Finset (L I q)) (x) : 0 ≤ M.danger s x :=
  mul_nonneg (sum_nonneg fun _ _ => flag_nonneg _) (flag_nonneg _)

def incident (i j : I) (x : X I q) := (M.away i j).danger (M.net.adj i (x i)) x

lemma incident_cost (room : Room q D) (i j : I) (N : Sparse I q D)
    (offi : ∀ x b, N.G (Function.update x i b) = N.G x) :
    av (fun x => N.danger (M.net.adj i (x i)) x) ≤ av N.G / 50000000 := by
  let B (a : Fin q) := N.danger (M.net.adj i a)
  have e (x : X I q) :
      N.danger (M.net.adj i (x i)) x = ∑ a, flag (a=x i)*B a x := by
    simp [flag_eq,B]
  simp_rw [e]
  rw [distribute]
  have t (a : Fin q) :
      av (fun x => flag (a=x i)*B a x) ≤ 1/(q:ℝ)*(av N.G / 50000000) := by
    rw [fixed i a (B a) (stable _ i (fun k hk => (M.net.ne _ _ _ _ hk).symm) N offi)]
    exact mul_le_mul_of_nonneg_left (N.hazard room _ (M.deg i a)) (by positivity)
  have w := sum_le_sum (s:=univ) fun a _ => t a
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at w
  have pq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  exact w.trans_eq (by field_simp)

lemma Away (i j : I) (x : X I q) (N : Sparse I q D) (h : N = M.away i j)
    {A B : ℝ} (a : 0 ≤ A) (b : 0 ≤ B)
    (ai : ∀ k, M.rel i (x i) k (x k) → N.G x ≤ A)
    (bj : ∀ k, M.rel j (x j) k (x k) → N.G x ≤ B) :
    N.G x ≤ M.G x + A + B := by
  have d : 0 ≤ M.G x := flag_nonneg _
  by_cases n : N.free x
  case neg => rw [show N.G x = 0 from if_neg n]; positivity
  by_cases v : M.free x
  · rw [show M.G x = 1 from if_pos v,show N.G x = 1 from if_pos n]; linarith
  unfold free at v
  push Not at v
  obtain ⟨k,l,r⟩ := v
  by_cases ki : k=i
  · rw [ki] at r; linarith [ai _ r]
  by_cases kj : k=j
  · rw [kj] at r; linarith [bj _ r]
  by_cases li : l=i
  · rw [li] at r; linarith [ai _ (M.rev _ _ _ _ r)]
  by_cases lj : l=j
  · rw [lj] at r; linarith [bj _ (M.rev _ _ _ _ r)]
  rw [h] at n
  exact (n k l ⟨ki,kj,li,lj,r⟩).elim

lemma away_cost (room : Room q D) (i j : I) : av (M.away i j).G ≤ M.cap := by
  let N := M.away i j
  have e (x) : N.G x ≤ M.G x + N.danger (M.net.adj i (x i)) x +
      N.danger (M.net.adj j (x j)) x := by
    apply M.Away i j x N rfl (N.danger_nn ..) (N.danger_nn ..)
    · exact fun k r => N.costs _ (k,x k) (mem_filter.mpr ⟨mem_univ _,r⟩) x rfl
    exact fun k r => N.costs _ (k,x k) (mem_filter.mpr ⟨mem_univ _,r⟩) x rfl
  have a := mono e
  rw [plus,plus] at a
  have b := M.incident_cost room i j N (M.off _ _ _ (Or.inl rfl))
  have c := M.incident_cost room j i N (M.off _ _ _ (Or.inr rfl))
  change av N.G ≤ 1000001/1000000 * av M.G
  linarith only [a,b,c,M.some_free room]

def ext (l : L I q) (j : I) := (M.net.adj l.1 l.2).filter fun k => k.1 ≠ j

lemma ext_cost (room : Room q D) (N : Sparse I q D) (l : L I q) (j : I) :
    av (N.danger (M.ext l j)) ≤ av N.G / 50000000 :=
  N.hazard room _ ((card_filter_le _ _).trans (M.deg _ _))

lemma ext_free (l : L I q) (j u : I) (hu : u = l.1 ∨ u = j)
    (N : Sparse I q D) (offi : ∀ x b, N.G (Function.update x u b) = N.G x)
    (x : X I q) (a : Fin q) :
    N.danger (M.ext l j) (Function.update x u a) = N.danger (M.ext l j) x := by
  apply stable _ _ _ _ offi
  intro k hk
  obtain ⟨v,n⟩ := mem_filter.mp hk
  exact fun e => hu.elim (fun h => M.net.ne _ _ _ _ v (e.trans h).symm) (fun h => n (e.trans h))

lemma fixed_hit (l k : L I q) (x : X I q) (N : Sparse I q D)
    (a : x l.1 = l.2) (b : x k.1 = k.2) (ok : ¬M.rel l.1 l.2 k.1 k.2)
    (u : I) (r : M.rel l.1 (x l.1) u (x u)) :
    N.G x ≤ N.danger (M.ext l k.1) x := by
  rw [a] at r
  refine N.costs _ (u,x u) (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,r⟩,?_⟩) x rfl
  change u ≠ k.1
  intro e
  rw [e,b] at r
  exact ok r

lemma relative_weak (room : Room q D) (size : Fintype.card I ≤ q+1)
    {p : I → I} {f : Loss I q} {d : I} (ok : Partial d p f)
    (valid : ∀ x, f x ≠ d → M.free x)
    {l : L I q} (weak : l ∉ stars p f) (ne : l.1 ≠ d) : mass f l ≤ 99/100 * (M.cap * unit q) := by
  have nq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have pc := M.cap_pos room
  have hq := room.big
  by_cases e : ∃ x, own f x = l
  case neg =>
    push Not at e
    simp only [mass,flag, e, if_false,zero,unit]
    positivity
  let R (x : X I q) := ∃ y, own f y = l ∧ ∀ j, j ≠ l.1 → j ≠ p l.1 → y j = x j
  let g (x) := flag (R x)
  have projection (x : X I q) (j : I) (nj : j = l.1 ∨ j = p l.1) (a : Fin q) :
      g (Function.update x j a) = g x := by
    apply congrArg flag
    apply propext
    have eq (i) (hi : i ≠ l.1) (hp : i ≠ p l.1) :
        (Function.update x j a) i = x i :=
      Function.update_of_ne (fun e => nj.elim (fun t => hi (e.trans t)) (fun t => hp (e.trans t))) _ _
    simp only [R]
    exact exists_congr fun y => and_congr_right fun _ =>
      forall_congr' fun i => forall_congr' fun hi => forall_congr' fun hp => by rw [eq i hi hp]
  have h1 (x y) (hx : g x ≠ 0) (hy : g y ≠ 0) : ∃ i, x i = y i := by
    obtain ⟨a,ha,ea⟩ := (show R x from flag_ne hx)
    obtain ⟨b,hb,eb⟩ := (show R y from flag_ne hy)
    obtain ⟨j,ne,np,eq⟩ := ok a b (fun e => ne ((own_src ha).1.symm.trans e)) (ha.trans hb.symm)
    rw [(own_src ha).1] at ne np
    exact ⟨j,(ea j ne np).symm.trans (eq.trans (eb j ne np))⟩
  have proj (x) (hx : own f x = l) : g x = 1 :=
    if_pos (show R x from ⟨x,hx,fun _ _ _ => rfl⟩)
  have h2 (j : I) (a : Fin q) : ∃ x, g x ≠ 0 ∧ x j ≠ a := by
    by_cases nj : j = l.1 ∨ j = p l.1
    · haveI : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.mpr (by omega)
      obtain ⟨b,hb⟩ := exists_ne a
      obtain ⟨x,hx⟩ := e
      exact ⟨Function.update x j b,by rw [projection _ _ nj,proj x hx]; norm_num, by simpa⟩
    push Not at nj
    by_contra! bad
    exact weak (mem_filter.mpr ⟨mem_univ _,(j,a),nj.1,nj.2,fun x hx =>
      bad x (by rw [proj x hx]; norm_num)⟩)
  let N := M.away l.1 (p l.1)
  have v (x) (hx : g x ≠ 0) : N.free x := by
    obtain ⟨y,hy,eq⟩ := (show R x from flag_ne hx)
    exact M.away_agree _ _ y x eq (valid _ (fun h => ne ((own_src hy).1.symm.trans h)))
  have H := N.relative room size R (fun x hx => v x (by simp [g,flag,hx]))
    (fun x y hx hy => h1 x y (by simp [g,flag,hx]) (by simp [g,flag,hy]))
    (by
      intro j a
      obtain ⟨x,hx,ne⟩ := h2 j a
      exact ⟨x,flag_ne hx,ne⟩)
  have small : av g ≤ 99/100/(q:ℝ)*M.cap :=
    H.trans (mul_le_mul_of_nonneg_left (M.away_cost room _ _) (by positivity))
  have bound (x : X I q) : flag (own f x = l) ≤ flag (l.2=x l.1) * g x := by
    by_cases hx : own f x = l
    · rw [proj x hx]; simp [flag,hx,(own_src hx).2]
    rw [show flag (own f x = l) = 0 by simp [flag,hx]]
    exact mul_nonneg (flag_nonneg _) (flag_nonneg _)
  have r := mono bound
  rw [fixed _ _ g (fun x => projection x _ (Or.inl rfl))] at r
  apply r.trans
  unfold unit
  field_simp
  <;> field_simp at small
  <;> linarith only [small]

def paid (t : L I q → L I q) (l : L I q) (x : X I q) :=
  flag (active t l x) * M.G x

lemma pay_bound (room : Room q D) (t : L I q → L I q) (l : L I q) (ne : (t l).1 ≠ l.1) :
    av (M.paid t l) ≤ M.cap * unit q := by
  let N := M.away l.1 (t l).1
  have r := independent_event t l ne N.G (M.off _ _)
  have b (x) : M.paid t l x ≤ flag (active t l x) * N.G x :=
    mul_le_mul_of_nonneg_left (flag_le (M.away_agree _ _ x x (fun _ _ _ => rfl))) (flag_nonneg _)
  rw [mul_comm]
  exact (mono b).trans (r.le.trans
    (mul_le_mul_of_nonneg_left (M.away_cost room _ _) (by unfold unit; positivity)))

lemma paid_mass (room : Room q D) {p : I → I} {f : Loss I q} {t : L I q → L I q} {l : L I q}
    (h : Points p f l (t l)) (valid : ∀ x, own f x = l → M.free x) :
    mass f l ≤ M.cap * unit q := by
  refine le_trans ?_ (M.pay_bound room t l h.1)
  apply mono
  intro x
  by_cases e : own f x = l
  · simp [paid,flag,e,capture h x e,G,valid x e]
  rw [show flag (own f x = l) = 0 from if_neg e]
  exact mul_nonneg (flag_nonneg _) (flag_nonneg _)

def rivalV (S : Finset (L I q)) (t : L I q → L I q) (l : L I q) (x : X I q) :=
  flag (rival S t l x) * M.G x

lemma rival_off (S : Finset (L I q)) (t : L I q → L I q) (l : L I q)
    (i : I) (hi : i = l.1 ∨ i = (t l).1) (x : X I q) (b : Fin q) :
    flag (rival S t l (Function.update x i b)) = flag (rival S t l x) := by
  apply congrArg flag
  apply propext
  unfold rival
  apply exists_congr
  intro d
  apply and_congr_right
  intro _
  apply and_congr_right
  intro sep
  have nd : misses t d i := hi.elim (fun h => h.symm ▸ sep.1) (fun h => h.symm ▸ sep.2)
  unfold active
  rw [Function.update_of_ne nd.1.symm,Function.update_of_ne nd.2.symm]

lemma discount (room : Room q D) {p : I → I} {f : Loss I q} {t : L I q → L I q} {l : L I q}
    (S : Finset (L I q)) (h : Points p f l (t l))
    (valid : ∀ x, own f x = l → M.free x) :
    mass f l * av (M.rivalV S t l) ≤
      M.cap * (av (fun x => flag (active t l x) * flag (rival S t l x) * M.G x) +
        unit q * (M.cap/1000000)) := by
  have cp := M.cap_pos room
  have un : 0 ≤ unit q := by unfold unit; positivity
  by_cases ex : ∃ x, own f x = l
  case neg =>
    push Not at ex
    rw [show mass f l = 0 by simp [mass,flag,ex,zero],zero_mul]
    apply mul_nonneg cp.le
    exact add_nonneg (nn fun x => mul_nonneg
      (mul_nonneg (flag_nonneg _) (flag_nonneg _)) (flag_nonneg _))
      (mul_nonneg un (by positivity))
  obtain ⟨w,hw⟩ := ex
  have ok : ¬ M.rel l.1 l.2 (t l).1 (t l).2 := by
    obtain ⟨e,g⟩ := capture h w hw
    rw [e,g]
    exact valid w hw _ _
  let N := M.away l.1 (t l).1
  let r (x) := flag (rival S t l x)
  let a (x) := flag (active t l x)
  let B := N.danger (M.ext l (t l).1)
  let C := N.danger (M.ext (t l) l.1)
  have c1 := independent_event t l h.1 (fun x => r x * N.G x) (by
    intro i hi x b
    exact congrArg₂ (· * ·) (rival_off S t l i hi x b) (M.off _ _ i hi x b))
  have c2 := independent_event t l h.1 B (fun i hi => M.ext_free _ _ i hi N (M.off _ _ _ hi))
  have c3 := independent_event t l h.1 C (fun i hi => M.ext_free _ _ i hi.symm N (M.off _ _ _ hi))
  have e (x) : a x * (r x * N.G x) ≤ a x * r x * M.G x + a x * B x + a x * C x := by
    by_cases ax : active t l x
    case neg => simp only [a,show flag _ = 0 from if_neg ax,zero_mul,add_zero,le_refl]
    have one : a x = 1 := if_pos ax
    rw [one,one_mul,one_mul,one_mul,one_mul]
    rcases (show r x = 0 ∨ r x = 1 from flag_bit _) with u|u
    · rw [u,zero_mul,zero_mul,zero_add]
      exact add_nonneg (N.danger_nn ..) (N.danger_nn ..)
    rw [u,one_mul,one_mul]
    exact M.Away _ _ _ N rfl (N.danger_nn ..) (N.danger_nn ..)
      (M.fixed_hit l (t l) x N ax.1.symm ax.2.symm ok)
      (M.fixed_hit (t l) l x N ax.2.symm ax.1.symm (fun v => ok (M.rev _ _ _ _ v)))
  have le := mono e
  rw [plus,plus,c1,c2,c3] at le
  have up : av (M.rivalV S t l) ≤ av (fun x => r x * N.G x) :=
    mono fun x => mul_le_mul_of_nonneg_left
      (flag_le (M.away_agree _ _ x x (fun _ _ _ => rfl))) (flag_nonneg _)
  refine (mul_le_mul (M.paid_mass room h valid) up
    (nn fun _ => mul_nonneg (flag_nonneg _) (flag_nonneg _)) (by positivity)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ cp.le
  refine le.trans ?_
  rw [add_assoc,←mul_add]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ un
  have b : av B ≤ av N.G / 50000000 := M.ext_cost room N _ _
  have c : av C ≤ av N.G / 50000000 := M.ext_cost room N _ _
  have nc : av N.G ≤ M.cap := M.away_cost room _ _
  linarith only [b,c,nc,cp]

def realSet (d : I) (q : ℕ) : Finset (L I q) := (univ.erase d) ×ˢ univ
def live (d : I) (p : I → I) (f : Loss I q) :=
  (realSet d q).filter fun l => l ∈ stars p f

lemma real_mem {d : I} {l : L I q} : l ∈ realSet d q ↔ l.1 ≠ d := by
  simp [realSet]

lemma live_sub (d : I) (p : I → I) (f : Loss I q) : live d p f ⊆ stars p f :=
  fun _ h => (mem_filter.mp h).2

lemma budget (room : Room q D) (size : Fintype.card I = q+1)
    {p : I → I} {f : Loss I q} {d : I} (ok : Partial d p f)
    (valid : ∀ x, f x ≠ d ↔ M.free x)
    {t : L I q → L I q} (cert : ∀ l ∈ stars p f, Points p f l (t l)) :
    9999/10000 * M.cap ≤ total f (live d p f) ∧
    ((live d p f).card:ℝ)*(M.cap * unit q) - total f (live d p f) ≤ M.cap/1000000 ∧
    ((live d p f).card:ℝ)*unit q ≤ 1 := by
  let S := live d p f
  let W := (realSet d q).filter fun l => l ∉ stars p f
  have size' : (realSet d q).card = q*q := by
    simp [realSet,card_erase_of_mem,size]
  have cs : S.card + W.card = q*q :=
    (card_filter_add_card_filter_not _).trans size'
  have ss : total f S + total f W = av M.G := by
    unfold total S W live
    rw [sum_filter_add_sum_filter_not]
    unfold mass
    rw [←distribute (realSet d q) (fun x l => flag (own f x = l))]
    apply cong
    intro x
    simp only [flag_eq,sum_ite_eq,real_mem,own]
    by_cases hx : M.free x
    · rw [if_pos ((valid x).mpr hx),show M.G x = 1 from if_pos hx]
    rw [if_neg (mt (valid x).mp hx),show M.G x = 0 from if_neg hx]
  have pq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have e : (S.card:ℝ)*unit q + (W.card:ℝ)*unit q = 1 := by
    rw [←add_mul,←Nat.cast_add,cs,Nat.cast_mul]
    unfold unit
    field_simp
  have r : (S.card:ℝ)*(M.cap * unit q) + (W.card:ℝ)*(M.cap * unit q) = M.cap := by
    linear_combination M.cap * e
  have a : total f S ≤ (S.card:ℝ)*(M.cap * unit q) := by
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro l hl
    have ne := real_mem.mp (mem_filter.mp hl).1
    exact M.paid_mass room (cert l (mem_filter.mp hl).2) fun x hx =>
      (valid x).mp (fun k => ne ((own_src hx).1.symm.trans k))
  have b : total f W ≤ (W.card:ℝ)*(99/100 * (M.cap * unit q)) := by
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun l hl => M.relative_weak room size.le ok
      (fun x => (valid x).mp) (mem_filter.mp hl).2 (real_mem.mp (mem_filter.mp hl).1)
  have bg : 0 ≤ total f W := sum_nonneg fun _ _ => mpos _ _
  have bw : 0 ≤ (W.card:ℝ)*unit q := by unfold unit; positivity
  have diff : 999999/1000000 * M.cap ≤ av M.G := by
    unfold cap
    linarith only [M.some_free room]
  change 9999/10000 * M.cap ≤ total f S ∧
    (S.card:ℝ)*(M.cap * unit q) - total f S ≤ M.cap/1000000 ∧ (S.card:ℝ)*unit q ≤ 1
  refine ⟨?_,?_,by linarith only [e,bw]⟩ <;>
    linarith only [ss,r,a,b,bg,diff]

lemma discounted (room : Room q D) {p : I → I} {f : Loss I q} {S : Finset (L I q)} {t : L I q → L I q}
    (cert : ∀ l ∈ S, Points p f l (t l))
    (valid : ∀ l ∈ S, ∀ x, own f x = l → M.free x)
    (excess : (S.card:ℝ)*(M.cap * unit q) - total f S ≤ M.cap/1000000)
    (cnt : (S.card:ℝ)*unit q ≤ 1) :
    ∑ l ∈ S, mass f l * av (M.rivalV S t l) ≤ M.cap * (3/1000000 * M.cap) := by
  have e (x : X I q) :
      ∑ l ∈ S, flag (active t l x) * flag (rival S t l x) * M.G x ≤
        2 * (∑ l ∈ S, M.paid t l x - ∑ l ∈ S, flag (own f x = l)) := by
    by_cases v : M.free x
    · simpa only [paid,show M.G x = 1 from if_pos v,mul_one] using star_excess cert x
    have z : ∑ l ∈ S, flag (own f x = l) = 0 :=
      sum_eq_zero fun l hl => if_neg (fun a => v (valid l hl x a))
    simp only [z,paid,show M.G x = 0 from if_neg v,mul_zero,sum_const_zero,sub_zero,le_refl]
  have b := mono e
  rw [distribute,scale,minus,distribute,distribute] at b
  have up := sum_le_sum (s := S) fun l hl => M.pay_bound room t l (cert l hl).1
  rw [sum_const,nsmul_eq_mul] at up
  have h := sum_le_sum (s := S) fun l hl => M.discount room S (cert l hl) (valid l hl)
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at h
  refine h.trans ?_
  have cp := M.cap_pos room
  apply mul_le_mul_of_nonneg_left _ cp.le
  have u := mul_le_mul_of_nonneg_right cnt cp.le
  unfold total mass at excess
  linarith only [b,up,excess,u]

lemma scaled_source (room : Room q D) {p : I → I} {f : Loss I q} {S : Finset (L I q)} {t : L I q → L I q}
    (cert : ∀ l ∈ S, Points p f l (t l))
    (valid : ∀ l ∈ S, ∀ x, own f x = l → M.free x) (i : I) :
    load f S Prod.fst i ≤ M.cap/(q:ℝ) := by
  have r : (S.filter (fun l => l.1 = i)).card ≤ q := by
    apply le_trans (b := (univ : Finset (Fin q)).card) _ (by simp)
    apply card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
    intro a ha b hb h
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) h
  have e : (q:ℝ)*(M.cap*unit q) = M.cap/(q:ℝ) := by
    have : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    unfold unit
    field_simp
  rw [←e]
  have cp := M.cap_pos room
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show
    ((S.filter (fun l => l.1 = i)).card:ℝ) ≤ q by exact_mod_cast r)
      (show 0 ≤ M.cap*unit q by unfold unit; positivity))
  simp only [load,flag,mul_ite,mul_one,mul_zero,←sum_filter]
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun l hl => M.paid_mass room (cert _ (mem_filter.mp hl).1)
    (valid _ (mem_filter.mp hl).1)

lemma scaled_inbound (f : Loss I q) (S : Finset (L I q)) (g : L I q → I)
    (h : ∀ i, load f S Prod.fst i ≤ M.cap/(q:ℝ)) :
    ∑ l ∈ S, mass f l * load f S g l.1 ≤ M.cap/(q:ℝ)*total f S := by
  have e : ∑ l ∈ S, mass f l * load f S g l.1 =
      ∑ i, load f S Prod.fst i * load f S g i := by
    conv_rhs =>
      arg 2
      ext i
      lhs
      unfold load
    simp only [sum_mul]
    rw [sum_comm (s := univ)]
    apply sum_congr rfl
    intro l _
    simp [flag]
  rw [e,←load_sum f S g,mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (load_pos _ _ _ _)


lemma lower_valid (room : Room q D) {p : I → I} {f : Loss I q} {S : Finset (L I q)}
    {t : L I q → L I q} (cert : ∀ l ∈ S, Points p f l (t l))
    (valid : ∀ l ∈ S, ∀ x, own f x = l → M.free x) (l : L I q) :
    total f S ≤ av (M.rivalV S t l) + 2*(M.cap/(q:ℝ)) +
        load f S (fun d => (t d).1) l.1 + load f S (fun d => (t d).1) (t l).1 := by
  have r :
      (∑ d ∈ S, mass f d * flag (apart t l d)) ≤ av (M.rivalV S t l) := by
    simp only [mass,←right,←distribute]
    apply mono
    intro x
    simp only [flag_eq,ite_mul,one_mul,zero_mul,sum_ite_eq]
    by_cases h : own f x ∈ S
    · rw [if_pos h]
      rw [rivalV,show M.G x = 1 from if_pos (valid _ h x rfl),mul_one]
      exact flag_le fun e => ⟨_,h,e,capture (cert _ h) x rfl⟩
    rw [if_neg h]
    exact mul_nonneg (flag_nonneg _) (flag_nonneg _)
  have a (d : L I q) :
      1 ≤ flag (apart t l d) + (flag (d.1=l.1) + flag (d.1=(t l).1)) +
        flag ((t d).1=l.1) + flag ((t d).1=(t l).1) := by
    by_cases h : apart t l d
    · rw [show flag (apart t l d) = 1 from if_pos h]
      linarith only [flag_nonneg (d.1=l.1),flag_nonneg (d.1=(t l).1),
        flag_nonneg ((t d).1=l.1),flag_nonneg ((t d).1=(t l).1)]
    have b : d.1=l.1 ∨ d.1=(t l).1 ∨ (t d).1=l.1 ∨ (t d).1=(t l).1 := by
      unfold apart misses at h
      tauto
    rcases b with b|b|b|b <;>
      linarith only [show flag _ = 1 from if_pos b,flag_nonneg (apart t l d),
        flag_nonneg (d.1=l.1),flag_nonneg (d.1=(t l).1),
        flag_nonneg ((t d).1=l.1),flag_nonneg ((t d).1=(t l).1)]
  have le := sum_le_sum (s := S) fun d _ => mul_le_mul_of_nonneg_left (a d) (mpos f d)
  simp only [mul_one,mul_add,sum_add_distrib] at le
  have b := M.scaled_source room cert valid l.1
  have c := M.scaled_source room cert valid (t l).1
  simp only [total,load,div_eq_mul_inv] at b c ⊢
  linarith only [r,le,b,c]

lemma focus (room : Room q D) (size : Fintype.card I = q+1)
    {p : I → I} {f : Loss I q} {d : I} (ok : Partial d p f)
    (valid : ∀ x, f x ≠ d ↔ M.free x)
    (ind : ∀ x a, f (Function.update x d a) = f x)
    {t : L I q → L I q} (cert : ∀ l ∈ stars p f, Points p f l (t l)) :
    ∃ i : I, i ≠ d ∧ 1999 * (q*q) ≤ 2000*((stars p f).filter (fun l => (t l).1 = i)).card := by
  haveI : Nonempty I := ⟨d⟩
  let S := live d p f
  let P := total f S
  let g (l : L I q) := (t l).1
  let J := load f S g
  have sub : S ⊆ stars p f := live_sub _ _ _
  have cert' : ∀ l ∈ S, Points p f l (t l) := fun l hl => cert _ (sub hl)
  have vf (l) (hl : l ∈ S) (x) (e : own f x = l) : M.free x :=
    (valid x).mp (fun h => real_mem.mp (mem_filter.mp hl).1 ((own_src e).1.symm.trans h))
  obtain ⟨h,_,Max⟩ := exists_max_image (univ : Finset I) J univ_nonempty
  have lower (l : L I q) :
      mass f l * P ≤ mass f l * av (M.rivalV S t l) +
        mass f l * (2*(M.cap/(q:ℝ))) + mass f l * J l.1 + mass f l * J h := by
    simp only [←mul_add]
    exact mul_le_mul_of_nonneg_left ((M.lower_valid room cert' vf l).trans
      (add_le_add le_rfl (Max (t l).1 (mem_univ _)))) (mpos _ _)
  have a := sum_le_sum (s := S) fun l _ => lower l
  simp only [sum_add_distrib,←sum_mul] at a
  have b : ∑ l ∈ S, mass f l * J l.1 ≤ M.cap/(q:ℝ)*P :=
    M.scaled_inbound f S g (M.scaled_source room cert' vf)
  obtain ⟨low,excess,cnt⟩ := M.budget room size ok valid cert
  have c := M.discounted room cert' vf excess cnt
  have r : P*P ≤ M.cap*(3/1000000*M.cap)+P*(2*(M.cap/(q:ℝ))) + M.cap/(q:ℝ)*P + P*J h := by
    simpa only [P,total] using a.trans (add_le_add (add_le_add (add_le_add c le_rfl) b) le_rfl)
  have hq := room.big
  have big : (2000000:ℝ) ≤ q := by exact_mod_cast hq
  have pq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have ca := M.cap_pos room
  change 9999/10000*M.cap ≤ P at low
  have pp : 0 < P := by linarith only [low,ca]
  have mass_bound : 1999/2000 * M.cap ≤ J h := by
    have part : M.cap/(q:ℝ) ≤ M.cap/2000000 :=
      div_le_div_of_nonneg_left ca.le (by norm_num) big
    apply le_of_mul_le_mul_left _ pp
    linarith only [r,mul_le_mul_of_nonneg_left part pp.le,
      mul_le_mul_of_nonneg_right low ca.le,mul_le_mul_of_nonneg_left low pp.le,
      mul_pos ca pp]
  refine ⟨h,?_,?_⟩
  · intro e
    subst h
    have up : J d ≤ load f (stars p f) g d :=
      sum_le_sum_of_subset_of_nonneg sub fun l _ _ => mul_nonneg (mpos _ _) (flag_nonneg _)
    have z : load f (stars p f) g d = 0 := zero_target (by omega) ind cert
    linarith only [up,z,ca,mass_bound]
  have est : J h ≤ ((S.filter fun l => g l = h).card:ℝ) * (M.cap * unit q) := by
    simp only [J,load,flag,mul_ite,mul_one,mul_zero,←sum_filter]
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun l hl => M.paid_mass room (cert' _ (mem_filter.mp hl).1) (vf _ (mem_filter.mp hl).1)
  have bound : (1999:ℝ)/2000 ≤ ((S.filter fun l => g l = h).card:ℝ) * unit q := by
    apply le_of_mul_le_mul_right _ (show 0 < M.cap by linarith)
    exact mass_bound.trans (est.trans_eq (by ring))
  unfold unit at bound
  field_simp at bound
  have count : (1999:ℝ)*((q:ℝ)*q) ≤ 2000*((S.filter fun l => g l = h).card:ℝ) := by
    linarith only [bound]
  exact le_trans (show 1999*(q*q) ≤ 2000*(S.filter fun l => g l = h).card by exact_mod_cast count)
    (Nat.mul_le_mul_left 2000 (card_le_card (filter_subset_filter _ sub)))


end Sparse
end
end MmsLarge

theorem mms_bounded_degree_star_concentration (q D : ℕ) (hq : 2000000 ≤ q)
    (scale : 20000000*(Real.log (100*(q:ℝ)))^2 ≤ q)
    (deg : 100000000*D ≤ q) (size : 128*((D:ℝ)+1)*Real.log ((q:ℝ)+1) ≤ q)
    (R : Finset ((Fin (q+1) × Fin q) × (Fin (q+1) × Fin q)))
    (sep : ∀ e ∈ R, e.1.1 ≠ e.2.1)
    (sym : ∀ e ∈ R, (e.2,e.1) ∈ R)
    (bound : ∀ l, (R.filter fun e => e.1 = l).card ≤ D)
    (d : Fin (q+1)) (p : Fin (q+1) → Fin (q+1))
    (f : (Fin (q+1) → Fin q) → Fin (q+1))
    (valid : ∀ x, f x ≠ d ↔ ∀ i j, ((i,x i),(j,x j)) ∉ R)
    (ind : ∀ x a, f (Function.update x d a) = f x)
    (bad : ∀ x y, f x ≠ d → f x = f y → x (f x) = y (f y) →
      ∃ j, j ≠ f x ∧ j ≠ p (f x) ∧ x j = y j) :
    ∃ h, h ≠ d ∧ ∃ A : Finset (Fin (q+1) × Fin q), 1999*(q*q) ≤ 2000*A.card ∧
      ∀ l ∈ A, h ≠ l.1 ∧ h ≠ p l.1 ∧ ∃ b, ∀ x, f x = l.1 → x l.1 = l.2 → x h = b := by
  classical
  haveI : NeZero q := ⟨by omega⟩
  let M : MmsLarge.Sparse (Fin (q+1)) q D := {
    rel := fun i a j b => ((i,a),(j,b)) ∈ R
    ne := fun i a j b h => sep ((i,a),(j,b)) h
    rev := fun i a j b h => sym ((i,a),(j,b)) h
    deg := by
      intro i a
      refine le_trans ?_ (bound (i,a))
      apply Finset.card_le_card_of_injOn (fun l => ((i,a),l))
      · intro l hl
        have rel := MmsLarge.unfil hl
        exact Finset.mem_filter.mpr ⟨rel,rfl⟩
      exact fun _ _ _ _ h => (Prod.mk.inj h).2
  }
  obtain ⟨t,cert⟩ := MmsLarge.heads p f
  have ok : MmsLarge.Partial d p f := fun x y ne e =>
    bad x y ne (congrArg Prod.fst e) (congrArg Prod.snd e)
  obtain ⟨h,ne,many⟩ := M.focus ⟨hq,scale,deg,size⟩ (Fintype.card_fin _) ok valid ind cert
  refine ⟨h,ne,_,many,?_⟩
  intro l hl
  obtain ⟨hl,e⟩ := Finset.mem_filter.mp hl
  rw [←e]
  obtain ⟨ne,np,u⟩ := cert _ hl
  refine ⟨ne,np,_,fun x hx ha => u _ (Prod.ext hx ?_)⟩
  change x (f x) = l.2
  rw [hx,ha]
