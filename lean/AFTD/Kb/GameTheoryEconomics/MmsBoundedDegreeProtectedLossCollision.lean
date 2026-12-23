import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsBoundedDegreeStarConcentration
import AFTD.Kb.GameTheoryEconomics.MmsSparseWeightedTransversal
import AFTD.Kb.GameTheoryEconomics.MmsLargeProtectedLossCollision
import AFTD.Kb.GameTheoryEconomics.MmsIntersectingWordGap
import AFTD.Kb.GameTheoryEconomics.MmsRobustProtectedLossCollision
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.MmsForbiddenLightReveal

/-!
# mms_bounded_degree_protected_loss_collision

Topic: fair_division   Node: 8a7fdf5a22fc

Provenance: helper lemma. OP-4106, session 4 of subadditive_half_mms. Derived here for the protected loss argument in state/campaigns/subadditive_half_mms/session4.md. Compare arXiv:2612.31277 §4, arXiv:1904.02595 and arXiv:2610.29044 on direct products and arXiv:2203.13379 on spread families.

Assume n ≥ 2000000, 20000000 log²(100n) ≤ n, 100000000D ≤ n and 128(D+1) log(n+1) ≤ n with natural logs. Take words of length n on n symbols. A label is a coordinate and a symbol. R is a symmetric relation on labels at different coordinates, including both orders, with at most D partners for each label. A word is valid when it avoids R. Suppose p maps the coordinates to themselves with each coordinate having a preimage different from itself. For every coloring f of words by coordinates some two valid words have the same color i, agree at i and differ at every coordinate outside i and p(i).
-/

set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
namespace MmsLarge.Sparse
noncomputable section
open Finset Classical
variable {I : Type} [Fintype I] [DecidableEq I] {q D : ℕ} [NeZero q]
variable (M : Sparse I q D)

def bans : Ban I q := fun i j a => univ.filter fun b => M.rel i a j b

lemma ban_mem {i j : I} {a b : Fin q} : b ∈ M.bans i j a ↔ M.rel i a j b := by
  simp [bans]

lemma ban_avoid (x : X I q) : respects M.bans univ x ↔ M.free x := by
  constructor
  · intro h i j r
    exact h i (mem_univ _) j (mem_univ _) (M.ne _ _ _ _ r) ((M.ban_mem).mpr r)
  intro h i _ j _ _ u
  exact h i j (M.ban_mem.mp u)


open Thin

lemma per_label (i : I) (a : Fin q) :
    ∑ j, (M.bans i j a).card ≤ D := by
  let U := M.net.adj i a
  have w (j : I) : (M.bans i j a).card ≤ (U.filter fun k => k.1 = j).card := by
    apply card_le_card_of_injOn (fun b => (j,b))
    · exact fun _ h => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,M.ban_mem.mp h⟩,rfl⟩
    exact fun _ _ _ _ h => (Prod.mk.inj h).2
  have e : U.card = ∑ j, (U.filter fun k => k.1 = j).card :=
    card_eq_sum_card_fiberwise (f:=Prod.fst) (fun _ _ => mem_univ _)
  exact (sum_le_sum (fun j _ => w j)).trans (e.ge.trans (M.deg i a))

lemma per_row (i : I) (T : Finset I) : ∑ j ∈ T, count M.bans i j ≤ q*D := by
  unfold count
  rw [sum_comm]
  have h (a : Fin q) : ∑ j ∈ T, (M.bans i j a).card ≤ D :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans
      (M.per_label i a)
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
    sum_le_sum (s:=univ) (fun a _ => h a)

lemma flip (i j : I) : count M.bans i j = count M.bans j i := by
  have h (i j : I) : count M.bans i j = ∑ a, ∑ b : Fin q, if M.rel i a j b then 1 else 0 := by
    simp only [count,bans,←sum_filter,sum_const,smul_eq_mul,mul_one]
  rw [h,h,sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  simp only [show M.rel i b j a ↔ M.rel j a i b from ⟨M.rev _ _ _ _,M.rev _ _ _ _⟩]

lemma per_column (j : I) (T : Finset I) : ∑ i ∈ T, count M.bans i j ≤ q*D := by
  simp_rw [fun i => M.flip i j]
  exact M.per_row j T

lemma light (room : Room q D) (T : Finset I) (d : ℕ) (few : 900*T.card*d ≤ q)
    (Q : Ban I q) (add : ∀ i j a, (Q i j a).card ≤ (M.bans i j a).card + d) :
    Light (q/8) Q T := by
  intro i _
  have c (i j) : count Q i j ≤ count M.bans i j + q*d := by
    simpa only [count,sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] using
      sum_le_sum (s:=univ) (fun a _ => add i j a)
  have t := sum_le_sum (s:=T) fun j _ => add_le_add (c i j) (c j i)
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at t
  unfold cost
  rw [sum_add_distrib]
  have u := M.per_row i T
  have v := M.per_column i T
  have hq := room.big
  have r : q ≤ 9*(q/8) := by omega
  have r2 : q*q ≤ (9*(q/8))*(9*(q/8)) := Nat.mul_le_mul r r
  nlinarith only [t,u,v,r2,Nat.mul_le_mul_left q few,Nat.mul_le_mul_left q room.deg,
    Nat.zero_le (q*q)]

lemma choose_rows (room : Room q D) (T : Finset I) (A : I → Finset (Fin q))
    (many : ∀ i ∈ T, q/8 ≤ (A i).card) :
    ∃ z : X I q, (∀ i ∈ T, z i ∈ A i) ∧ respects M.bans T z := by
  have hq := room.big
  let r := q/8
  haveI : NeZero r := ⟨by unfold r; omega⟩
  choose! v inj inside using fun i hi => samples r _ (many i hi)
  have light := M.light room T 0 (by simp) M.bans (by simp)
  have ex : ∃ z, sat v M.bans T z := by
    by_contra! no
    have a := (Thin.positive_chance v M.bans T inj light).1
    simp [chance,flag,no,zero] at a
  obtain ⟨z,hz⟩ := ex
  exact ⟨fun i => v i (z i),fun i hi => inside i hi _,hz⟩

lemma per_cell (i j : I) (a : Fin q) : (M.bans i j a).card ≤ D :=
  le_trans (single_le_sum (f:=fun j => (M.bans i j a).card)
    (fun _ _ => Nat.zero_le _) (mem_univ j)) (M.per_label i a)

lemma exceptional (room : Room q D) (size : Fintype.card I ≤ q+1)
    (S : Finset (L I q)) (t : L I q → L I q)
    (h : I) (b : Fin q) (hB : h ∉ good S t h) (fewB : 900*((good S t h)ᶜ).card ≤ q)
    (Q : Ban I q) (small : ∀ i j a, (Q i j a).card ≤ (M.bans i j a).card + 1) :
    ∃ y : X I q, y h = b ∧
      (∀ i ∉ good S t h, i ≠ h → y i ∉ directed S t h i) ∧
      (∀ i ∉ good S t h, ∀ j ∉ good S t h, i ≠ j → j ≠ h → y j ∉ Q i j (y i)) ∧
      ∀ j, 8*(∑ i ∈ (good S t h)ᶜ, (Q i j (y i)).card) ≤ q := by
  have hq := room.big
  have deg := room.deg
  let B := (good S t h)ᶜ
  let T := B.erase h
  let r := q/8
  haveI : NeZero r := ⟨by unfold r; omega⟩
  have many (i : I) (hi : i ∈ T) :
      r ≤ ((directed S t h i)ᶜ \ Q h i b).card := by
    have nh := mem_compl.mp (mem_erase.mp hi).2
    have e : ¬q ≤ 2*(directed S t h i).card := fun u => nh (mem_filter.mpr ⟨mem_univ _,u⟩)
    have c := le_card_sdiff (Q h i b) (directed S t h i)ᶜ
    have k := small h i b
    have u := M.per_cell h i b
    rw [card_compl,Fintype.card_fin] at c
    unfold r
    omega
  choose! v inj goodV using fun i hi => samples r _ (many i hi)
  have sub : T.card ≤ B.card := card_le_card (erase_subset _ _)
  change 900*B.card ≤ q at fewB
  have light := M.light room T 1 (by omega) Q small
  obtain ⟨z,hz,low⟩ := Thin.little v Q T inj light (fun j i a => (M.bans i j a).card)
    (fun j i a => M.per_cell i j a) (fun j => M.per_column j T)
    (by unfold r; omega) hq size room.size
  let y (i) := if i=h then b else v i (z i)
  refine ⟨y,if_pos rfl,?_,?_,?_⟩
  · intro i hi ne
    have m : i ∈ T := mem_erase.mpr ⟨ne,mem_compl.mpr hi⟩
    rw [show y i = v i (z i) from if_neg ne]
    exact mem_compl.mp (mem_sdiff.mp (goodV i m (z i))).1
  · intro i hi j hj ne jh
    have mj : j ∈ T := mem_erase.mpr ⟨jh,mem_compl.mpr hj⟩
    rw [show y j = v j (z j) from if_neg jh]
    by_cases ih : i = h
    · subst i
      rw [show y h = b from if_pos rfl]
      exact (mem_sdiff.mp (goodV j mj (z j))).2
    rw [show y i = v i (z i) from if_neg ih]
    exact hz i (mem_erase.mpr ⟨ih,mem_compl.mpr hi⟩) j mj ne
  intro j
  have u := low j
  change 16*(∑ i ∈ T, (M.bans i j (v i (z i))).card) ≤ q at u
  have c (i) (hi : i ∈ T) : (Q i j (y i)).card ≤ (M.bans i j (v i (z i))).card + 1 := by
    rw [show y i = v i (z i) from if_neg (mem_erase.mp hi).1]
    exact small _ _ _
  have a := sum_le_sum c
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at a
  have e : B = insert h T := (insert_erase (mem_compl.mpr hB)).symm
  change 8*(∑ i ∈ B, (Q i j (y i)).card) ≤ q
  rw [e,sum_insert (show h ∉ T from notMem_erase _ _)]
  have d := small h j (y h)
  have f := M.per_cell h j (y h)
  omega


lemma assemble (room : Room q D) (G : Finset I)
    (A : I → Finset (Fin q)) (many : ∀ i ∈ G, q ≤ 4*(A i).card)
    (Q : Ban I q)
    (y : X I q)
    (low : ∀ j, 8*(∑ i ∈ Gᶜ, (Q i j (y i)).card) ≤ q) :
    ∃ x : X I q, (∀ i ∉ G, x i = y i) ∧ (∀ i ∈ G, x i ∈ A i) ∧
      respects M.bans G x ∧ ∀ i ∉ G, ∀ j ∈ G, x j ∉ Q i j (x i) := by
  let B := Gᶜ
  let r := q/8
  let E (j) := B.biUnion fun i => Q i j (y i)
  have sz (j) (hj : j ∈ G) : r ≤ (A j \ E j).card := by
    have k : (E j).card ≤ ∑ i ∈ B, (Q i j (y i)).card := card_biUnion_le
    have u := low j
    change 8*(∑ i ∈ B, (Q i j (y i)).card) ≤ q at u
    have e := many j hj
    have d := le_card_sdiff (E j) (A j)
    unfold r
    omega
  obtain ⟨z,hz,avoid⟩ := M.choose_rows room G (fun j => A j \ E j) sz
  let x (i) := if i ∈ G then z i else y i
  refine ⟨x,fun i hi => if_neg hi,?_,?_,?_⟩
  · intro i hi
    rw [show x i = z i from if_pos hi]
    exact (mem_sdiff.mp (hz i hi)).1
  · intro i hi j hj ne
    rw [show x i = z i from if_pos hi,show x j = z j from if_pos hj]
    exact avoid i hi j hj ne
  intro i hi j hj
  rw [show x i = y i from if_neg hi,show x j = z j from if_pos hj]
  exact fun m => (mem_sdiff.mp (hz j hj)).2
    (mem_biUnion.mpr ⟨i,mem_compl.mpr hi,m⟩)

lemma obstructed (room : Room q D) (size : Fintype.card I = q+1)
    (d : I) (p : I → I) (pre : ∀ h, h ≠ d → ∃ i, i ≠ h ∧ p i = h)
    (f : Loss I q) (ok : Partial d p f)
    (ind : ∀ x a, f (Function.update x d a) = f x)
    (valid : ∀ x, f x ≠ d ↔ M.free x) : False := by
  let R := M.bans
  have sym (i j : I) (_ : i ≠ j) (a b : Fin q) (m : b ∈ R i j a) : a ∈ R j i b :=
    M.ban_mem.mpr (M.rev _ _ _ _ (M.ban_mem.mp m))
  have hq := room.big
  have rule (x) (r : respects R univ x) : f x ≠ d := (valid x).mpr ((M.ban_avoid x).mp r)
  obtain ⟨t,cert⟩ := heads p f
  obtain ⟨h,hd,many⟩ := M.focus room size ok valid ind cert
  obtain ⟨nh,fewG,fewB⟩ := few_exceptions (by omega) size cert h (pre h hd) many
  let S := stars p f
  let G := good S t h
  obtain ⟨b,safeCard⟩ := choose_safe S t h fewG
  have witness' (i : I) (a : Fin q) : ∃ v : X I q,
      i ≠ d → a ∉ directed S t h i → ∀ x, x h = b → own f x = (i,a) →
        ∃ j, j ≠ i ∧ j ≠ h ∧ x j = v j := by
    by_cases ne : i ≠ d ∧ a ∉ directed S t h i
    · obtain ⟨v,hv⟩ := partial_witness ok cert h b i a ne.1 ne.2
      exact ⟨v,fun _ _ => hv⟩
    exact ⟨fun _ => b,fun r u => (ne ⟨r,u⟩).elim⟩
  choose w pivotal using witness'
  let Q (i j) (a) := insert (w i a j) (R i j a)
  have light (i j : I) (a) : (Q i j a).card ≤ (M.bans i j a).card + 1 := card_insert_le _ _
  obtain ⟨y,yh,free,sep,low⟩ := M.exceptional room size.le S t h b nh fewB Q light
  obtain ⟨x,agree,inside,dis,cross⟩ := M.assemble room G (safe S t h b) safeCard Q y low
  have xb : x h = b := (agree h nh).trans yh
  have any (i) (hi : i ∉ G) (j) (ne : i ≠ j) (jh : j ≠ h) :
      x j ∉ Q i j (x i) := by
    by_cases hj : j ∈ G
    · exact cross i hi j hj
    rw [agree _ hi,agree _ hj]
    exact sep i hi j hj ne jh
  have both (i) (hi : i ∉ G) (j) (ne : i ≠ j) : x j ∉ R i j (x i) := by
    by_cases jh : j = h
    · subst j
      exact fun r => any h nh i ne.symm ne (mem_insert_of_mem (sym _ _ ne _ _ r))
    exact fun r => any i hi j ne jh (mem_insert_of_mem r)
  have proper : respects R univ x := by
    intro i _ j _ ne
    by_cases hi : i ∈ G
    · by_cases hj : j ∈ G
      · exact dis i hi j hj ne
      exact fun r => both j hj i ne.symm (sym _ _ ne _ _ r)
    exact both i hi j ne
  let i := f x
  have xi : own f x = (i,x i) := rfl
  by_cases gi : i ∈ G
  · obtain ⟨dir,ne⟩ := mem_filter.mp (inside _ gi)
    obtain ⟨l,head⟩ := (mem_filter.mp dir).2
    have eq := (cert _ l).2.2 _ xi
    rw [head,xb] at eq
    exact ne eq.symm
  have a : x i ∉ directed S t h i := by
    by_cases ih : i = h
    · intro m
      obtain ⟨l,e⟩ := (mem_filter.mp m).2
      exact (cert _ l).1 (e.trans ih.symm)
    rw [agree _ gi]
    exact free _ gi ih
  obtain ⟨j,ji,jh,eq⟩ := pivotal i (x i) (rule x proper) a x xb xi
  exact any i gi j ji.symm jh (mem_insert.mpr (Or.inl eq))


lemma collision (room : Room q D) (size : Fintype.card I = q)
    (p : I → I) (pre : ∀ h, ∃ i, i ≠ h ∧ p i = h)
    (f : Loss I q) (bad : ∀ x y, M.free x → M.free y →
      own f x = own f y → ∃ j, j ≠ f x ∧ j ≠ p (f x) ∧ x j = y j) : False := by
  let drop (x : X (Option I) q) (i) := x (some i)
  let F (x) := if M.free (drop x) then some (f (drop x)) else none
  have e : Fintype.card (Option I) = q+1 := by simp [size]
  let N : Sparse (Option I) q D := {
    rel := fun u a v b => ∃ i j, u = some i ∧ v = some j ∧ M.rel i a j b
    ne := by
      rintro _ _ _ _ ⟨i,j,rfl,rfl,h⟩ eq
      exact M.ne _ _ _ _ h (Option.some.inj eq)
    rev := by
      rintro _ _ _ _ ⟨i,j,rfl,rfl,h⟩
      exact ⟨_,_,rfl,rfl,M.rev _ _ _ _ h⟩
    deg := by
      rintro (_|i) a
      · simp
      refine le_trans ?_ (M.deg i a)
      let g (k : L (Option I) q) := (k.1.getD i,k.2)
      apply card_le_card_of_injOn g
      · rintro ⟨b,c⟩ hk
        obtain ⟨u,v,e,e',h⟩ := unfil hk
        change some i = some u at e
        change b = some v at e'
        have t := Option.some.inj e
        subst b u
        exact mem_filter.mpr ⟨mem_univ _,h⟩
      rintro ⟨b,c⟩ hb ⟨d,f⟩ hd h
      obtain ⟨_,v,_,e,_⟩ := unfil hb
      obtain ⟨_,w,_,e',_⟩ := unfil hd
      change b = some v at e
      change d = some w at e'
      subst b d
      simpa [g] using h
  }
  apply N.obstructed room e none (Option.map p) _ F
  · intro x y hx eq
    have g : F x = F y := (own_src eq).1
    have rx : M.free (drop x) := by
      by_contra no; exact hx (if_neg no)
    have ry : M.free (drop y) := by
      by_contra no; exact hx (g.trans (if_neg no))
    have fx : F x = some (f (drop x)) := if_pos rx
    have fy : F y = some (f (drop y)) := if_pos ry
    have a : f (drop x) = f (drop y) := Option.some.inj (fx.symm.trans (g.trans fy))
    have b : x (F x) = y (F y) := congrArg Prod.snd eq
    rw [fx,fy] at b
    obtain ⟨j,ne,np,r⟩ := bad _ _ rx ry (Prod.ext a b)
    rw [fx]
    exact ⟨some j,fun u => ne (Option.some.inj u),fun u => np (Option.some.inj u),r⟩
  · intro x a
    have r : drop (Function.update x none a) = drop x := by funext i; simp [drop]
    simp only [F,r]
  · intro x
    have eq : M.free (drop x) ↔ N.free x := by
      constructor
      · rintro h _ _ ⟨i,j,rfl,rfl,u⟩
        exact h i j u
      intro h i j u
      exact h (some i) (some j) ⟨_,_,rfl,rfl,u⟩
    simp [F,eq]
  · rintro (_|h) hd
    · exact (hd rfl).elim
    obtain ⟨i,ne,r⟩ := pre h
    exact ⟨some i,by simpa using ne,by simp [r]⟩

end
end MmsLarge.Sparse

theorem mms_bounded_degree_protected_loss_collision (n D : ℕ) (hn : 2000000 ≤ n)
    (scale : 20000000*(Real.log (100*(n:ℝ)))^2 ≤ n)
    (deg : 100000000*D ≤ n)
    (size : 128*((D:ℝ)+1)*Real.log ((n:ℝ)+1) ≤ n)
    (R : Finset ((Fin n × Fin n) × (Fin n × Fin n)))
    (sep : ∀ e ∈ R, e.1.1 ≠ e.2.1)
    (sym : ∀ e ∈ R, (e.2,e.1) ∈ R)
    (bound : ∀ l, (R.filter fun e => e.1 = l).card ≤ D)
    (p : Fin n → Fin n) (pre : ∀ h, ∃ i, i ≠ h ∧ p i = h)
    (f : (Fin n → Fin n) → Fin n) :
    ∃ x y : Fin n → Fin n, (∀ i j, ((i,x i),(j,x j)) ∉ R) ∧
      (∀ i j, ((i,y i),(j,y j)) ∉ R) ∧
      ∃ i, f x = i ∧ f y = i ∧ x i = y i ∧
        ∀ j, j ≠ i → j ≠ p i → x j ≠ y j := by
  classical
  haveI : NeZero n := ⟨by omega⟩
  let M : MmsLarge.Sparse (Fin n) n D := {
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
  by_contra no
  apply M.collision ⟨hn,scale,deg,size⟩ (Fintype.card_fin _) p pre f
  intro x y hx hy e
  have ei : f x = f y := congrArg Prod.fst e
  have ex : x (f x) = y (f y) := congrArg Prod.snd e
  rw [←ei] at ex
  by_contra! bad
  exact no ⟨x,y,hx,hy,f x,rfl,ei.symm,ex,bad⟩
