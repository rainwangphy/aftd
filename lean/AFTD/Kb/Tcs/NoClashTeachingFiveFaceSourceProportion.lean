import AFTD.Prelude
import AFTD.Kb.Tcs.NoClashTeachingThreeFourFaceSources
import AFTD.Kb.Tcs.NoClashTeachingEdgeSaturation
import AFTD.Kb.Tcs.NoClashTeachingCriticalDensityOmittedPerfectCode
import AFTD.Kb.Tcs.StableCompressionPunctureSaturation
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V

/-!
# no_clash_teaching_five_face_source_proportion

Topic: learning   Node: 6af560245e50

Provenance: original. Related work: OP-3946, related to arXiv:2205.02792 Open Problem 3 and arXiv:2612.23478 Lemma 39. A new necessary condition for equality at critical density, including nonlinear perfect codes.

Let X be a finite type in any universe with cardinality 2p+1 for a positive natural number p. Let H be a set of functions from X to Bool such that (Fintype.card X) times 2^(Fintype.card X) is at most (Fintype.card X + 1) times H.ncard. Let T assign a finite subset of X to every function from X to Bool. Assume (T w).card ≤ p for every w in H, and for any two distinct g and h in H there is a coordinate in T g or T h at which g and h differ. Let P be the set of ordered pairs (a,b) of functions X → Bool both outside H with hammingDist a b = 5. Then 5 times P.ncard is at most 8 times the ncard of the subset of P consisting of pairs (a,b) for which there exists w in H satisfying both of the following conditions. For every coordinate i where a i = b i we have w i = a i. For every coordinate i where a i ≠ b i we have i ∉ T w.
-/

open Finset StablePuncture NCTriple
namespace NCFive
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] {H : Set (Word X)} {T : Word X → Finset X}

def collisions (P : Finset (Flag X)) :=
  (P ×ˢ P).filter fun z => z.2 ∈ cloud z.1 ∧ z.1 ≠ z.2

lemma volume (P : Finset (Flag X)) (h : P ⊆ allFlags 4) :
    16*P.card ≤ (allFlags (X:=X) 4).card + 8*(collisions P).card := by
  let J : Finset (Flag X) := allFlags 4
  let K (u : Flag X) := P.filter fun z => u ∈ cloud z
  let L (u : Flag X) := (collisions P).filter fun z => u ∈ cloud z.1
  have loc (u : Flag X) (_hu : u ∈ J) : 2*(K u).card ≤ 2 + (L u).card := by
    have sub : (K u).offDiag ⊆ L u := by
      rintro ⟨⟨w,S⟩,⟨v,R⟩⟩ e
      obtain ⟨a,b,ne⟩ := mem_offDiag.mp e
      obtain ⟨ha,ea⟩ := mem_filter.mp a
      obtain ⟨hb,eb⟩ := mem_filter.mp b
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,?_,ne⟩,ea⟩
      obtain ⟨t,U⟩ := u
      obtain ⟨rfl,ta⟩ := mem_cloud.mp ea
      obtain ⟨rfl,tb⟩ := mem_cloud.mp eb
      exact mem_cloud.mpr ⟨rfl,tb.sym.trans ta⟩
    have cnt := card_le_card sub
    rw [offDiag_card] at cnt
    have aux (k : ℕ) : 2*k ≤ 2 + (k*k-k) := by
      rcases k with _|(_|k)
      · decide
      · decide
      change 2*(k+2) ≤ 2 + ((k+2)*(k+2)-(k+2))
      have : (k+2)*(k+2) = k*k + 4*k + 4 := by ring
      omega
    exact (aux _).trans (by omega)
  have size (z) (hz : z ∈ P) :
      (J.filter fun u => u ∈ cloud z).card = 16 := by
    have hb : cloud z ⊆ J := by
      obtain ⟨w,S⟩ := z
      rintro ⟨v,R⟩ hv
      exact mem_allFlags.mpr ((mem_cloud.mp hv).1 ▸ mem_allFlags.mp (h hz))
    have eq : (J.filter fun u => u ∈ cloud z) = cloud z := by
      ext u
      exact mem_filter.trans ⟨And.right,fun g => ⟨hb g,g⟩⟩
    have c : z.2.card = 4 := by obtain ⟨w,S⟩ := z; exact mem_allFlags.mp (h hz)
    rw [eq,cloud_card,c]
    decide
  have tot : ∑ u ∈ J, (K u).card = P.card*16 := by
    unfold K
    simp only [card_filter]
    rw [sum_comm]
    simp only [← card_filter]
    exact sum_const_nat size
  have tot' : ∑ u ∈ J, (L u).card = (collisions P).card*16 := by
    unfold L
    simp only [card_filter]
    rw [sum_comm]
    simp only [← card_filter]
    exact sum_const_nat fun z hz => size z.1 (mem_product.mp (mem_filter.mp hz).1).1
  have bound := sum_le_sum loc
  rw [← mul_sum,tot,sum_add_distrib,tot',sum_const,smul_eq_mul] at bound
  change 16*P.card ≤ J.card + _
  omega

def safe (H : Set (Word X)) (T : Word X → Finset X) (k : ℕ) :=
  (flags k (A H T)).filter fun z => z.1 ∈ H ∧ opp z.2 z.1 ∉ H

def wins (H : Set (Word X)) (T : Word X → Finset X) :=
  (pairs H 5).filter fun u =>
    ∃ w ∈ H, On w u.1 u.2 ∧ ∀ i ∈ u.2, i ∉ T w


lemma safe_bound (G : GoodMap H T) :
    2*(safe H T 4).card ≤ (wins H T).card := by
  let f := fun z u => if linked H T z u then 1 else (0:ℕ)
  have rows (z) (hz : z ∈ safe H T 4) : 2 ≤ ∑ u ∈ wins H T, f z u := by
    obtain ⟨w,S⟩ := z
    obtain ⟨a,hw,hs⟩ := mem_filter.mp hz
    obtain ⟨i,hi⟩ := G.neighbor w hw
    have free (j) (hj : j ∈ S) : j ∉ T w ∧ StablePuncture.flip i w ∉ H ∧ StablePuncture.flip j w ∈ H := by
      have := (mem_flags.mp a).1 hj
      rw [A,if_pos hw] at this
      exact ⟨(mem_filter.mp this).2.1,hi,(mem_filter.mp this).2.2⟩
    have ni : i ∉ S := fun hh => hi (free _ hh).2.2
    let U := insert i S
    have hu : U.card = 5 := by unfold U; rw [card_insert_of_notMem ni,(mem_flags.mp a).2]
    have hu' : ∀ j ∈ U, j ∉ T w := by
      intro j hj
      rcases mem_insert.mp hj with rfl | h
      · exact (G.edge _ _ hi).2
      exact (free _ h).1
    have h1 : (StablePuncture.flip i w,U) ∈ wins H T := by
      refine mem_filter.mpr ⟨mem_pairs.mpr ⟨⟨hu,hi⟩,?_⟩,w,hw,?_,hu'⟩
      case refine_2 =>
        intro j hj
        exact (other (show j ≠ i by rintro rfl; exact hj (mem_insert_self _ _)) w).symm
      have he : opp U (StablePuncture.flip i w) = opp S w := by
        funext j
        by_cases h : j=i
        · subst j; simp [opp,U,ni]
        simp [opp,U,h,other h]
      rwa [he]
    have h2 : (opp S w,U) ∈ wins H T :=
      mem_filter.mpr ⟨mem_pairs.mpr ⟨⟨hu,hs⟩,by unfold U; rwa [opp_insert ni,opp_opp]⟩,
        w,hw,((on_opp _ _).mono (subset_insert _ _)).sym,hu'⟩
    have ne : (StablePuncture.flip i w,U) ≠ (opp S w,U) := by
      intro he
      have e := congrFun (Prod.mk.inj he).1 i
      rw [same,on_opp S w i ni] at e
      cases hiw : w i <;> simp [hiw] at e
    have l (v) (h : On v w U) : linked H T (w,S) (v,U) :=
      ⟨h.sym,hu',i,mem_insert_self _ _,(erase_insert ni).symm,hi⟩
    have q : {(StablePuncture.flip i w,U),(opp S w,U)} ⊆
        (wins H T).filter (linked H T (w,S)) := by
      intro u huu
      rcases mem_insert.mp huu with rfl | hx
      · refine mem_filter.mpr ⟨h1,l _ ?_⟩
        intro j hj
        exact other (show j ≠ i by rintro rfl; exact hj (mem_insert_self _ _)) _
      rw [mem_singleton.mp hx]
      exact mem_filter.mpr ⟨h2,l _ ((on_opp _ _).mono (subset_insert _ _))⟩
    unfold f
    rw [← card_filter]
    exact (card_pair ne).symm.le.trans (card_le_card q)
  have cols (u) (_ : u ∈ wins H T) : (∑ z ∈ safe H T 4, f z u) ≤ 1 := by
    unfold f
    rw [← card_filter,card_le_one]
    rintro ⟨w,S⟩ hz ⟨v,R⟩ hy
    obtain ⟨az,hz',tz,i,_,ei,hi⟩ := mem_filter.mp hz
    obtain ⟨ay,hy',ty,j,_,ej,hj⟩ := mem_filter.mp hy
    have hw : w ∈ H := (mem_filter.mp az).2.1
    have hv : v ∈ H := (mem_filter.mp ay).2.1
    have he : w = v := by
      by_contra ne
      obtain ⟨k,hk,hne⟩ := G.nc _ hw _ hv ne
      by_cases hh : k ∈ u.2
      · exact hk.elim (tz k hh) (ty k hh)
      exact hne ((hz'.trans hy'.sym) k hh)
    subst v
    have eq := G.uniq w hi hj
    exact Prod.ext rfl (ei.trans (by rw [eq]; exact ej.symm))
  have hl := sum_le_sum rows
  rw [sum_const,smul_eq_mul,mul_comm,sum_comm] at hl
  have hu := sum_le_sum cols
  rw [sum_const,smul_eq_mul,mul_one] at hu
  exact hl.trans hu

def direct (z : Flag X) := (z, rev z)
def grow (B : Word X → Finset X) (z : Flag X) :=
  if z.2 ⊆ B z.1 then (B z.1 \ z.2).image fun i =>
    ((z.1, insert i z.2), (opp z.2 z.1, insert i z.2))
  else ∅

def hits (B : Word X → Finset X) (R Q : Finset (Flag X)) :=
  R.image direct ∪ Q.biUnion (grow B)

lemma count_hits (B : Word X → Finset X) (R Q : Finset (Flag X)) (m : ℕ)
    (ht : ∀ z ∈ Q, (B z.1).card ≤ m ∧ z.2.card = 3) :
    (hits B R Q).card ≤ R.card + Q.card * (m-3) := by
  have upper (z) (hz : z ∈ Q) : (grow B z).card ≤ m-3 := by
    unfold grow
    split
    case isFalse => simp
    rename_i hb
    apply card_image_le.trans
    have a := ht z hz
    rw [card_sdiff_of_subset hb, a.2]
    exact Nat.sub_le_sub_right a.1 _
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le
    (card_biUnion_le.trans ((sum_le_sum upper).trans_eq (by simp [smul_eq_mul]))))

variable {B : Word X → Finset X}

lemma hit (G : GoodMap H T) (p : ℕ) (hn : Fintype.card X = 2*p+1)
    (ht : ∀ g ∈ H, (T g).card ≤ p) (sub : ∀ w, B w ⊆ A H T w)
    {w v : Word X} {S : Finset X} (hw : (w,S) ∈ flags 4 B)
    (hv : v ∉ H) (ne : w ≠ v) (ho : On v w S) :
    ((w,S),(v,S)) ∈ (if w ∈ H then hits B (safe H T 4) (safe H T 3)
      else hits B (pairs H 4) (pairs H 3)) := by
  obtain ⟨hs,h4⟩ := mem_flags.mp hw
  let R := univ.filter (fun i => w i ≠ v i)
  have rs : R ⊆ S := by
    intro i hi
    by_contra nh
    exact (mem_filter.mp hi).2 (ho i nh).symm
  have eq : opp R w = v := by
    funext i
    simp only [opp,R,mem_filter,mem_univ,true_and]
    cases w i <;> cases v i <;> decide
  have large : 3 ≤ R.card := by
    by_contra! lt
    obtain ⟨U,ru,us,u3⟩ := exists_subsuperset_card_eq rs (show R.card ≤ 3 by omega) (by omega)
    have on' : On w v U := by
      intro i hi
      by_contra h
      exact hi (ru (mem_filter.mpr ⟨mem_univ _,h⟩))
    exact short G p hn ht (mem_flags.mpr ⟨us.trans (hs.trans (sub w)),u3⟩) hv on' ne
      (show R.card ≤ 2 by omega)
  have mem (k : ℕ) (r : R.card = k) :
      (w,R) ∈ (if w ∈ H then safe H T k else pairs H k) := by
    split
    · rename_i a
      exact mem_filter.mpr ⟨mem_flags.mpr ⟨rs.trans (hs.trans (sub w)),r⟩,a,eq.symm ▸ hv⟩
    · rename_i a
      exact mem_pairs.mpr ⟨⟨r,a⟩,eq.symm ▸ hv⟩
  rcases (card_le_card rs).eq_or_lt with h|h
  · have r4 := mem 4 (h.trans h4)
    have e := eq_of_subset_of_card_le rs h.ge
    have hh : direct (w,R) = ((w,S),(v,S)) := by unfold direct rev; dsimp only; rw [eq,e]
    split <;> rename_i h0
    · rw [if_pos h0] at r4
      exact mem_union.mpr (.inl (mem_image.mpr ⟨_,r4,hh⟩))
    · rw [if_neg h0] at r4
      exact mem_union.mpr (.inl (mem_image.mpr ⟨_,r4,hh⟩))
  · have r3 := mem 3 (by omega)
    obtain ⟨i,hi,he⟩ := exists_eq_insert_iff.mpr ⟨rs,by omega⟩
    have hiS : i ∈ S := by rw [← he]; exact mem_insert_self _ _
    have ins : ((w,S),(v,S)) ∈ grow B (w,R) := by
      unfold grow
      rw [if_pos (show R ⊆ B w from rs.trans hs)]
      refine mem_image.mpr ⟨i,mem_sdiff.mpr ⟨hs hiS,hi⟩,?_⟩
      simp only [eq,he]
    split <;> rename_i h0
    · rw [if_pos h0] at r3
      exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨_,r3,ins⟩))
    · rw [if_neg h0] at r3
      exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨_,r3,ins⟩))

lemma upper (G : GoodMap H T) (p : ℕ) (hn : Fintype.card X = 2*p+1)
    (ht : ∀ g ∈ H, (T g).card ≤ p) (sub : ∀ w, B w ⊆ A H T w)
    (sz : ∀ w ∈ H, (B w).card = p) :
    (collisions (flags 4 B)).card ≤
      ((pairs H 4).card + (pairs H 3).card * (Fintype.card X-3)) +
      2*((safe H T 4).card + (doubles H T).card * (p-3)) := by
  let U := hits B (pairs H 4) (pairs H 3)
  let V := hits B (safe H T 4) (safe H T 3)
  have hu : U.card ≤ (pairs H 4).card + (pairs H 3).card * (Fintype.card X-3) := by
    apply count_hits
    rintro ⟨w,S⟩ h
    exact ⟨card_le_univ _,(mem_pairs.mp h).1.1⟩
  have hv : V.card ≤ (safe H T 4).card + (doubles H T).card * (p-3) := by
    apply count_hits
    rintro ⟨w,S⟩ h
    obtain ⟨a,b,_⟩ := mem_filter.mp h
    exact ⟨(sz w b).le,(mem_flags.mp a).2⟩
  have inc : collisions (flags 4 B) ⊆ U ∪ V ∪ V.image Prod.swap := by
    rintro ⟨⟨w,S⟩,⟨v,R⟩⟩ c
    obtain ⟨a,h,ne⟩ := mem_filter.mp c
    obtain ⟨aw,av⟩ := mem_product.mp a
    obtain ⟨rfl,ho⟩ := mem_cloud.mp h
    have d : w ≠ v := fun e => ne (Prod.ext e rfl)
    by_cases nv : v ∈ H
    · have nw : w ∉ H := by
        intro hw
        obtain ⟨i,hi,he⟩ := G.nc w hw v nv d
        have his : i ∈ R := by by_contra h'; exact he (ho i h').symm
        have step (x : Word X) (a : (x,R) ∈ flags 4 B) (b : x ∈ H) : i ∉ T x := by
          have ha := sub x ((mem_flags.mp a).1 his)
          rw [A,if_pos b] at ha
          exact (mem_filter.mp ha).2.1
        exact hi.elim (step w aw hw) (step v av nv)
      have a' := hit G p hn ht sub av nw d.symm ho.sym
      rw [if_pos nv] at a'
      exact mem_union.mpr (.inr (mem_image.mpr ⟨_,a',rfl⟩))
    have a' := hit G p hn ht sub aw nv d ho
    refine mem_union.mpr (.inl (mem_union.mpr ?_))
    split at a'
    · exact .inr a'
    · exact .inl a'
  have b := (card_le_card inc).trans (card_union_le _ _)
  have c := card_union_le U V
  have d : (V.image Prod.swap).card ≤ V.card := card_image_le
  omega

lemma bound (G : GoodMap H T) (p : ℕ) (hn : Fintype.card X = 2*p+1)
    (ht : ∀ g ∈ H, (T g).card ≤ p) :
    16*(H.ncard*p.choose 4 + Hᶜ.ncard*(Fintype.card X).choose 4) ≤
      (allFlags (X:=X) 4).card +
      8*((pairs H 4).card + (pairs H 3).card * (Fintype.card X-3) +
        2*((safe H T 4).card + (doubles H T).card * (p-3))) := by
  let m := fun w => if w ∈ H then p else Fintype.card X
  have picks (w : Word X) : ∃ L ⊆ A H T w, L.card = m w := by
    apply exists_subset_card_eq
    by_cases hw : w ∈ H
    · simpa only [m,if_pos hw] using sizeA G p hn w hw (ht _ hw)
    simp [m,A,hw]
  choose B sub size using picks
  have card : (flags 4 B).card = H.ncard*p.choose 4 + Hᶜ.ncard*(Fintype.card X).choose 4 := by
    have f (w) : (B w).card.choose 4 = (if w ∈ H then p.choose 4 else 0) +
        (if w ∈ Hᶜ then (Fintype.card X).choose 4 else 0) := by
      rw [size]
      by_cases h : w ∈ H <;> simp [m,h]
    simp only [size_flags,f,sum_add_distrib]
    rw [← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
      filtered H,filtered Hᶜ]
  rw [← card]
  have inc : flags 4 B ⊆ allFlags 4 := by
    rintro ⟨w,S⟩ a
    exact mem_allFlags.mpr (mem_flags.mp a).2
  exact (volume _ inc).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (upper G p hn ht sub (fun w hw => by simp only [size,m,if_pos hw]))) _)

lemma triple_tight (G : GoodMap H T) (p : ℕ) (hn : Fintype.card X = 2*p+1)
    (ht : ∀ g ∈ H, (T g).card ≤ p) :
    3*(pairs H 3).card = Hᶜ.ncard*(Fintype.card X).choose 2 ∧
    4*(pairs H 4).card + (pairs H 3).card = Hᶜ.ncard*(Fintype.card X).choose 3 ∧
    2*(doubles H T).card = (pairs H 4).card := by
  have top := (packet_cover G p hn ht).1
  have dp := (doubles_bound G).1
  have h2 := shadow_bound G 2
  have h3 := shadow_bound G 3
  norm_num at h2 h3
  have low := count_packet G p hn ht
  have eq : 8*(H.ncard*p.choose 3+Hᶜ.ncard*(Fintype.card X).choose 3) =
      (allFlags (X:=X) 3).card + (holes H 3).card + (holes H 2).card := by
    rw [count_flags H,count_holes H 3 (by decide),count_holes H 2 (by decide),countH G]
    exact choose_identity _ _ _ hn
  rw [← count_holes H 2 (by decide),← count_holes H 3 (by decide)]
  omega

set_option maxHeartbeats 2200000 in
lemma arithmetic (p n q b c : ℕ) (hp : 3 ≤ p) (hn : n=2*p+1)
    (hb : 3*b=q*n.choose 2) (hc : 4*c+b=q*n.choose 3) :
    16*(q*n*p.choose 4 + q*n.choose 4) + c + b*(n-3) =
    (q*n+q)*n.choose 4 + 8*(c + b*(n-3) + c*(p-3)) + q*n.choose 4 := by
  have c4 (m : ℕ) (hm : 3 ≤ m) : 24*m.choose 4 = (m-3)*(m-2)*(m-1)*m := by
    rw [show 24=Nat.factorial 4 from rfl,← Nat.descFactorial_eq_factorial_mul_choose]
    simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero]
    ring
  have n4 := c4 n (by omega)
  have p4 := c4 p hp
  have n3 : 6*n.choose 3 = (n-2)*(n-1)*n := by
    rw [show 6=Nat.factorial 3 from rfl,← Nat.descFactorial_eq_factorial_mul_choose]
    simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero]
    ring
  have n2 : 2*n.choose 2 = (n-1)*n := by
    change Nat.factorial 2 * n.choose 2 = _
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero]
    ring
  subst n
  set n := 2*p+1
  have hn3 : 3 ≤ n := by omega
  zify [hp,hn3,show 1 ≤ n by omega,show 2 ≤ n by omega,show 1 ≤ p by omega,
    show 2 ≤ p by omega] at hb hc n4 p4 n3 n2 ⊢
  let m : ℤ := 8*((p:ℤ)-2)-1
  let u : ℤ := 28*((n:ℤ)-3)-m
  have extra : (16*(q:ℤ)*(n:ℤ))*(((p:ℤ)-3)*(p-2)*(p-1)*p) +
      (14-(n:ℤ))*q*(((n:ℤ)-3)*(n-2)*(n-1)*n) =
      m*q*(((n:ℤ)-2)*(n-1)*n) + u*q*(((n:ℤ)-1)*n) := by
    dsimp [u,m,n]
    ring
  apply mul_left_cancel₀ (show (24:ℤ) ≠ 0 by decide)
  linear_combination (norm := (simp only [u,m]; ring)) 16 * (q:ℤ) * (n:ℤ) * p4 + (14-(n:ℤ)) * (q:ℤ) * n4 +
    extra - m * (q:ℤ) * n3 - u * (q:ℤ) * n2 - 6*m * hc - 2*u * hb

def augment (z : Flag X) : Finset (Flag X) :=
  (univ \ z.2).image fun i => (z.1,insert i z.2)

lemma aug_mem {w : Word X} {S : Finset X} {z : Flag X} (h : (w,S) ∈ augment z) :
    ∃ i ∈ S, z = (w, S.erase i) := by
  obtain ⟨i,hi,he⟩ := mem_image.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact ⟨i,mem_insert_self _ _,by rw [erase_insert (mem_sdiff.mp hi).2]⟩

lemma together (G : GoodMap H T) :
    5*(pairs H 5).card + (pairs H 4).card + (pairs H 3).card * (Fintype.card X-3)
      ≤ Hᶜ.ncard*(Fintype.card X).choose 4 := by
  let U := (pairs H 5).biUnion shadow
  let V := (pairs H 3).biUnion augment
  have above {w : Word X} {S : Finset X} (h : (w,S) ∈ U) :
      ∃ i ∉ S, (w, insert i S) ∈ pairs H 5 := by
    obtain ⟨z,hz,ha⟩ := mem_biUnion.mp h
    obtain ⟨i,hi,rfl⟩ := shadow_mem ha
    exact ⟨i,hi,hz⟩
  have below {w : Word X} {S : Finset X} (h : (w,S) ∈ V) :
      ∃ i ∈ S, (w, S.erase i) ∈ pairs H 3 := by
    obtain ⟨z,hz,ha⟩ := mem_biUnion.mp h
    obtain ⟨i,hi,rfl⟩ := aug_mem ha
    exact ⟨i,hi,hz⟩
  have dd {w : Word X} {S : Finset X} {j : X} (hj : j ∈ S)
      (a : (w,S.erase j) ∈ pairs H 3) : StablePuncture.flip j (opp S w) ∉ H := by
    have e := opp_insert (notMem_erase j S) w
    rw [insert_erase hj] at e
    rw [e,twice]
    exact (mem_pairs.mp a).2
  have ui : U ⊆ holes H 4 \ pairs H 4 := by
    rintro ⟨w,S⟩ h
    obtain ⟨i,hi,hz⟩ := above h
    obtain ⟨⟨hs,hw⟩,hv⟩ := mem_pairs.mp hz
    rw [card_insert_of_notMem hi] at hs
    rw [opp_insert hi] at hv
    exact mem_sdiff.mpr ⟨mem_holes.mpr ⟨by omega,hw⟩,fun h' =>
      (mem_pairs.mp h').2 (G.edge _ _ hv).1⟩
  have vi : V ⊆ holes H 4 \ pairs H 4 := by
    rintro ⟨w,S⟩ h
    obtain ⟨i,hi,hz⟩ := below h
    obtain ⟨hs,hw⟩ := (mem_pairs.mp hz).1
    rw [card_erase_of_mem hi] at hs
    exact mem_sdiff.mpr ⟨mem_holes.mpr ⟨by omega,hw⟩,fun h' =>
      (mem_pairs.mp h').2 (G.edge _ _ (dd hi hz)).1⟩
  have dis : Disjoint U V := by
    rw [disjoint_left]
    rintro ⟨w,S⟩ h g
    obtain ⟨i,hi,hz⟩ := above h
    obtain ⟨j,hj,hy⟩ := below g
    have a := (mem_pairs.mp hz).2
    rw [opp_insert hi] at a
    exact hi ((G.uniq _ a (dd hj hy)).symm ▸ hj)
  have su : U.card = (pairs H 5).card*5 := by
    unfold U
    rw [card_biUnion]
    · apply sum_const_nat
      rintro ⟨w,S⟩ h
      rw [shadow_card]
      exact (mem_pairs.mp h).1.1
    intro a ha b hb hn
    rw [Function.onFun,disjoint_left]
    rintro ⟨w,S⟩ e f
    obtain ⟨i,hi,rfl⟩ := shadow_mem e
    obtain ⟨j,hj,rfl⟩ := shadow_mem f
    have a' := (mem_pairs.mp ha).2
    have b' := (mem_pairs.mp hb).2
    rw [opp_insert hi] at a'
    rw [opp_insert hj] at b'
    exact hn (by rw [G.uniq _ a' b'])
  have sv : V.card = (pairs H 3).card*(Fintype.card X-3) := by
    unfold V
    rw [card_biUnion]
    · apply sum_const_nat
      rintro ⟨w,S⟩ h
      unfold augment
      rw [card_image_iff.mpr,card_sdiff_of_subset (subset_univ _),card_univ,
        (mem_pairs.mp h).1.1]
      intro i hi j hj e
      have he : insert i S = insert j S := (Prod.mk.inj e).2
      exact (mem_insert.mp (show i ∈ insert j S by rw [← he]; exact mem_insert_self _ _)).resolve_right
        (mem_sdiff.mp hi).2
    intro a ha b hb hn
    rw [Function.onFun,disjoint_left]
    rintro ⟨w,S⟩ e f
    obtain ⟨i,hi,rfl⟩ := aug_mem e
    obtain ⟨j,hj,rfl⟩ := aug_mem f
    exact hn (by rw [G.uniq _ (dd hi ha) (dd hj hb)])
  have h := card_le_card (union_subset ui vi)
  have sub : pairs H 4 ⊆ holes H 4 := filter_subset _ _
  have low := card_le_card sub
  rw [card_union_of_disjoint dis,su,sv,card_sdiff_of_subset sub] at h
  rw [← count_holes H 4 (by decide)]
  omega

lemma ratio (G : GoodMap H T) (p : ℕ) (hn : Fintype.card X = 2*p+1)
    (ht : ∀ g ∈ H, (T g).card ≤ p) :
    5*(pairs H 5).card ≤ 8*(wins H T).card := by
  by_cases hp : 3 ≤ p
  · obtain ⟨a,b,c⟩ := triple_tight G p hn ht
    have num := arithmetic p _ _ _ _ hp hn a b
    have top := bound G p hn ht
    rw [count_flags H, countH G] at top
    have sh := together G
    have safe5 := safe_bound G
    rw [mul_add 2 (safe H T 4).card, ← mul_assoc 2 (doubles H T).card (p-3),c] at top
    omega
  have low : Fintype.card X ≤ 5 := by omega
  by_cases eq : Fintype.card X = 5
  · have a := Set.ncard_add_ncard_compl H
    rw [countH G, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,eq] at a
    norm_num at a
    omega
  have zero : (pairs H 5) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨w,S⟩ h
    have := (mem_pairs.mp h).1.1
    have := card_le_univ S
    omega
  simp [zero]

end
end NCFive

open NCTriple

theorem no_clash_teaching_five_face_source_proportion
    {X : Type*} [Fintype X] (p : ℕ) (hp : 1 ≤ p) (hn : Fintype.card X = 2*p+1)
    (H : Set (X → Bool))
    (hd : Fintype.card X * 2^Fintype.card X ≤ (Fintype.card X+1)*H.ncard)
    (T : (X → Bool) → Finset X)
    (ht : ∀ w ∈ H, (T w).card ≤ p)
    (hc : ∀ g ∈ H, ∀ h ∈ H, g ≠ h → ∃ i, (i ∈ T g ∨ i ∈ T h) ∧ g i ≠ h i)
    :
    let P := {z : (X → Bool) × (X → Bool) |
      z.1 ∉ H ∧ z.2 ∉ H ∧ hammingDist z.1 z.2 = 5}
    5 * P.ncard ≤ 8 * {z ∈ P | ∃ w ∈ H,
      (∀ i, z.1 i = z.2 i → w i = z.1 i) ∧
      (∀ i, z.1 i ≠ z.2 i → i ∉ T w)}.ncard := by
  classical
  have e (w : Word X) (i : X) :
      (w ∈ H ∧ i ∉ T w) ↔ ¬ (StablePuncture.flip i w ∈ H ∧ i ∉ T (StablePuncture.flip i w)) := by
    apply no_clash_teaching_edge_saturation p hn H hd T ht hc
    · rw [same]; cases w i <;> decide
    exact fun _ h => (other h w).symm
  have G : GoodMap H T :=
    ⟨no_clash_teaching_critical_density_omitted_perfect_code p hp hn H hd T ht hc,hc,e,
     fun w i hi => (e w i).mpr (fun hh => hi hh.1)⟩
  intro P
  let Q := {z ∈ P | ∃ w ∈ H,
      (∀ i, z.1 i = z.2 i → w i = z.1 i) ∧
      (∀ i, z.1 i ≠ z.2 i → i ∉ T w)}
  let f : Flag X → (X → Bool) × (X → Bool) := fun z => (z.1,opp z.2 z.1)
  have inj : Function.Injective f := by
    rintro ⟨a,S⟩ ⟨b,U⟩ h
    obtain ⟨rfl,hh⟩ := Prod.mk.inj h
    exact Prod.ext rfl (opp_inj a hh)
  have diff (v : Word X) (S : Finset X) (i : X) : v i ≠ opp S v i ↔ i ∈ S := by
    by_cases hi : i ∈ S <;> cases hx : v i <;> simp [opp,hi,hx]
  have hP : P ⊆ f '' (↑(pairs H 5) : Set (Flag X)) := by
    rintro ⟨a,b⟩ ⟨ha,hb,hd'⟩
    let S := univ.filter fun i => a i ≠ b i
    have h : opp S a = b := by
      funext i
      simp only [opp,S,mem_filter,mem_univ,true_and]
      cases a i <;> cases b i <;> decide
    exact ⟨(a,S),mem_pairs.mpr ⟨⟨hd',ha⟩,h.symm ▸ hb⟩,Prod.ext rfl h⟩
  have hQ : f '' (↑(NCFive.wins H T) : Set (Flag X)) ⊆ Q := by
    rintro _ ⟨⟨v,S⟩,hz,rfl⟩
    obtain ⟨a,w,hw,ho,hf⟩ := mem_filter.mp hz
    obtain ⟨⟨c,hnv⟩,hnw⟩ := mem_pairs.mp a
    have hd' : hammingDist v (opp S v) = 5 := by
      change (univ.filter fun i => v i ≠ opp S v i).card = 5
      rw [show (univ.filter fun i => v i ≠ opp S v i) = S by ext i; simp [diff],c]
    exact ⟨⟨hnv,hnw,hd'⟩,w,hw,fun i h => ho i (fun hi => (diff v S i).mpr hi h),
      fun i h => hf i ((diff v S i).mp h)⟩
  have a := Set.ncard_le_ncard hP
  have b := Set.ncard_le_ncard hQ
  rw [Set.ncard_image_of_injective _ inj, Set.ncard_coe_finset] at a b
  have c := NCFive.ratio G p hn ht
  change 5 * P.ncard ≤ 8 * Q.ncard
  omega
