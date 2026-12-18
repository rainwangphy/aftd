import AFTD.Prelude
import AFTD.Kb.Tcs.NoClashTeachingSevenFaceLocalPeriodObstruction
import AFTD.Kb.Tcs.StableCompressionThreeOfSevenCoordinatePerfectCode
import AFTD.Kb.Tcs.NoClashTeachingChartNormalization
import AFTD.Kb.Tcs.NoClashTeachingVerticalCase0
import AFTD.Kb.Tcs.NoClashTeachingVerticalCase1
import AFTD.Kb.Tcs.NoClashTeachingVerticalCase2
import AFTD.Kb.Tcs.NoClashTeachingEdgeSaturation
import AFTD.Kb.Tcs.NoClashTeachingCriticalDensityOmittedPerfectCode
import AFTD.Kb.Tcs.StableCompressionOneOfThreeCoordinatePerfectCode
import AFTD.Kb.Tcs.NoClashTeachingCriticalSyndromeSizeLeSeven
import AFTD.Kb.Tcs.StableCompressionPunctureSaturation
import AFTD.Kb.Tcs.NoClashTeachingThreeFourFaceSources
import AFTD.Kb.Tcs.StableCompressionPuncturesPerfectCode
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G

/-!
# no_clash_teaching_nearby_incomplete_code_triples

Topic: learning   Node: 164aa4cdb9c9

Provenance: original. Related work: OP-3946, related to arXiv:2205.02792 Open Problem 3, arXiv:2612.23478 Lemma 39 and the Steiner triple systems of binary perfect codes in arXiv:0903.2749. A necessary local configuration for arbitrary critical no-clash teaching above dimension seven.

Let X be a finite type of cardinality n = 2p+1 > 7 for a positive natural p. Let H be a class of Boolean words on X with n times 2^n at most (n+1) times H.ncard. Give every word w a finite set T(w) of marked coordinates, of size at most p on H, so that distinct members of H differ on some coordinate marked by at least one of them. For every v outside H there exist a word w outside H within Hamming distance four of v and five distinct coordinates e(0),...,e(4) such that flipping e(0),e(1),e(2) in w or flipping e(0),e(3),e(4) in w gives a word outside H in each case, while flipping all four of e(1),e(2),e(3),e(4) in w gives a member of H.
-/

open NCPeriod NCTriple StablePuncture NCStack NCChart NCExtend
namespace NCOpenFive
open NCTwist NCAffine
local notation "F" => StablePuncture.flip
variable {X : Type*} [Fintype X] {H : Set (Word X)} {T : Word X → Finset X}

lemma seed (hc : PerfectScheme.Perfect H) (hn : 7 < Fintype.card X)
    (c0 : Word X) (h0 : c0 ∉ H) :
    ∃ s : Fin 7 → X, Function.Injective s ∧
       W s c0 7 ∉ H ∧ W s c0 25 ∉ H ∧ W s c0 42 ∉ H ∧ W s c0 76 ∉ H := by
  classical
  have hs := PerfectScheme.shift hc c0
  set K : Set (X → Bool) := {w | (fun y => xor (w y) (c0 y)) ∈ H} with hK
  have z : (fun _ => false : X → Bool) ∉ K := by simpa [hK] using h0
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card X by omega)
  obtain ⟨c, ca, cb, hl⟩ := PerfectScheme.line hs z hab
  obtain ⟨d, hd⟩ : ∃ d, d ∉ ({a, b, c} : Finset X) := by
    by_contra n
    have := Finset.card_le_card (fun x _ => not_not.mp (fun h => n ⟨x, h⟩) : (Finset.univ : Finset X) ⊆ {a, b, c})
    have h3 := Finset.card_le_three (a := a) (b := b) (c := c)
    rw [Finset.card_univ] at this
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  obtain ⟨da, db, dc⟩ := hd
  obtain ⟨e, ea, ed, he⟩ := PerfectScheme.line hs z (Ne.symm da)
  obtain ⟨f, fb, fd, hf⟩ := PerfectScheme.line hs z (Ne.symm db)
  obtain ⟨g, gc, gd, hg⟩ := PerfectScheme.line hs z (Ne.symm dc)
  have T := @PerfectScheme.third X _ K hs
  have sw := @PerfectScheme.tri_swap X
  have ro := @PerfectScheme.tri_rot X
  have eb : e ≠ b := by
    rintro rfl; rw [ro] at he; exact dc (T he hl da db)
  have ec : e ≠ c := by
    rintro rfl; rw [ro] at he; rw [ro] at hl; exact db (T he hl da dc)
  have fa : f ≠ a := by
    rintro rfl; rw [ro] at hf; rw [sw] at hl; exact dc (T hf hl db da)
  have fc : f ≠ c := by
    rintro rfl; rw [ro] at hf; rw [sw, ro] at hl; exact da (T hf hl db dc)
  have ga : g ≠ a := by
    rintro rfl; rw [ro] at hg; rw [ro, sw] at hl; exact db (T hg hl dc da)
  have gb : g ≠ b := by
    rintro rfl; rw [ro] at hg; rw [sw, ro, sw] at hl; exact da (T hg hl dc db)
  have fe : f ≠ e := by
    rintro rfl; rw [sw, ro] at he hf; exact hab (by
      have := T he hf (Ne.symm da) ea.symm; exact this)
  have ge : g ≠ e := by
    rintro rfl; rw [sw, ro] at he hg; exact ca.symm (T he hg (Ne.symm da) ea.symm)
  have gf : g ≠ f := by
    rintro rfl; rw [sw, ro] at hf hg; exact cb.symm (T hf hg (Ne.symm db) fb.symm)
  let s : Fin 7 → X := ![a, b, c, d, e, f, g]
  have nd : [a, b, c, d, e, f, g].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨hab, ca.symm, Ne.symm da, ea.symm, fa.symm, ga.symm⟩, ⟨cb.symm, Ne.symm db, eb.symm, fb.symm, gb.symm⟩,
      ⟨Ne.symm dc, ec.symm, fc.symm, gc.symm⟩, ⟨ed.symm, fd.symm, gd.symm⟩, ⟨fe.symm, ge.symm⟩, gf.symm⟩
  have hsl : s = [a, b, c, d, e, f, g].get := by funext i; fin_cases i <;> rfl
  have inj : Function.Injective s := by
    rw [hsl]; exact List.nodup_iff_injective_get.mp nd
  have equal (x : ℕ) (i j k : Fin 7)
      (hb : ∀ m : Fin 7, x.testBit m.val = true ↔ m=i ∨ m=j ∨ m=k)
      (ht : PerfectScheme.tri (s i) (s j) (s k) ∉ K) : W s c0 x ∉ H := by
    have q : W s c0 x = fun y => xor (PerfectScheme.tri (s i) (s j) (s k) y) (c0 y) := by
      funext y
      have w : (∃ m, s m = y ∧ x.testBit m.val = true) ↔ y = s i ∨ y = s j ∨ y = s k := by
        simp only [hb]
        constructor
        · rintro ⟨m,hy,rfl|rfl|rfl⟩
          · exact .inl hy.symm
          · exact .inr (.inl hy.symm)
          · exact .inr (.inr hy.symm)
        rintro (rfl|rfl|rfl)
        · exact ⟨i,rfl,.inl rfl⟩
        · exact ⟨j,rfl,.inr (.inl rfl)⟩
        · exact ⟨k,rfl,.inr (.inr rfl)⟩
      simp only [W,PerfectScheme.tri,w]
      by_cases hy : y = s i ∨ y = s j ∨ y = s k <;> simp [hy]
    rw [q]
    exact ht
  exact ⟨s,inj,equal 7 0 1 2 (by decide) hl,equal 25 0 3 4 (by decide) he,
    equal 42 1 3 5 (by decide) hf,equal 76 2 3 6 (by decide) hg⟩

def Closes (H : Set (Word X)) (v : Word X) :=
  ∀ (w : Word X) (e : Fin 5 → X), Function.Injective e → hammingDist w v ≤ 4 →
    w ∉ H → F (e 2) (F (e 1) (F (e 0) w)) ∉ H →
    F (e 4) (F (e 3) (F (e 0) w)) ∉ H →
    F (e 4) (F (e 3) (F (e 2) (F (e 1) w))) ∉ H

def hit (r : ℕ) := Finset.univ.filter (fun i : Fin 7 => r.testBit i.val = true)

lemma radius (s : Fin 7 → X) (v : Word X) (x : ℕ) (h : (hit x).card ≤ 4) :
    hammingDist (W s v x) v ≤ 4 := by
  classical
  unfold hammingDist
  refine (Finset.card_le_card (t := (hit x).image s) ?_).trans (Finset.card_image_le.trans h)
  intro t ht
  have q := (Finset.mem_filter.mp ht).2
  by_contra nh
  apply q
  have n : ¬∃ i, s i = t ∧ x.testBit i.val = true := by
    rintro ⟨i,hi,bi⟩
    exact nh (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,bi⟩,hi⟩)
  simp [W,n]

lemma fill (s : Fin 7 → X) (inj : Function.Injective s) (v : Word X) (c : Closes H v)
    (x a b z : ℕ) (f : Fin 5 → Fin 7) (hi : Function.Injective f)
    (small : (hit x).card ≤ 4)
    (u : tick (tick (tick x (f 0)) (f 1)) (f 2) = a)
    (r : tick (tick (tick x (f 0)) (f 3)) (f 4) = b)
    (q : tick (tick (tick (tick x (f 1)) (f 2)) (f 3)) (f 4) = z)
    (hx : W s v x ∉ H) (ha : W s v a ∉ H) (hb : W s v b ∉ H) :
    W s v z ∉ H := by
  rw [← u, Wtick s inj, Wtick s inj, Wtick s inj] at ha
  rw [← r, Wtick s inj, Wtick s inj, Wtick s inj] at hb
  rw [← q, Wtick s inj, Wtick s inj, Wtick s inj, Wtick s inj]
  exact c _ (s ∘ f) (inj.comp hi) (radius _ _ _ small) hx ha hb

set_option maxHeartbeats 3000000 in
lemma framed (G : GoodMap H T) (hn : 7 < Fintype.card X)
    (v : Word X) (hv : v ∉ H) (c : Closes H v) :
    ∃ (B : Chart X H) (far : Word X), ∀ x < 128, B.u x ∉ H →
      hammingDist (B.u x) v ≤ 4 ∨ B.u x = far := by
  classical
  obtain ⟨s,inj,m7,m25,m42,m76⟩ := seed G.perf hn v hv
  have m0 : W s v 0 ∉ H := by
    have h : W s v 0 = v := by funext i; simp [W]
    rwa [h]
  have make := fill s inj v c
  have m30 := make 0 7 25 30 ![0,1,2,3,4] (by unfold Function.Injective; decide) (by decide) rfl rfl rfl m0 m7 m25
  have m45 := make 0 7 42 45 ![1,0,2,3,5] (by unfold Function.Injective; decide) (by decide) rfl rfl rfl m0 m7 m42
  have m51 := make 0 25 42 51 ![3,0,4,1,5] (by unfold Function.Injective; decide) (by decide) rfl rfl rfl m0 m25 m42
  have m52 := make 7 30 45 52 ![3,0,4,1,5] (by unfold Function.Injective; decide) (by decide) rfl rfl rfl m7 m30 m45
  have m75 := make 0 7 76 75 ![2,0,1,3,6] (by unfold Function.Injective; decide) (by decide) rfl rfl rfl m0 m7 m76
  have m85 := make 0 25 76 85 ![3,0,4,2,6] (by unfold Function.Injective; decide) (by decide) rfl rfl rfl m0 m25 m76
  have m82 := make 7 30 75 82 ![3,0,4,2,6] (by unfold Function.Injective; decide) (by decide) rfl rfl rfl m7 m30 m75
  have m102 := make 0 42 76 102 ![3,1,5,2,6] (by unfold Function.Injective; decide) (by decide) rfl rfl rfl m0 m42 m76
  have m97 := make 7 45 75 97 ![3,1,5,2,6] (by unfold Function.Injective; decide) (by decide) rfl rfl rfl m7 m45 m75
  have m127 := make 25 51 85 127 ![3,1,5,2,6] (by unfold Function.Injective; decide) (by decide) rfl rfl rfl m25 m51 m85
  have m120 := make 30 52 82 120 ![3,1,5,2,6] (by unfold Function.Injective; decide) (by decide) rfl rfl rfl m30 m52 m82
  have code (x : ℕ) (hx : x < 128) (hm : hole x = true) : W s v x ∉ H := by
    have list : ∀ i : Fin 128, hole i.val = true →
        i.val ∈ [0,7,25,30,42,45,51,52,76,75,85,82,102,97,127,120] := by decide +kernel
    have h := list ⟨x,hx⟩ hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  refine ⟨{u := W s v, f := fun i => s ⟨i%7,by omega⟩,
           inj := ?_, comm := ?_, code := ?_},W s v 127,?_⟩
  · intro i j hi hj ne eq
    have t := congrArg Fin.val (inj eq)
    simp only [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at t
    exact ne t
  · intro x i _ hi
    simpa only [Nat.mod_eq_of_lt hi] using Wtick s inj v x ⟨i,hi⟩
  · intro x hx
    refine ⟨code x hx,fun hw => ?_⟩
    by_contra nn
    obtain ⟨i,hi⟩ := fano.2.1 ⟨x,hx⟩ (Bool.of_not_eq_true nn)
    have miss := code (tick x i) (tick_lt hx i.isLt) hi
    rw [Wtick _ inj] at miss
    exact hw (G.edge _ _ miss).1


  · intro x hx hh
    by_cases z : x = 127
    · exact .inr (by rw [z])
    have small : ∀ i : Fin 128, hole i.val = true → i.val ≠ 127 → (hit i.val).card ≤ 4 := by
      decide +kernel
    apply Or.inl
    apply radius s v x
    apply small ⟨x,hx⟩ _ z
    by_contra nn
    obtain ⟨i,hi⟩ := fano.2.1 ⟨x,hx⟩ (Bool.of_not_eq_true nn)
    have miss := code (tick x i) (tick_lt hx i.isLt) hi
    rw [Wtick _ inj] at miss
    exact hh (G.edge _ _ miss).1

variable {v : Word X}

set_option maxHeartbeats 1000000 in
lemma match_pencil (G : GoodMap H T) (cl : Closes H v)
    (s t : Word X) (a i b l : X) (ai : a ≠ i) (ib : i ≠ b) (ab : a ≠ b)
    (al : a ≠ l) (il : i ≠ l) (bl : b ≠ l)
    (e : t = F b (F i (F a s))) (hs : s ∉ H) (ht : t ∉ H)
    (d : hammingDist s v ≤ 4) :
    ∃ k, F k (F l (F a s)) ∉ H ∧ F k (F l (F a t)) ∉ H := by
  have h : F l (F a s) ∈ H := by
    by_contra h
    exact al (G.uniq _ (show F a (F a s) ∉ H by rwa [twice]) h)
  obtain ⟨k,hk⟩ := G.neighbor _ h
  have ka : k ≠ a := by
    intro eqk
    rw [eqk,commute _ a l,twice] at hk
    exact hs (G.edge _ _ hk).1
  have kl : k ≠ l := by
    rintro rfl
    rw [twice] at hk
    exact hs (G.edge _ _ hk).1
  have ki : k ≠ i := by
    intro eqk
    rw [eqk,commute _ i l] at hk
    rw [e] at ht
    exact bl (G.uniq _ ht hk)
  have kb : k ≠ b := by
    intro eqk
    rw [eqk,commute _ b l] at hk
    rw [e,commute _ b i] at ht
    exact il (G.uniq _ ht hk)
  have inj : Function.Injective (![a,i,b,l,k] : Fin 5 → X) := by
    intro r u
    fin_cases r <;> fin_cases u <;> simp <;> grind
  have res : F k (F l (F b (F i s))) ∉ H := cl s _ inj d hs (show F b (F i (F a s)) ∉ H by rwa [← e]) hk
  refine ⟨k,hk,?_⟩
  rwa [e,commute _ a b,commute _ a i,twice]

lemma transport (G : GoodMap H T) (cl : Closes H v)
    (x : Word X) (a i b l k : X) (ai : a ≠ i) (ib : i ≠ b) (ab : a ≠ b)
    (al : a ≠ l) (il : i ≠ l) (bl : b ≠ l)
    (d : hammingDist (F a x) v ≤ 4 ∨ hammingDist (F b (F i x)) v ≤ 4)
    (u : F a x ∉ H) (w : F b (F i x) ∉ H)
    (z : F k (F l x) ∉ H) : F b (F a (F i (F k (F l x)))) ∉ H := by
  have both : ∃ j, F j (F l x) ∉ H ∧ F j (F l (F a (F b (F i x)))) ∉ H := by
    rcases d with d|d
    · obtain ⟨j,r,t⟩ := match_pencil G cl _ _ _ _ _ _ ai ib ab al il bl (by rw [twice]) u w d
      rw [twice] at r
      exact ⟨j,r,t⟩
    obtain ⟨j,r,t⟩ := match_pencil G cl _ _ _ _ _ _ ai ib ab al il bl
      (by rw [commute _ a b,commute _ a i,commute _ i b,twice,twice]) w u d
    rw [twice] at t
    exact ⟨j,t,r⟩
  obtain ⟨j,r,t⟩ := both
  rw [G.uniq _ z r]
  simpa only [commute] using t

lemma period (G : GoodMap H T) (cl : Closes H v) (B : Chart X H) (far : Word X)
    (inner : ∀ x < 128, B.u x ∉ H → hammingDist (B.u x) v ≤ 4 ∨ B.u x = far) (l : X)
    (ext : ∀ i < 7, B.f i ≠ l) : Regular B l := by
  intro x i hx hi a b
  have hy := tick_lt hx hi
  obtain ⟨j,hj,h⟩ := pivot B x hx a
  obtain ⟨q,hq,t⟩ := pivot B _ hy b
  refine ⟨j,q,hj,hq,h,t,?_⟩
  have d := inner _ (tick_lt hx hj) h
  have u := inner _ (tick_lt hy hq) t
  rw [B.comm _ _ hx hj] at h d
  rw [B.comm _ _ hy hq, B.comm _ _ hx hi] at t u
  have hji : B.f j ≠ B.f i := by
    intro he
    rw [he,← B.comm _ _ hx hi] at h
    exact h b
  have hqi : B.f q ≠ B.f i := by
    intro he
    rw [he,twice] at t
    exact t a
  have hjq := diff_pivot G _ _ _ _ h t
  have il := ext i hi
  have jl := ext j hj
  have ql := ext q hq
  have near : hammingDist (F (B.f j) (B.u x)) v ≤ 4 ∨
      hammingDist (F (B.f q) (F (B.f i) (B.u x))) v ≤ 4 := by
    rcases d with d|d
    · exact .inl d
    rcases u with u|u
    · exact .inr u
    have hne := congrFun (d.trans u.symm) (B.f i)
    rw [other hji.symm,other hqi.symm,same] at hne
    cases h0 : (B.u x) (B.f i) <;> simp [h0] at hne
  rintro z hz ⟨m,rfl|rfl⟩
  · exact transport G cl _ _ _ _ _ _ hji hqi.symm hjq jl il ql near h t hz
  · rw [commute _ (B.f q) (B.f j)]
    exact transport G cl _ _ _ _ _ _ hqi hji.symm hjq.symm ql il jl
      (by rw [twice]; exact near.symm) t (by rwa [twice]) hz
end NCOpenFive

theorem no_clash_teaching_nearby_incomplete_code_triples
    {X : Type*} [Fintype X]
    (p : ℕ) (hp : 1 ≤ p) (hn : Fintype.card X = 2*p+1)
    (H : Set (X → Bool))
    (hd : Fintype.card X * 2^Fintype.card X ≤ (Fintype.card X+1)*H.ncard)
    (T : (X → Bool) → Finset X)
    (ht : ∀ w ∈ H, (T w).card ≤ p)
    (hc : ∀ g ∈ H, ∀ h ∈ H, g ≠ h → ∃ i, (i ∈ T g ∨ i ∈ T h) ∧ g i ≠ h i)
    (big : 7 < Fintype.card X) (v : X → Bool) (hv : v ∉ H) :
    ∃ (w : X → Bool) (e : Fin 5 → X), Function.Injective e ∧ hammingDist w v ≤ 4 ∧
      w ∉ H ∧ StablePuncture.flip (e 2) (StablePuncture.flip (e 1) (StablePuncture.flip (e 0) w)) ∉ H ∧
      StablePuncture.flip (e 4) (StablePuncture.flip (e 3) (StablePuncture.flip (e 0) w)) ∉ H ∧
      StablePuncture.flip (e 4) (StablePuncture.flip (e 3) (StablePuncture.flip (e 2)
        (StablePuncture.flip (e 1) w))) ∈ H := by
  classical
  by_contra nh
  have ed (x : Word X) (k : X) :
      (x ∈ H ∧ k ∉ T x) ↔ ¬ (StablePuncture.flip k x ∈ H ∧ k ∉ T (StablePuncture.flip k x)) := by
    apply no_clash_teaching_edge_saturation p hn H hd T ht hc
    · rw [same]; cases x k <;> decide
    exact fun _ h => (other h x).symm
  have G : GoodMap H T :=
    ⟨no_clash_teaching_critical_density_omitted_perfect_code p hp hn H hd T ht hc,hc,ed,
     fun x k hx => (ed x k).mpr (fun hh => hx hh.1)⟩
  have cl : NCOpenFive.Closes H v := by
    intro w e he hw a b c d
    exact nh ⟨w,e,he,hw,a,b,c,d⟩
  obtain ⟨B,far,dist⟩ := NCOpenFive.framed G big v hv cl
  obtain ⟨P,ha⟩ := no_clash_teaching_chart_normalization p hn ht G B
  obtain ⟨l,hl⟩ : ∃ l : X, l ∉ (Finset.range 7).image (B.turn P).f := by
    by_contra h
    have a : (Finset.univ : Finset X) ⊆ (Finset.range 7).image (B.turn P).f :=
      fun j _ => not_not.mp fun t => h ⟨j,t⟩
    have u := (Finset.card_le_card a).trans Finset.card_image_le
    rw [Finset.card_univ,Finset.card_range] at u
    exact big.not_ge u
  have out : ∀ i < 7, (B.turn P).f i ≠ l := by
    intro i hi h
    exact hl (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,h⟩)
  have all := above G out
  have rg : NCPeriod.Regular (B.turn P) l :=
    NCOpenFive.period G cl (B.turn P) far (fun x hx => dist (P.u x) (P.bounded x hx)) l out
  have key (d) (ft : fits d) (h : cover (B.turn P) T d) :=
    per_compatible G p hp hn hd ht (NCPeriod.side G p hn ht rg out all) ft h out all
  rcases ha with h|h|h
  · exact no_clash_teaching_vertical_case_0 _ (key _ allfit.1 h)
  · exact no_clash_teaching_vertical_case_1 _ (key _ allfit.2.1 h)
  · exact no_clash_teaching_vertical_case_2 _ (key _ allfit.2.2 h)
