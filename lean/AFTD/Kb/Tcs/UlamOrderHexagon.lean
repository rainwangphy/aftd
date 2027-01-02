import AFTD.Prelude
import AFTD.Kb.Tcs.UlamThreePivots
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ulam_order_hexagon

Topic: combinatorics   Node: 8e634dd41c8a

Provenance: helper lemma. IN-3904, OP-4544. For uniform ordered-block stability at common subsequence length three. See state/campaigns/ulam_three_anticode/ordered-stability.md and state/campaigns/ulam_anticode_conjecture/winding.md. Reuses the sorting method of ulam_three_pivots, from the approach to Conjecture 1 in arXiv:2403.02276 and Section 6 of arXiv:2612.40620.

Let f assign an integer to every permutation of n letters. Assume that when two adjacent letters that are in decreasing order are exchanged the change in f is −1, 0 or 1 modulo six. Suppose also that reversing a permutation increases f by three modulo six. Then there is a permutation and a block of three consecutive positions in it such that by permuting only the letters in those positions one obtains all six residues of f modulo six.
-/

open UBound UWinding
namespace UHex
variable {n : ℕ}

def inc (f : Word n → ℤ) (a b : Word n) := (f b-f a+1)%6-1

def Short (f : Word n → ℤ) := ∀ a b, Step a b → (f b-f a+1)%6 ≤ 2

def Missing (f : Word n → ℤ) :=
  ∀ (a : Word n) (i j k : Fin n), i.val+1=j.val → j.val+1=k.val →
    ∃ q : ℤ, ∀ b : Word n,
      (∀ l, l ≠ i → l ≠ j → l ≠ k → b l = a l) → (f b-q)%6 ≠ 0

lemma local_inc {f : Word n → ℤ} (h : Short f) {q : ℤ} {a b : Word n}
    (s : Step a b) (l : (f a-q)%6 ≠ 0) (r : (f b-q)%6 ≠ 0) :
    inc f a b = (f b-q)%6 - (f a-q)%6 := by
  have := h a b s
  unfold inc
  omega

lemma square {f : Word n → ℤ} (h : Short f) {a b c d : Word n}
    (ab : Step a b) (ac : Step a c) (bd : Step b d) (cd : Step c d) :
    inc f a b + (inc f b d + 0) = inc f a c + (inc f c d + 0) := by
  have h1 := h a b ab
  have h2 := h a c ac
  have h3 := h b d bd
  have h4 := h c d cd
  unfold inc
  omega

def Join (D : Word n → Word n → ℤ) (a b c : Word n) :=
  ∃ w x y, Walk D b w x ∧ Walk D c w y ∧ D a b + x = D a c + y

lemma fork {f : Word n → ℤ} (h : Short f) (m : Missing f) (a : Word n)
    {i j k l : Fin n} (s : i.val+1=j.val) (t : k.val+1=l.val)
    (u : a j < a i) (v : a l < a k) (ik : i.val < k.val) :
    Join (inc f) a (flip a i j) (flip a k l) := by
  have ij : i ≠ j := by omega
  have il : i ≠ l := by omega
  have kl : k ≠ l := by omega
  have ine : i ≠ k := by omega
  have jl : j ≠ l := by omega
  have ab : Step a (flip a i j) := ⟨i,j,s,u,rfl⟩
  have ac : Step a (flip a k l) := ⟨k,l,t,v,rfl⟩
  by_cases jk : j = k
  · subst k
    let b := flip a i j
    let c := flip a j l
    let r := flip b j l
    let w := flip c i j
    let d := flip r i j
    have br : Step b r := ⟨j,l,t,by unfold b; rw [atR,away _ il.symm jl.symm]; exact v.trans u,rfl⟩
    have cw : Step c w := ⟨i,j,s,by unfold c; rw [atL,away _ ij il]; exact v.trans u,rfl⟩
    have rd : Step r d := ⟨i,j,s,by unfold r b; rw [atL,away _ ij il,atL,away _ il.symm jl.symm]; exact v,rfl⟩
    have wd : Step w d := by
      refine ⟨j,l,t,?_,?_⟩
      · unfold w c
        rw [away _ il.symm jl.symm,atR,atR,away _ ij il]
        exact u
      apply Equiv.ext
      intro x
      unfold d r w c b
      by_cases xi : x = i
      · subst x; simp only [atL,away _ ij il,away _ il.symm jl.symm]
      by_cases xj : x = j
      · subst x; simp only [atL,atR,away _ ij il,away _ il.symm jl.symm]
      by_cases xl : x = l
      · subst x; simp only [atR,away _ ij il,away _ il.symm jl.symm]
      simp only [away _ xi xj,away _ xj xl]
    obtain ⟨q,skip⟩ := m a i j l s t
    have a0 := skip a (fun _ _ _ _ => rfl)
    have b0 := skip b (fun _ xi xj _ => away _ xi xj)
    have c0 := skip c (fun _ _ xj xl => away _ xj xl)
    have r0 := skip r (fun x xi xj xl => by unfold r b; rw [away _ xj xl,away _ xi xj])
    have w0 := skip w (fun x xi xj xl => by unfold w c; rw [away _ xi xj,away _ xj xl])
    have d0 := skip d (fun x xi xj xl => by unfold d r b; rw [away _ xi xj,away _ xj xl,away _ xi xj])
    refine ⟨d,_,_,.go br (.go rd (.idle _)),.go cw (.go wd (.idle _)),?_⟩
    change inc f a b + (inc f b r + (inc f r d + 0)) =
      inc f a c + (inc f c w + (inc f w d + 0))
    rw [local_inc h (show Step a b from ab) a0 b0,local_inc h (show Step a c from ac) a0 c0,
      local_inc h br b0 r0,local_inc h cw c0 w0,local_inc h rd r0 d0,local_inc h wd w0 d0]
    ring
  let d := flip (flip a i j) k l
  have bd : Step (flip a i j) d := ⟨k,l,t,by
    rw [away _ il.symm jl.symm,away _ ine.symm (Ne.symm jk)]
    exact v,rfl⟩
  have cd : Step (flip a k l) d := by
    refine ⟨i,j,s,by rw [away _ jk jl,away _ ine il]; exact u,?_⟩
    unfold d
    apply Equiv.ext
    intro x
    by_cases xi : x = i
    · subst x; rw [away _ ine il,atL,atL,away _ jk jl]
    by_cases xj : x = j
    · subst x; rw [away _ jk jl,atR,atR,away _ ine il]
    by_cases xk : x = k
    · subst x; rw [away _ ine.symm (Ne.symm jk),atL,atL,away _ il.symm jl.symm]
    by_cases xl : x = l
    · subst x; rw [away _ il.symm jl.symm,atR,atR,away _ ine.symm (Ne.symm jk)]
    rw [away _ xk xl,away _ xi xj,away _ xi xj,away _ xk xl]
  exact ⟨d,_,_,.go bd (.idle _),.go cd (.idle _),square h ab ac bd cd⟩

lemma diamond {f : Word n → ℤ} (h : Short f) (m : Missing f) : Diamond (inc f) := by
  rintro a b c ⟨i,j,s,u,rfl⟩ ⟨k,l,t,v,rfl⟩
  rcases lt_trichotomy i.val k.val with e|e|e
  · exact fork h m a s t u v e
  · have z := Fin.ext e
    have y : j = l := Fin.ext (by omega)
    subst k l
    exact ⟨_,0,0,.idle _,.idle _,rfl⟩
  obtain ⟨w,y,x,p,q,eq⟩ := fork h m a t s v u e
  exact ⟨w,x,y,q,p,eq.symm⟩

end UHex
open UHex

theorem ulam_order_hexagon {n : ℕ} (f : UBound.Word n → ℤ)
    (h : ∀ a b, UWinding.Step a b → (f b-f a+1)%6 ≤ 2)
    (rev : ∀ a, (f (UWinding.reverse a)-f a)%6 = 3) :
    ∃ (a : UBound.Word n) (i j k : Fin n), i.val+1=j.val ∧ j.val+1=k.val ∧
      ∀ q : ℤ, ∃ b : UBound.Word n,
        (∀ l, l ≠ i → l ≠ j → l ≠ k → b l = a l) ∧ (f b-q)%6 = 0 := by
  by_contra! no
  have flat : Diamond (inc f) := diamond h no
  choose g paths using sorted_path (inc f)
  have diff (a b) (s : Step a b) : g a = inc f a b + g b :=
    path_unique flat a _ _ (paths a) (.go s (paths b))
  have same (a b) (s : Step a b) :
      g a - g (UWinding.reverse a) = g b - g (UWinding.reverse b) := by
    have t : Step (UWinding.reverse b) (UWinding.reverse a) := by
      obtain ⟨i,j,d,l,rfl⟩ := s
      refine ⟨j.rev,i.rev,?_,?_,?_⟩
      · simp only [Fin.val_rev]; omega
      · change flip a i j i.rev.rev < flip a i j j.rev.rev
        simpa using l
      · rw [rev_flip,twice]
    have x := diff _ _ t
    have y := diff _ _ s
    have h1 := h _ _ s
    have h2 := h _ _ t
    have u := rev a
    have v := rev b
    unfold inc at x y
    omega
  have z := constant_of_step (fun a => g a - g (UWinding.reverse a)) same (UWinding.reverse 1)
  simp only [rev_rev] at z
  have mod6 (a b) (s : Step a b) : (g a + f a)%6 = (g b + f b)%6 := by
    have w := diff _ _ s
    unfold inc at w
    omega
  have e := constant_of_step (fun a => (g a + f a)%6) mod6 (UWinding.reverse 1)
  have a := rev 1
  omega
