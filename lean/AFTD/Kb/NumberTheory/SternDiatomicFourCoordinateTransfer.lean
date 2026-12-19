import AFTD.Prelude
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# stern_diatomic_four_coordinate_transfer

Topic: elementary_number_theory   Node: af8778bbbeb6

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Intermediate reduction for the dyadic shift criterion.

Over the binary field, a board on a type T records four coordinates, a pairing, a predicate on points and a distinguished zero. Suppose an odd weight vector and two bits obey the initial response condition DiatomicResponse.Init, which constrains pairs of solutions with related right hand sides. After any number of parity doublings at least two, every point with zero pairing against all test points satisfies the iterated predicate.
-/

namespace DiatomicResponse
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 3400
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 2000
abbrev F := ZMod 2
abbrev U := F × F
abbrev V := U × U

def inner (v w : U) := v.1*w.1+v.2*w.2
def ip (v w : V) := inner v.1 w.1+inner v.2 w.2
def e (v : U) : U := (v.2,v.1+v.2)
def E (v : V) : V := (e v.1,e v.2)
def flip (v : U) : U := (v.2,v.1)
def J (v : V) : V := (flip v.1,flip v.2)
def K (v : V) : V := (flip v.1,0)
def G (x : V) := J (E (E x))
def H (x : V) := J (E x)

lemma cancel (x : F) : x+x=0 := by
  rw [←two_mul,show (2:F)=0 by decide,zero_mul]
lemma twice (x : V) : x+x=0 := by
  ext <;> apply cancel
lemma erase (x y : V) : x+y+y=x := by rw [add_assoc,twice,add_zero]
lemma rot (x : V) : E (E x) = E x+x := by
  ext <;> simp only [E,e,Prod.fst_add,Prod.snd_add] <;> abel
lemma period (x : V) : E (E (E x))=x := by
  rw [rot (E x),rot,add_comm (E x),erase]
lemma ea (x y : V) : E (x+y)=E x+E y := by
  ext <;> simp only [E,e,Prod.fst_add,Prod.snd_add] <;> abel
lemma ga (x y : V) : G (x+y)=G x+G y := by
  unfold G
  rw [ea,ea]
  rfl
lemma ha (x y : V) : H (x+y)=H x+H y := by
  unfold H
  rw [ea]
  rfl
lemma invol (x : V) : H (H x)=x ∧ G (G x)=x ∧ H (G x)=E x ∧
    E (G x)=G (E (E x)) ∧ E (H x)=H (E (E x)) := by
  have hh (x : V) : J (J x)=x := rfl
  have ej (x : V) : E (J x)=J (E (E x)) := by
    ext <;> simp only [E,e,J,flip] <;> first | rfl | solve | rw [add_comm] | rw [add_assoc,cancel,add_zero] | rw [add_comm,add_assoc,cancel,add_zero]
  unfold H G
  simp only [ej,period,hh,and_self]

def Q0 : V → V := fun _ => ((0, 0) , (0, 0))
def Q19456 : V → V := fun x => ((0, 0) , (x.2.1+x.2.2, x.2.1))
def Q19 : V → V := fun x => ((x.1.1+x.1.2, x.1.1) , (0, 0))
def Q19475 : V → V := fun x => ((x.1.1+x.1.2, x.1.1) , (x.2.1+x.2.2, x.2.1))
def Q38782 : V → V := fun x => ((x.1.2+x.2.1+x.2.2, x.1.1+x.1.2+x.2.1) , (x.1.1+x.1.2+x.2.1, x.1.1+x.2.2))
def Q56173 : V → V := fun x => ((x.1.1+x.2.1+x.2.2, x.1.2+x.2.1) , (x.1.1+x.1.2+x.2.2, x.1.1+x.2.1+x.2.2))
def Q5705 : V → V := fun x => ((x.1.1+x.2.2, x.2.1) , (x.1.2+x.2.1, x.1.1))
def Q23130 : V → V := fun x => ((x.1.2+x.2.2, x.1.1+x.2.1) , (x.1.2+x.2.2, x.1.1+x.2.1))

def Stable (Q : V → V) :=
   (∀ x, E (Q x)+Q (E x)=0) ∨ ∀ x, E (Q x)+Q (E x)=Q23130 x

def rhs (w : V) (d : F) (t : V) (r s : F) : V :=
  d • K t + r • E w + s • w

def rel (w : V) (d l : F) (x y : V) :=
  ∃ r s : F, ip w y=l*r ∧ ip w (E y)=l*s ∧ x=rhs w d y r s

def test (w : V) (d l : F) (Q : V → V) (t : V) (r s u v : F) : Bool :=
  if ip w t=l*r ∧ ip w (E t)=l*s then
    let x:=rhs w d t r s
    if ip w x=l*u ∧ ip w (E x)=l*v then
      let z:=rhs w d x u v
      let y:=t+z+E x
      decide (Q y=x ∧ (y=0 → t=0 ∧ z=0))
    else true
  else true

def both (f : F → Bool) := f 0 && f 1
lemma bits (x : F) : x=0 ∨ x=1 := by
  change Fin 2 at x
  fin_cases x
  · exact Or.inl rfl
  exact Or.inr rfl
lemma either {f : F → Bool} (h : both f=true) (x : F) : f x=true := by
  rw [both,Bool.and_eq_true] at h
  rcases bits x with rfl | rfl
  exact h.1
  exact h.2
abbrev Check (w : V) (d l : F) (Q : V → V) :=
  (both fun a=> both fun b=> both fun c=> both fun f=> both fun r=> both fun s=>
    both fun u=> both fun v=> test w d l Q ((a,b),(c,f)) r s u v) = true

lemma double {w : V} {d l : F} {Q : V → V} (hc : Check w d l Q)
    {x y z t : V} (h : rel w d l x t) (g : rel w d l z x) (he : y=t+z+E x) :
    Q y=x ∧ (y=0 → t=0 ∧ z=0) := by
  obtain ⟨r,s,h₁,h₂,rfl⟩:=h
  obtain ⟨u,v,g₁,g₂,rfl⟩:=g
  subst y
  have ht:= either (either (either (either (either (either (either (either hc t.1.1) t.1.2) t.2.1) t.2.2) r) s) u) v
  unfold test at ht
  rw [if_pos ⟨h₁,h₂⟩] at ht
  dsimp only at ht
  rw [if_pos ⟨g₁,g₂⟩] at ht
  exact of_decide_eq_true ht

lemma good0 : Stable Q0 := by
  left
  rintro ⟨⟨a,b⟩,c,d⟩
  ext <;> simp only [E,e,Q0,Q23130,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] <;> grind
lemma good19456 : Stable Q19456 := by
  left
  rintro ⟨⟨a,b⟩,c,d⟩
  ext <;> simp only [E,e,Q19456,Q23130,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] <;> grind
lemma good19 : Stable Q19 := by
  left
  rintro ⟨⟨a,b⟩,c,d⟩
  ext <;> simp only [E,e,Q19,Q23130,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] <;> grind
lemma good19475 : Stable Q19475 := by
  left
  rintro ⟨⟨a,b⟩,c,d⟩
  ext <;> simp only [E,e,Q19475,Q23130,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] <;> grind
lemma good38782 : Stable Q38782 := by
  left
  rintro ⟨⟨a,b⟩,c,d⟩
  ext <;> simp only [E,e,Q38782,Q23130,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] <;> grind
lemma good56173 : Stable Q56173 := by
  left
  rintro ⟨⟨a,b⟩,c,d⟩
  ext <;> simp only [E,e,Q56173,Q23130,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] <;> grind
lemma good5705 : Stable Q5705 := by
  right
  rintro ⟨⟨a,b⟩,c,d⟩
  ext <;> simp only [E,e,Q5705,Q23130,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] <;> grind
lemma good23130 : Stable Q23130 := by
  right
  rintro ⟨⟨a,b⟩,c,d⟩
  ext <;> simp only [E,e,Q23130,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] <;> grind

lemma test0 : Check ((0,0),(0,1)) 0 0 Q0 := by unfold Check; decide +kernel
lemma test1 : Check ((0,0),(0,1)) 0 1 Q19456 := by unfold Check; decide +kernel
lemma test2 : Check ((0,0),(0,1)) 1 0 Q19 := by unfold Check; decide +kernel
lemma test3 : Check ((0,0),(0,1)) 1 1 Q19475 := by unfold Check; decide +kernel
lemma test4 : Check ((0,0),(1,0)) 0 0 Q0 := by unfold Check; decide +kernel
lemma test5 : Check ((0,0),(1,0)) 0 1 Q19456 := by unfold Check; decide +kernel
lemma test6 : Check ((0,0),(1,0)) 1 0 Q19 := by unfold Check; decide +kernel
lemma test7 : Check ((0,0),(1,0)) 1 1 Q19475 := by unfold Check; decide +kernel
lemma test8 : Check ((0,1),(0,0)) 0 0 Q0 := by unfold Check; decide +kernel
lemma test9 : Check ((0,1),(0,0)) 0 1 Q19 := by unfold Check; decide +kernel
lemma test10 : Check ((0,1),(0,0)) 1 0 Q0 := by unfold Check; decide +kernel
lemma test11 : Check ((0,1),(0,0)) 1 1 Q0 := by unfold Check; decide +kernel
lemma test12 : Check ((0,1),(1,1)) 0 0 Q0 := by unfold Check; decide +kernel
lemma test13 : Check ((0,1),(1,1)) 0 1 Q38782 := by unfold Check; decide +kernel
lemma test14 : Check ((0,1),(1,1)) 1 0 Q56173 := by unfold Check; decide +kernel
lemma test15 : Check ((0,1),(1,1)) 1 1 Q5705 := by unfold Check; decide +kernel
lemma test16 : Check ((1,0),(0,0)) 0 0 Q0 := by unfold Check; decide +kernel
lemma test17 : Check ((1,0),(0,0)) 0 1 Q19 := by unfold Check; decide +kernel
lemma test18 : Check ((1,0),(0,0)) 1 0 Q0 := by unfold Check; decide +kernel
lemma test19 : Check ((1,0),(0,0)) 1 1 Q0 := by unfold Check; decide +kernel
lemma test20 : Check ((1,0),(1,1)) 0 0 Q0 := by unfold Check; decide +kernel
lemma test21 : Check ((1,0),(1,1)) 0 1 Q56173 := by unfold Check; decide +kernel
lemma test22 : Check ((1,0),(1,1)) 1 0 Q38782 := by unfold Check; decide +kernel
lemma test23 : Check ((1,0),(1,1)) 1 1 Q5705 := by unfold Check; decide +kernel
lemma test24 : Check ((1,1),(0,1)) 0 0 Q0 := by unfold Check; decide +kernel
lemma test25 : Check ((1,1),(0,1)) 0 1 Q56173 := by unfold Check; decide +kernel
lemma test26 : Check ((1,1),(0,1)) 1 0 Q38782 := by unfold Check; decide +kernel
lemma test27 : Check ((1,1),(0,1)) 1 1 Q5705 := by unfold Check; decide +kernel
lemma test28 : Check ((1,1),(1,0)) 0 0 Q0 := by unfold Check; decide +kernel
lemma test29 : Check ((1,1),(1,0)) 0 1 Q38782 := by unfold Check; decide +kernel
lemma test30 : Check ((1,1),(1,0)) 1 0 Q56173 := by unfold Check; decide +kernel
lemma test31 : Check ((1,1),(1,0)) 1 1 Q5705 := by unfold Check; decide +kernel
lemma table (w : V) (d l : F) (hw : ip w w=1) : ∃ Q, Stable Q ∧ Check w d l Q := by
  rcases w with ⟨⟨a,b⟩,c,t⟩
  change a*a+b*b+(c*c+t*t)=1 at hw
  rcases bits a with rfl|rfl <;> rcases bits b with rfl|rfl <;> rcases bits c with rfl|rfl <;>
    rcases bits t with rfl|rfl <;> try (exfalso; revert hw; decide)
  all_goals rcases bits d with rfl|rfl <;> rcases bits l with rfl|rfl
  · exact ⟨Q0,good0,test0⟩
  · exact ⟨Q19456,good19456,test1⟩
  · exact ⟨Q19,good19,test2⟩
  · exact ⟨Q19475,good19475,test3⟩
  · exact ⟨Q0,good0,test4⟩
  · exact ⟨Q19456,good19456,test5⟩
  · exact ⟨Q19,good19,test6⟩
  · exact ⟨Q19475,good19475,test7⟩
  · exact ⟨Q0,good0,test8⟩
  · exact ⟨Q19,good19,test9⟩
  · exact ⟨Q0,good0,test10⟩
  · exact ⟨Q0,good0,test11⟩
  · exact ⟨Q0,good0,test12⟩
  · exact ⟨Q38782,good38782,test13⟩
  · exact ⟨Q56173,good56173,test14⟩
  · exact ⟨Q5705,good5705,test15⟩
  · exact ⟨Q0,good0,test16⟩
  · exact ⟨Q19,good19,test17⟩
  · exact ⟨Q0,good0,test18⟩
  · exact ⟨Q0,good0,test19⟩
  · exact ⟨Q0,good0,test20⟩
  · exact ⟨Q56173,good56173,test21⟩
  · exact ⟨Q38782,good38782,test22⟩
  · exact ⟨Q5705,good5705,test23⟩
  · exact ⟨Q0,good0,test24⟩
  · exact ⟨Q56173,good56173,test25⟩
  · exact ⟨Q38782,good38782,test26⟩
  · exact ⟨Q5705,good5705,test27⟩
  · exact ⟨Q0,good0,test28⟩
  · exact ⟨Q38782,good38782,test29⟩
  · exact ⟨Q56173,good56173,test30⟩
  · exact ⟨Q5705,good5705,test31⟩

end
end DiatomicResponse

namespace DiatomicResponse
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

lemma ipadd (x y z : V) : ip (x+y) z = ip x z + ip y z := by
  simp only [ip,inner,Prod.fst_add,Prod.snd_add]
  ring
lemma ip0 (x : V) : ip 0 x=0 := by simp [ip,inner]
lemma ipE (x y : V) : ip x (E y)=ip (E x) y := by
  simp only [ip,inner,E,e]
  ring
lemma ipJ (x y : V) : ip x (J y)=ip (J x) y := by
  simp only [ip,inner,J,flip]
  ring
lemma ipcomm (x y : V) : ip x y=ip y x := by simp only [ip,inner];ring
lemma ipGa (x y : V) : ip x (G y)=ip (H x) y := by
  have h : E (E (J x))=J (E x) := by
    have hj : E (J x) = J (E (E x)) := by
      ext <;> simp only [J,E,flip,e] <;> grind
    rw [hj]
    ext <;> simp only [J,E,flip,e] <;> grind
  unfold G H
  rw [ipJ,ipE,ipE,h]

structure Board (T : Type) where
  P : T → V
  B : T → T → F
  ok : T → Prop
  zero : T
  p0 : P zero=0
  b0 : ∀ x, B x zero=0
variable {T : Type} (D : Board T)
def link (x : T × T) : V := E (D.P x.1)+D.P x.2
def Bnext (x y : T × T) : F :=
  D.B x.1 y.2 + D.B x.2 y.1 + ip (link D x) (D.P y.2) + ip (E (link D x)) (D.P y.1)

def grow : Board (T × T) where
  P x := G (link D x)
  B := Bnext D
  ok x := D.ok x.1 ∧ D.ok x.2
  zero := (D.zero,D.zero)
  p0 := by
    simp only [link,D.p0]
    rfl
  b0 x := by simp [Bnext,D.p0,D.b0,ip,inner]

def Sol (x : T) (y : V) := ∀ z, D.B x z=ip y (D.P z)
def Response (Q : V → V) := ∀ x y, Sol D x y → D.P x=Q y ∧ (y=0 → D.ok x)

lemma split {x : T × T} {y : V} (h : Sol (grow D) x y) :
    ∃ t, Sol D x.1 t ∧ Sol D x.2 (E t) ∧ y=H (t+link D x) := by
  let v:=link D x
  let t:=H y+v
  refine ⟨t,?_,?_,?_⟩
  · intro z
    have he:=h (D.zero,z)
    simp only [grow,Bnext,link,D.b0,D.p0,ipGa] at he
    have az : E 0=0 := by simp [E,e]
    have zz (w : V) : ip w 0=0 := by rw [ipcomm,ip0]
    simp only [zz,add_zero,az,zero_add] at he
    change D.B x.1 z=ip (H y+link D x) (D.P z)
    rw [ipadd,←he,link,add_assoc,cancel,add_zero]
  · intro z
    have he:=h (z,D.zero)
    simp only [grow,Bnext,link,D.b0,D.p0,ipGa] at he
    have zz (w : V) : ip w 0=0 := by rw [ipcomm,ip0]
    simp only [zz,add_zero,zero_add] at he
    rw [ipE] at he
    change D.B x.2 z=ip (E (H y+link D x)) (D.P z)
    rw [ea,ipadd,←he,link,add_assoc,cancel,add_zero]
  · change y=H (H y+v+v)
    rw [erase,(invol y).1]




variable {w x y z t : V} {d l : F}
lemma rel.add (a : rel w d l x y) (b : rel w d l z t) : rel w d l (x+z) (y+t) := by
  obtain ⟨r,s,h,g,rfl⟩:=a
  obtain ⟨p,q,hp,hq,rfl⟩:=b
  have ad (u v : V) : ip w (u+v)=ip w u+ip w v := by
    rw [ipcomm,ipadd,ipcomm u,ipcomm v]
  refine ⟨r+p,s+q,by rw [ad,h,hp,mul_add],by rw [ea,ad,g,hq,mul_add],?_⟩
  have e : K (y+t)=K y+K t := by simp [K,flip]
  unfold rhs
  rw [e,smul_add,add_smul,add_smul]
  abel

lemma rel.rotated (a : rel w d l x y) : rel w d l (E x) (E (E y)) := by
  obtain ⟨r,s,h,g,rfl⟩:=a
  refine ⟨s+r,r,?_,by rw [period,h],?_⟩
  · rw [rot,ipcomm,ipadd,ipcomm (E y),ipcomm y,g,h,mul_add]
  · have ke : E (K y)=K (E (E y)) := by
      ext <;> simp only [K,flip,E,e,Prod.fst_zero,Prod.snd_zero] <;> grind
    have sm (r : F) (x : V) : E (r • x)=r • E x := by
      ext <;> simp [E,e,mul_add]
    unfold rhs
    rw [ea,ea,sm,sm,sm,ke,rot w,smul_add,add_smul]
    abel

def Init (w : V) (d l : F) :=
  ∀ (x : T × T) (y : V), Sol D x.1 y → Sol D x.2 (E y) →
    rel w d l (link D x) y ∧ (link D x=0 → y=0 → D.ok x.1 ∧ D.ok x.2)

lemma first (h : Init D w d l) (x : T × T) (y : V) (sol : Sol (grow D) x y) :
    ∃ a b, rel w d l a b ∧ (grow D).P x=G a ∧ y=H (b+a) ∧
      (a=0 → b=0 → (grow D).ok x) := by
  obtain ⟨u,hu,hv,he⟩:=split D sol
  exact ⟨link D x,u,(h x u hu hv).1,rfl,he,(h x u hu hv).2⟩

lemma twoSteps (h : Init D w d l) (hw : ip w w=1) :
    ∃ Q, Stable Q ∧ Response (grow (grow D)) Q := by
  obtain ⟨Q,hQ,hc⟩:=table w d l hw
  refine ⟨Q,hQ,?_⟩
  intro X Y sol
  obtain ⟨t,hu,hv,he⟩:=split (grow D) sol
  obtain ⟨a,b,ha,px,ht,ox⟩:=first D h _ _ hu
  obtain ⟨c,g,hc',py,ht',oy⟩:=first D h _ _ hv
  let j:=E (E a)+c
  have el : link (grow D) X=G j := by
    rw [link,px,py,(invol a).2.2.2.1,←ga]
  have gx : g+c=E (E (b+a)) := by
    rw [ht,(invol (b+a)).2.2.2.2] at ht'
    have e:=congrArg H ht'
    rwa [(invol _).1,(invol _).1,eq_comm] at e
  have ge : g=E (E b)+j := by
    rw [ea,ea] at gx
    have e:=congrArg (fun x => x+c) gx
    try dsimp only at e
    rw [erase,add_assoc] at e
    exact e
  have z : rel w d l (a+j) j := by
    have r:=ha.rotated.add hc'
    rw [ge,←add_assoc,twice,zero_add] at r
    have v : a+j=E a+c := by
      unfold j
      rw [←add_assoc,rot,add_comm (E a),←add_assoc,twice,zero_add]
    rwa [v]
  have q : rel w d l j (b+j) := by
    have t:=ha.add z
    rwa [←add_assoc,twice,zero_add] at t
  have y : Y=b+j+(a+j)+E j := by
    rw [he,ht,el,DiatomicResponse.ha (H (b+a)) (G j),(invol _).1,(invol _).2.2.1]
    rw [show b+j+(a+j)=b+a by rw [add_add_add_comm,twice,add_zero]]
  obtain ⟨e,f⟩:=double hc q z y
  constructor
  · change G (link (grow D) X)=_
    rw [el,(invol _).2.1,e]
  intro hz
  have j0 : j=0 := by
    have h0:=f hz
    rw [hz,h0.1,h0.2,add_zero,zero_add] at y
    have g' := congrArg (fun x => E (E x)) y
    try dsimp only at g'
    rw [period] at g'
    exact g'.symm
  obtain ⟨b0,a0⟩:=f hz
  rw [j0,add_zero] at b0 a0
  have g0 : g=0 := by rw [ge,b0,j0]; rfl
  have c0 : c=0 := by
    unfold j at j0
    rw [a0,show E (E 0)=0 from rfl,zero_add] at j0
    exact j0
  exact ⟨ox a0 b0,oy c0 g0⟩


lemma nz (x : V) : Q23130 (Q23130 x)=0 := by
  simp [Q23130,cancel]
lemma nstep (x : V) : Q23130 (H (x+Q23130 x))=G (Q23130 x) := by
  ext <;> simp only [Q23130,E,e,J,flip,G,H,Prod.fst_add,Prod.snd_add] <;> grind

lemma step {Q : V → V} (h : Response D Q) (hs : Stable Q) :
    ∃ W, Stable W ∧ Response (grow D) W := by
  rcases hs with hs|hs
  · refine ⟨Q0,good0,?_⟩
    intro x y he
    obtain ⟨t,p,q,e⟩:=split D he
    obtain ⟨u,v⟩:=h _ _ p
    obtain ⟨w,z⟩:=h _ _ q
    have el : link D x=0 := by rw [link,u,w,hs]
    constructor
    · change G (link D x)=0
      rw [el]
      rfl
    intro hy
    rw [el,add_zero,hy] at e
    have te:=congrArg H e
    rw [(invol _).1] at te
    have ht : t=0 := te.symm
    exact ⟨v ht,z (by rw [ht];rfl)⟩
  refine ⟨Q23130,good23130,?_⟩
  intro x y he
  obtain ⟨t,p,q,e⟩:=split D he
  obtain ⟨u,v⟩:=h _ _ p
  obtain ⟨w,z⟩:=h _ _ q
  have el : link D x=Q23130 t := by rw [link,u,w,hs]
  rw [el] at e
  constructor
  · change G (link D x)=_
    rw [el,e,nstep]
  intro hy
  have te:=congrArg H e
  try dsimp only at te
  rw [(invol _).1,hy] at te
  have ht : Q23130 t=t := by
    have e' : (0:V)=t+Q23130 t := te
    exact (show Q23130 t=0+Q23130 t by simp).trans (by rw [e',erase])
  have hn:=nz t
  rw [ht,ht] at hn
  exact ⟨v hn,z (by rw [hn];rfl)⟩

def Valid : (a : ℕ) → {T : Type} → Board T → Prop
  | 0, _, C => ∀ x, Sol C x 0 → C.ok x
  | a+1, _, C => Valid a (grow C)

lemma iterate {Q : V → V} (h : Response D Q) (hs : Stable Q) (a : ℕ) : Valid a D := by
  induction a generalizing T Q with
  | zero => exact fun x hx => (h x 0 hx).2 rfl
  | succ a ih =>
    obtain ⟨W,hw,h'⟩:=step D h hs
    exact ih _ h' hw

lemma sound (h : Init D w d l) (hw : ip w w=1) (a : ℕ) : Valid (a+2) D := by
  obtain ⟨Q,hq,hr⟩:=twoSteps D h hw
  exact iterate _ hr hq a

end
end DiatomicResponse

theorem stern_diatomic_four_coordinate_transfer (T : Type) (D : DiatomicResponse.Board T)
    (w : DiatomicResponse.V) (d l : DiatomicResponse.F)
    (h : DiatomicResponse.Init D w d l) (hw : DiatomicResponse.ip w w=1) (a : ℕ) :
    DiatomicResponse.Valid (a+2) D := DiatomicResponse.sound D h hw a
