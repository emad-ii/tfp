import Edition.Reports
set_option genInjectivity false

namespace RootTrace
universe u v w z

open Edition.Reports (image)

/-- The intermediate report keeps the output pair on one witnessed world.
The two semantically transparent encodings are equivalent without making
a choice from a report or inventing a common witness. -/
theorem shared_image {W : Type u} {A : Type v} {B : Type w}
    (ok : W → Prop) (first : W → A) (next : W → B) (a : A) (b : B) :
    Iff (image (fun w => And (ok w) (first w = a)) next b)
      (image ok (fun w => Prod.mk (first w) (next w)) (Prod.mk a b)) :=
  Iff.intro
    (fun ⟨w,⟨h,ha⟩,hb⟩ => ⟨w,h,(congrArg (fun q => Prod.mk q (next w)) ha).trans (congrArg (Prod.mk a) hb)⟩)
    (fun ⟨w,h,hab⟩ => ⟨w,⟨h,congrArg Prod.fst hab⟩,congrArg Prod.snd hab⟩)

/-- Each marginal is a quotient-free projection of the complete common
report, not a separate admissibility check for a new model. -/
theorem first_margin {W : Type u} {A : Type v} {B : Type w}
    (ok : W → Prop) (first : W → A) (next : W → B) (a : A) :
    Iff (image ok first a)
      (Exists (fun b => image (fun w => And (ok w) (first w = a)) next b)) :=
  Iff.intro
    (fun ⟨w,h,ha⟩ => ⟨next w,w,⟨h,ha⟩,rfl⟩)
    (fun ⟨_,w,⟨h,ha⟩,_⟩ => ⟨w,h,ha⟩)

/-- Two separate reports can be joined iff their existential witnesses
can be made the same. Written with unchosen fibres. -/
theorem marginals_join_iff {W : Type u} {A : Type v} {B : Type w}
    (ok : W → Prop) (first : W → A) (next : W → B) :
    Iff (∀ a b, image ok first a → image ok next b →
          image ok (fun w => Prod.mk (first w) (next w)) (Prod.mk a b))
      (∀ x y, ok x → ok y →
          Exists (fun w => And (ok w) (And (first w = first x) (next w = next y)))) :=
  Iff.intro
    (fun h x y hx hy =>
      match (shared_image ok first next (first x) (next y)).mpr
          (h (first x) (next y) ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩) with
      | ⟨w,⟨hw,ha⟩,hb⟩ => ⟨w,hw,ha,hb⟩)
    (fun h a b ha hb =>
      match ha,hb with
      | ⟨x,hx,hxa⟩,⟨y,hy,hyb⟩ =>
        match h x y hx hy with
        | ⟨w,hw,hfx,hfy⟩ => (shared_image ok first next a b).mp
          ⟨w,⟨hw,hfx.trans hxa⟩,hfy.trans hyb⟩)

/-- Same nonempty grounds, two identical Boolean marginal reports, opposite
joint answers. Locks the exact separation with a shared physical score. -/
theorem identical_margins_distinct_join :
    And (image (fun _ : Bool => True) (fun x => x) true)
      (And (image (fun _ : Bool => True) Bool.not true)
        (And (image (fun _ : Bool => True) (fun x => Prod.mk x x) (Prod.mk true true))
          (Not (image (fun _ : Bool => True) (fun x => Prod.mk x (Bool.not x))
            (Prod.mk true true))))) :=
   ⟨⟨true,True.intro,rfl⟩,
    ⟨false,True.intro,rfl⟩,
    ⟨true,True.intro,rfl⟩,
    fun ⟨w,_,hp⟩ =>
      have h1 : w = true := congrArg Prod.fst hp
      have h2 : Bool.not w = true := congrArg Prod.snd hp
      Bool.noConfusion ((congrArg Bool.not h1).symm.trans h2)⟩

/-- Feed a determined intermediate reading into a downstream report
without choosing an intermediate representative. The equality condition is
on the supplied operation after the intermediate read, not on the final
answer set. The result says composition itself retains exactly the solutions. -/
theorem compose_determined_readout {W : Type u} {A : Type v} {B : Type w}
    (valid : W → Prop) (r : W → A) (final : W → B) (transition : A → B → Prop)
    (sound : ∀ w, valid w → transition (r w) (final w))
    (faithful : ∀ w b, valid w → transition (r w) b → final w = b) (b : B) :
    Iff (image valid final b) (Exists (fun a => And (image valid r a) (transition a b))) :=
  Iff.intro
    (fun ⟨w,hw,e⟩ => ⟨r w,⟨w,hw,rfl⟩,e ▸ sound w hw⟩)
    (fun ⟨_a,⟨w,hw,h⟩,t⟩ => ⟨w,hw,faithful w b hw (h.symm ▸ t)⟩)

/-- §22.1 and §25.2 use the same complete report interface. Joint
empirical equivalence suffices whenever the actual channel reading
is determined by that profile. Exact pointwise relational output suffices. -/
theorem calibration_from_profile {M : Type u} {P : Type v} {L : Type w}
    {S : Type z} {V : Type u}
    (law : M → P → L) (signal : M → S) (accuracy : M → V)
    (getsSignal : ∀ x y, (∀ p, law x p = law y p) → signal x = signal y)
    (getsAccuracy : ∀ x y, signal x = signal y → accuracy x = accuracy y) :
    ∀ profile : P → L, (∃ m, ∀ p, law m p = profile p) →
      ∃ v, (∃ m, (∀ p, law m p = profile p) ∧ accuracy m = v) ∧
        ∀ w, (∃ m, (∀ p, law m p = profile p) ∧ accuracy m = w) → w = v :=
  (Edition.Reports.empirical_descent law accuracy).mp
    (fun x y h => getsAccuracy x y (getsSignal x y h))

end RootTrace
#print axioms RootTrace.shared_image
#print axioms RootTrace.first_margin
#print axioms RootTrace.marginals_join_iff
#print axioms RootTrace.identical_margins_distinct_join

#print axioms RootTrace.compose_determined_readout
#print axioms RootTrace.calibration_from_profile
