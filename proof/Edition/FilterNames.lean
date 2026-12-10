import Edition.FilterReal
import Edition.InteriorKL
set_option genInjectivity false

namespace Edition.FilterNames
open FilterReal InteriorKL RealKLExtension
universe u

/-- Digits use the actual numerator and positive denominator of the given name. -/
def digit (v : RealName) (k : Nat) : Fraction := ⟨v.num k,v.den k,v.positive k⟩

/-- The neighborhood indexed by T consists of all digits at stages k ≥ T. -/
def tails (v : RealName) : Basis Nat where
  sample T x := ∃ k, T≤k ∧ x=digit v k
  inhabited T := ⟨digit v T,T,Nat.le_refl _,rfl⟩
  refine T U := by
    refine ⟨T+U,?_⟩
    rintro x ⟨k,hk,hx⟩
    exact ⟨⟨k,Nat.le_trans (Nat.le_add_right _ _) hk,hx⟩,
           ⟨k,Nat.le_trans (Nat.le_add_left _ _) hk,hx⟩⟩
  oscillation j := by
    obtain ⟨T,close⟩ := v.cauchy j
    refine ⟨T,?_⟩
    rintro x y ⟨k,hk,rfl⟩ ⟨l,hl,rfl⟩
    exact close k l hk hl

def nameCut (v : RealName) : Cut := limit (tails v)

theorem eventual_tail (v : RealName) (P : Fraction → Prop) :
    Eventually (tails v) P ↔ ∃ T, ∀ k, T≤k → P (digit v k) := by
  constructor
  · rintro ⟨T,all⟩
    exact ⟨T,fun k hk => all _ ⟨k,hk,rfl⟩⟩
  · rintro ⟨T,all⟩
    refine ⟨T,?_⟩
    rintro x ⟨k,hk,rfl⟩
    exact all k hk

/-- At a nonnegative rational probe the lower and upper cuts have strict
margins that hold beyond a finite stage. -/
theorem name_lower (v : RealName) (p : Fraction) : (nameCut v).lower (.nonnegative p) ↔
    ∃ r, p.lt r ∧ ∃ T, ∀ k, T≤k → r.lt (digit v k) := by
  constructor
  · intro h
    obtain ⟨r,pr,ev⟩ := (observed_lower (tails v) p).mp h
    exact ⟨r,pr,(eventual_tail v _).mp ev⟩
  · rintro ⟨r,pr,ev⟩
    exact (observed_lower (tails v) p).mpr ⟨r,pr,(eventual_tail v _).mpr ev⟩

theorem name_upper (v : RealName) (p : Fraction) : (nameCut v).upper (.nonnegative p) ↔
    ∃ r, r.lt p ∧ ∃ T, ∀ k, T≤k → (digit v k).lt r := by
  constructor
  · rintro ⟨r,rp,ev⟩
    obtain ⟨m,rm,mp⟩ := Fraction.between rp
    obtain ⟨T,bound⟩ := (eventual_tail v _).mp ev
    exact ⟨m,mp,T,fun k hk => Fraction.le_lt (bound k hk) rm⟩
  · rintro ⟨r,rp,T,all⟩
    exact ⟨r,rp,(eventual_tail v _).mpr ⟨T,fun k hk => Nat.le_of_lt (all k hk)⟩⟩

/-- Only eventual membership of the observed stages in each neighborhood
is required. Early stages and their padding are unrestricted. -/
def Samples {I : Type u} (F : Basis I) (s : Nat → Fraction) : Prop :=
  ∀ U, ∃ T, ∀ k, T≤k → F.sample U (s k)

def Tracks (s : Nat → Fraction) (v : RealName) : Prop :=
  ∀ j, ∃ T, ∀ k, T≤k → CloseFraction j (s k).num (s k).den (v.num k) (v.den k)

private theorem reverse_close {j a A b B : Nat} (h : CloseFraction j a A b B) :
    CloseFraction j b B a A := by
  exact ⟨Nat.mul_comm A B ▸ h.2,Nat.mul_comm A B ▸ h.1⟩

variable {I : Type u} (F : Basis I)

/-- The late Cauchy digits satisfy each strict ray accepted by the measured
filter. A rational margin absorbs the independently quantified digit error. -/
theorem converges_from_samples (s : Nat → Fraction) (v : RealName)
    (sampled : Samples F s) (near : Tracks s v) : Converges (tails v) (limit F) := by
  constructor
  · intro probe hit
    apply (eventual_tail v _).mpr
    cases probe with
    | negative => exact ⟨0,fun _ _ => True.intro⟩
    | nonnegative p =>
      obtain ⟨r,pr,U,bound⟩ := hit
      obtain ⟨m,pm,mr⟩ := Fraction.between pr
      obtain ⟨T,inU⟩ := sampled U
      obtain ⟨V,close⟩ := near (m.den*r.den)
      refine ⟨T+V,?_⟩
      intro k late
      have rle := bound _ (inU k (Nat.le_trans (Nat.le_add_right _ _) late))
      have approx := close k (Nat.le_trans (Nat.le_add_left _ _) late)
      exact Fraction.lt_le pm (Fraction.margin mr rle approx)
  · intro probe hit
    apply (eventual_tail v _).mpr
    cases probe with
    | negative => exact False.elim hit
    | nonnegative p =>
      obtain ⟨r,rp,U,bound⟩ := hit
      obtain ⟨m,rm,mp⟩ := Fraction.between rp
      obtain ⟨T,inU⟩ := sampled U
      obtain ⟨V,close⟩ := near (m.den*p.den)
      refine ⟨T+V,?_⟩
      intro k late
      have rle := bound _ (inU k (Nat.le_trans (Nat.le_add_right _ _) late))
      have approx := close k (Nat.le_trans (Nat.le_add_left _ _) late)
      apply Nat.lt_of_not_ge
      intro tooLarge
      have crossed : m.le (s k) := Fraction.margin mp
        (show p.le (digit v k) from tooLarge) (reverse_close approx)
      exact Nat.not_lt_of_ge crossed (Fraction.le_lt rle rm)

/-- For every signed rational probe, the Cauchy-name cut and the measured
filter cut agree on membership in both rays. -/
theorem agree (s : Nat → Fraction) (v : RealName) (sampled : Samples F s)
    (near : Tracks s v) (p : Probe) :
    ((nameCut v).lower p ↔ (limit F).lower p) ∧
    ((nameCut v).upper p ↔ (limit F).upper p) := by
  have e := FilterReal.unique (tails v) (converges_from_samples F s v sampled near) p
  exact ⟨e.1.symm,e.2.symm⟩

theorem agree_sampled (v : RealName) (sampled : Samples F (digit v)) (p : Probe) :
    ((nameCut v).lower p ↔ (limit F).lower p) ∧
    ((nameCut v).upper p ↔ (limit F).upper p) := by
  apply agree F (digit v) v sampled _ p
  intro j
  exact ⟨0,fun k _ => ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩⟩

end Edition.FilterNames
#print axioms Edition.FilterNames.nameCut
#print axioms Edition.FilterNames.name_lower
#print axioms Edition.FilterNames.name_upper
#print axioms Edition.FilterNames.agree
#print axioms Edition.FilterNames.agree_sampled
