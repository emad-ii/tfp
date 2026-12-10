import Edition.FiniteRealChain
set_option genInjectivity false
namespace Edition.RealFlag
open Edition.FiniteRealChain
variable {K : Type} (A : MassAlgebra K)

def boolAtoms : Atoms A Bool where
  list := [true,false]
  enum := ⟨fun b => by cases b with
    | false => exact .tail _ (.head _)
    | true => exact .head _, by decide⟩
  point_total := by
    intro b
    cases b with
    | false =>
      change A.add A.zero (A.add A.one A.zero) = A.one
      rw [A.zero_add,A.add_zero]
    | true =>
      change A.add A.one (A.add A.zero A.zero) = A.one
      rw [A.zero_add,A.add_zero]

def binary (x d : K) (b : Bool) : K := if b then x else d

theorem binary_valid {x d : K} (hx : A.nonneg x) (hd : A.nonneg d)
    (norm : A.add x d = A.one) : Valid A (boolAtoms A).list (binary x d) := by
  refine ⟨fun b => by cases b <;> assumption, ?_,(boolAtoms A).enum⟩
  change A.add x (A.add d A.zero) = A.one
  rw [A.add_zero,norm]

def flag {X : Type} [DecidableEq X] (i j : X) : Bool :=
  if i = j then true else false

def off {X : Type} [DecidableEq X] (i : X) (p : X → K) (j : X) : K :=
  if i=j then A.zero else p j

def inverseFlag {X : Type} [DecidableEq X] (divide : K → K)
    (i : X) (p : X → K) (b : Bool) (j : X) : K :=
  if b then point A i j else if i=j then A.zero else divide (p j)

theorem split_total {X : Type} [DecidableEq X] (F : Atoms A X) (i : X)
    {p : X → K} (vp : Valid A F.list p) :
    A.add (p i) (sum A F.list (off A i p)) = A.one := by
  have split (j : X) : A.add (A.mul (p i) (point A i j)) (off A i p j) = p j := by
    by_cases e : i=j
    · subst j; rw [point,off,ite_eq_left rfl,ite_eq_left rfl,A.mul_one,A.add_zero]
    · rw [point,off,ite_eq_right e,ite_eq_right e,A.mul_zero,A.zero_add]
  have e := sum_congr A F.list (fun j _ => split j)
  rw [sum_add,sum_scale,F.point_total,A.mul_one,vp.2] at e
  exact e

/-- Normalize the actual complement by its mass. Ordinary division is
only needed on the strictly positive-complement branch. -/
theorem inverse_flag_valid {X : Type} [DecidableEq X] (F : Atoms A X) (i : X)
    {p : X → K} (vp : Valid A F.list p) (d : K) (divide : K → K)
    (norm : A.add (p i) d = A.one)
    (mulCancel : ∀ {x y}, A.mul d x = A.mul d y → x = y)
    (addCancel : ∀ {x y z}, A.add x y = A.add x z → y = z)
    (divideNonneg : ∀ {x}, A.nonneg x → A.nonneg (divide x))
    (divideLaw : ∀ x, A.mul d (divide x) = x)
    (b : Bool) : Valid A F.list (inverseFlag A divide i p b) := by
  cases b with
  | true => exact point_valid A F i
  | false =>
    refine ⟨?_,?_,F.enum⟩
    · intro j
      change A.nonneg (if i=j then A.zero else divide (p j))
      split
      · exact A.zero_nonneg
      · exact divideNonneg (vp.1 j)
    · apply mulCancel
      rw [← sum_scale,A.mul_one]
      have offMass : sum A F.list (off A i p) = d :=
        addCancel ((split_total A F i vp).trans norm.symm)
      refine (sum_congr A _ (fun j _ => ?_)).trans offMass
      change A.mul d (if i=j then A.zero else divide (p j)) = off A i p j
      by_cases e : i=j
      · rw [off,ite_eq_left e,ite_eq_left e,A.mul_zero]
      · rw [off,ite_eq_right e,ite_eq_right e,divideLaw]

theorem reverse_final {X : Type} [DecidableEq X] (i : X) (p : X → K)
    (divide : K → K) (z : Bool × X) :
    joint A (point A i) (fun j => point A (flag i j)) (z.2,z.1) =
      joint A (point A true) (inverseFlag A divide i p) z := by
  obtain ⟨b,j⟩ := z
  by_cases e : i=j
  · subst j
    have same : flag i i = true := ite_eq_left rfl
    cases b with
    | false =>
      change A.mul (point A i i) (point A (flag i i) false) =
        A.mul A.zero (if i=i then A.zero else divide (p i))
      rw [same,A.zero_mul]
      exact A.mul_zero _
    | true =>
      change A.mul (point A i i) (point A (flag i i) true) = A.mul A.one (point A i i)
      rw [same]
      change A.mul (point A i i) A.one = A.mul A.one (point A i i)
      rw [A.mul_one,A.one_mul]
  · have miss : point A i j = A.zero := ite_eq_right e
    cases b with
    | false =>
      change A.mul (point A i j) (point A (flag i j) false) =
        A.mul A.zero (if i=j then A.zero else divide (p j))
      rw [miss,A.zero_mul,A.zero_mul]
    | true =>
      change A.mul (point A i j) (point A (flag i j) true) = A.mul A.one (point A i j)
      rw [miss,A.zero_mul,A.mul_zero]

theorem reverse_prior {X : Type} [DecidableEq X] (i : X) (p : X → K) (d : K)
    (divide : K → K) (divideLaw : ∀ x, A.mul d (divide x) = x) (z : Bool × X) :
    joint A p (fun j => point A (flag i j)) (z.2,z.1) =
      joint A (binary (p i) d) (inverseFlag A divide i p) z := by
  obtain ⟨b,j⟩ := z
  by_cases e : i=j
  · subst j
    have same : flag i i = true := ite_eq_left rfl
    have hit : point A i i = A.one := ite_eq_left rfl
    cases b with
    | false =>
      change A.mul (p i) (point A (flag i i) false) =
        A.mul d (if i=i then A.zero else divide (p i))
      rw [same,ite_eq_left rfl]
      change A.mul (p i) A.zero = A.mul d A.zero
      rw [A.mul_zero,A.mul_zero]
    | true =>
      change A.mul (p i) (point A (flag i i) true) = A.mul (p i) (point A i i)
      rw [same,hit]
      rfl
  · have miss : point A i j = A.zero := ite_eq_right e
    have offFlag : flag i j = false := ite_eq_right e
    cases b with
    | false =>
      change A.mul (p j) (point A (flag i j) false) =
        A.mul d (if i=j then A.zero else divide (p j))
      rw [offFlag,ite_eq_right e,divideLaw]
      exact A.mul_one _
    | true =>
      change A.mul (p j) (point A (flag i j) true) = A.mul (p i) (point A i j)
      rw [offFlag,miss]
      change A.mul (p j) A.zero = A.mul (p i) A.zero
      rw [A.mul_zero,A.mul_zero]

/-- Point cost really is the binary score read on the actual atom mass.
All conditional weights are obtained by normalization; no binary-score
identity is assumed. -/
theorem cost_point_binary {X : Type} [DecidableEq X] (F : Atoms A X) (D : Accounting A)
    (i : X) {p : X → K} (vp : Valid A F.list p) (pos : A.pos (p i))
    (d : K) (dNonneg : A.nonneg d) (divide : K → K)
    (norm : A.add (p i) d = A.one)
    (mulCancel : ∀ {x y}, A.mul d x = A.mul d y → x = y)
    (addCancel : ∀ {x y z}, A.add x y = A.add x z → y = z)
    (divideNonneg : ∀ {x}, A.nonneg x → A.nonneg (divide x))
    (divideLaw : ∀ x, A.mul d (divide x) = x) :
    D.cost (point A i) p = D.cost (point A true) (binary (p i) d) := by
  apply common_channel_reversed A D F.list (boolAtoms A).list (point_valid A F i) vp
    (point_dom A p pos) (point_valid A (boolAtoms A) true)
    (binary_valid A (vp.1 i) dNonneg norm)
  · exact point_dom A (binary (p i) d) pos
  · intro x
    exact point_valid A (boolAtoms A) (flag i x)
  · exact inverse_flag_valid A F i vp d divide norm mulCancel addCancel divideNonneg divideLaw
  · exact reverse_final A i p divide
  · exact reverse_prior A i p d divide divideLaw

/-- The ordinary complement/division facts of the scalar are kept
separate from the information cost. -/
structure Complement where
  comp : K → K
  norm : ∀ x, A.add x (comp x) = A.one
  posNonneg : ∀ {x}, A.pos x → A.nonneg x
  addCancel : ∀ {x y z}, A.add x y = A.add x z → y = z
  mulCancel : ∀ {d x y}, A.pos d → A.mul d x = A.mul d y → x = y
  quot : K → K → K
  quotNonneg : ∀ {d x}, A.pos d → A.nonneg x → A.nonneg (quot d x)
  quotLaw : ∀ {d}, A.pos d → ∀ x, A.mul d (quot d x) = x
  productComplement : ∀ {x y}, A.pos x → A.pos y → A.pos (comp x) → A.pos (comp y) →
    A.pos (comp (A.mul x y))

def atomScore (D : Accounting A) (C : Complement A) (x : K) : K :=
  D.cost (point A true) (binary x (C.comp x))

theorem realPointCost {X : Type} [DecidableEq X] (F : Atoms A X) (D : Accounting A)
    (C : Complement A) (i : X) {p : X → K} (vp : Valid A F.list p)
    (xp : A.pos (p i)) (cp : A.pos (C.comp (p i))) :
    D.cost (point A i) p = atomScore A D C (p i) :=
  cost_point_binary A F D i vp xp _ (C.posNonneg cp) _ (C.norm _)
    (C.mulCancel cp) C.addCancel (C.quotNonneg cp) (C.quotLaw cp)

def pairBoolAtoms : Atoms A (Bool × Bool) where
  list := cart (boolAtoms A).list (boolAtoms A).list
  enum := enumerates_cart (boolAtoms A).enum (fun _ => (boolAtoms A).enum)
  point_total := by
    intro ⟨a,b⟩
    cases a <;> cases b
    · change A.add A.zero (A.add A.zero (A.add A.zero (A.add A.one A.zero))) = A.one
      rw [A.zero_add,A.zero_add,A.zero_add,A.add_zero]
    · change A.add A.zero (A.add A.zero (A.add A.one (A.add A.zero A.zero))) = A.one
      rw [A.zero_add,A.zero_add,A.zero_add,A.add_zero]
    · change A.add A.zero (A.add A.one (A.add A.zero (A.add A.zero A.zero))) = A.one
      rw [A.zero_add,A.zero_add,A.zero_add,A.add_zero]
    · change A.add A.one (A.add A.zero (A.add A.zero (A.add A.zero A.zero))) = A.one
      rw [A.zero_add,A.zero_add,A.zero_add,A.add_zero]

theorem final_pair (z : Bool × Bool) :
    joint A (point A true) (fun _ => point A true) z = point A (true,true) z := by
  obtain ⟨a,b⟩ := z
  cases a <;> cases b
  · exact A.zero_mul _
  · exact A.zero_mul _
  · exact A.mul_zero _
  · exact A.one_mul _

/-- The product law for the very same binary score is therefore an
output of real-weighted chain accounting, not a field of the score. -/
theorem realPointProduct (D : Accounting A) (C : Complement A) {x y : K}
    (xp : A.pos x) (yp : A.pos y) (xc : A.pos (C.comp x)) (yc : A.pos (C.comp y)) :
    atomScore A D C (A.mul x y) = A.add (atomScore A D C x) (atomScore A D C y) := by
  let bx := binary x (C.comp x)
  let byy := binary y (C.comp y)
  let prior := joint A bx (fun _ => byy)
  let pt : Bool → K := point A true
  have xv : Valid A (boolAtoms A).list bx :=
    binary_valid A (C.posNonneg xp) (C.posNonneg xc) (C.norm x)
  have yv : Valid A (boolAtoms A).list byy :=
    binary_valid A (C.posNonneg yp) (C.posNonneg yc) (C.norm y)
  have jv : Valid A (pairBoolAtoms A).list prior := joint_valid A xv (fun _ => yv)
  have ec : A.pos (C.comp (A.mul x y)) := C.productComplement xp yp xc yc
  have binaryPt := realPointCost A (pairBoolAtoms A) D C (true,true) jv (A.pos_mul xp yp) ec
  have ch := D.chain (boolAtoms A).list (boolAtoms A).list
    (point_valid A (boolAtoms A) true) xv (point_dom A bx xp)
    (fun _ => point_valid A (boolAtoms A) true) (fun _ => yv)
    (fun _ _ => point_dom A byy yp)
  have sc : sum A (boolAtoms A).list (fun i => A.mul (pt i) (D.cost pt byy)) = D.cost pt byy := by
    change A.add (A.mul A.one (D.cost pt byy))
      (A.add (A.mul A.zero (D.cost pt byy)) A.zero) = D.cost pt byy
    rw [A.one_mul,A.zero_mul,A.zero_add,A.add_zero]
  have eqScore : D.cost (joint A pt (fun _ => pt)) prior = D.cost (point A (true,true)) prior :=
    D.congr (final_pair A) (fun _ => rfl)
  change D.cost (joint A pt (fun _ => pt)) prior =
    A.add (D.cost pt bx) (sum A (boolAtoms A).list (fun i => A.mul (pt i) (D.cost pt byy))) at ch
  rw [sc] at ch
  exact binaryPt.symm.trans (eqScore.symm.trans ch)

/-- Ordinary positivity of real finite sums. No proof field concerns
the cost. -/
structure FiniteOrder where
  oneNeZero : A.one ≠ A.zero
  addNonneg : ∀ {x y}, A.nonneg x → A.nonneg y → A.nonneg (A.add x y)
  zeroPieces : ∀ {x y}, A.nonneg x → A.nonneg y → A.add x y = A.zero →
    x = A.zero ∧ y = A.zero

theorem sum_nonneg (O : FiniteOrder A) {X : Type} (xs : List X) (f : X → K)
    (h : ∀ i, i ∈ xs → A.nonneg (f i)) : A.nonneg (sum A xs f) := by
  induction xs with
  | nil => exact A.zero_nonneg
  | cons x xs ih =>
    exact O.addNonneg (h x (List.Mem.head _)) (ih fun i e => h i (List.Mem.tail _ e))

theorem all_zero_of_sum (O : FiniteOrder A) {X : Type} (xs : List X) (f : X → K)
    (h : ∀ i, i ∈ xs → A.nonneg (f i)) (zero : sum A xs f = A.zero) :
    ∀ i, i ∈ xs → f i = A.zero := by
  induction xs with
  | nil => intro _ bad; cases bad
  | cons x xs ih =>
    have hRest (i : X) (hi : i ∈ xs) := h i (List.Mem.tail _ hi)
    have both := O.zeroPieces (h x (List.Mem.head _)) (sum_nonneg A O xs f hRest) zero
    intro i hi
    cases hi with
    | head => exact both.1
    | tail _ hin => exact ih hRest both.2 i hin

theorem mem_or_sum_point_zero {X : Type} [DecidableEq X] (i : X) (xs : List X) :
    i ∈ xs ∨ sum A xs (point A i) = A.zero := by
  induction xs with
  | nil => exact Or.inr rfl
  | cons j xs ih =>
    by_cases e : i=j
    · subst j
      exact Or.inl (List.Mem.head _)
    · cases ih with
      | inl hi => exact Or.inl (List.Mem.tail _ hi)
      | inr hs =>
        apply Or.inr
        change A.add (point A i j) (sum A xs (point A i)) = A.zero
        rw [point,ite_eq_right e,hs,A.zero_add]

theorem atom_in_list (O : FiniteOrder A) {X : Type} [DecidableEq X]
    (F : Atoms A X) (i : X) : i ∈ F.list := by
  cases mem_or_sum_point_zero A i F.list with
  | inl h => exact h
  | inr h => exact (O.oneNeZero ((F.point_total i).symm.trans h)).elim

theorem off_nonneg {X : Type} [DecidableEq X] (i : X) (p : X → K)
    (hn : ∀ j, A.nonneg (p j)) (j : X) : A.nonneg (off A i p j) := by
  unfold off
  split
  · exact A.zero_nonneg
  · exact hn j

theorem cost_certain (C : Complement A) (O : FiniteOrder A)
    {X : Type} [DecidableEq X] (F : Atoms A X) (D : Accounting A)
    (i : X) {p : X → K} (vp : Valid A F.list p) (hit : p i = A.one) :
    D.cost (point A i) p = A.zero := by
  have s := split_total A F i vp
  rw [hit] at s
  have sou := s.trans (A.add_zero A.one).symm
  have zero := all_zero_of_sum A O F.list (off A i p)
    (fun j _ => off_nonneg A i p vp.1 j) (C.addCancel sou)
  have eq (j : X) : p j = point A i j := by
    by_cases e : i = j
    · subst j
      exact hit.trans (ite_eq_left rfl).symm
    · have miss := zero j (atom_in_list A O F j)
      rw [off,ite_eq_right e] at miss
      exact miss.trans (ite_eq_right e).symm
  exact (D.congr (fun _ => rfl) eq).trans (D.self F.list (point_valid A F i))

#print axioms boolAtoms
#print axioms binary_valid
#print axioms split_total
#print axioms inverse_flag_valid
#print axioms reverse_final
#print axioms reverse_prior
#print axioms cost_point_binary
#print axioms realPointProduct
#print axioms sum_nonneg
#print axioms all_zero_of_sum
#print axioms atom_in_list
#print axioms off_nonneg
#print axioms cost_certain
end Edition.RealFlag
