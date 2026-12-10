import Edition.PositiveEnvelope
import Edition.MarkedHardCharts
import Edition.HistoryKL

set_option genInjectivity false
namespace Edition.MarkedSupportOrder
open Optimization RealKLExtension
open Edition.Arithmetic (mul_assoc)
universe u
variable {X : Type u}

theorem sorted (L : List X) (sel : X → Bool) :
    ((L.filter sel)++(L.filter (fun i=> !(sel i)))).Perm L := by
  induction L with
  | nil => exact .nil
  | cons i xs ih =>
    cases h : sel i with
    | false =>
      rw [List.filter_cons_of_neg (fun eqn=>Bool.noConfusion (eqn.symm.trans h)),
        List.filter_cons_of_pos (p:=fun j=> !(sel j)) (by change (!(sel i)) = true; rw [h]; rfl)]
      exact List.perm_middle.trans (.cons i ih)
    | true =>
      rw [List.filter_cons_of_pos h,List.filter_cons_of_neg (p:=fun j=> !(sel j)) (by
        change ¬ ((!(sel i)) = true); rw [h]; exact Bool.noConfusion)]
      exact .cons i ih

theorem mem_to {A B : List X} (order : A.Perm B) {i : X} (hi : i∈A) : i∈B := by
  induction order with
  | nil => exact hi
  | cons x _ ih => cases hi with
                   | head => exact .head _
                   | tail _ h => exact .tail _ (ih h)
  | swap x y _ => cases hi with
                  | head => exact .tail _ (.head _)
                  | tail _ h => cases h with
                                | head => exact .head _
                                | tail _ h => exact .tail _ (.tail _ h)
  | trans _ _ a b => exact b (a hi)

theorem nodup_to {A B : List X} (order : A.Perm B) (nd : A.Nodup) : B.Nodup := by
  induction order with
  | nil => exact .nil
  | cons x order ih =>
    cases nd with
    | cons apart rest => exact .cons (fun i hi=>apart i (mem_to order.symm hi)) (ih rest)
  | swap x y tail =>
    cases nd with
    | cons d e =>
      cases e with
      | cons f g =>
        refine .cons (fun i hi => ?_) (.cons (fun i hi => d i (.tail _ hi)) g)
        cases hi with
        | head => exact fun h=> d x (.head _) h.symm
        | tail _ h => exact f _ h
  | trans _ _ a b => exact b (a nd)

theorem selected (L : List X) (sel : X → Bool) {i : X} (hi : i∈L.filter sel) : sel i=true := by
  induction L with
  | nil => nomatch hi
  | cons x xs ih =>
    cases h : sel x with
    | true =>
      rw [List.filter_cons_of_pos h] at hi
      cases hi with
      | head => exact h
      | tail _ ht => exact ih ht
    | false =>
      rw [List.filter_cons_of_neg (fun eqn=>Bool.noConfusion (eqn.symm.trans h))] at hi
      exact ih hi

theorem mass {A B : List X} (order : A.Perm B) (q : X → Nat) : sumMass A q=sumMass B q := by
  induction order with
  | nil => rfl
  | cons x _ ih => exact congrArg (q x+·) ih
  | swap x y l =>
    change q y+(q x+_)=q x+(q y+_)
    rw [←Nat.add_assoc,Nat.add_comm (q y) (q x),Nat.add_assoc]
  | trans _ _ h t => exact h.trans t

theorem prod {A B : List X} (order : A.Perm B) (q p : X → Nat) : weightProduct A q p=weightProduct B q p := by
  induction order with
  | nil => rfl
  | cons x _ ih => exact congrArg (p x ^ q x * ·) ih
  | swap x y l =>
    change (p y^q y)*(p x^q x*_)= (p x^q x)*(p y^q y*_)
    rw [←mul_assoc,Nat.mul_comm (p y^q y) (p x^q x),mul_assoc]
  | trans _ _ h t => exact h.trans t

theorem sameCost {A B : List X} (order : A.Perm B) (q p : X → Nat) : cost A q p=cost B q p := by
  unfold cost
  rw [mass order q,mass order p,prod order q q,prod order q p]

private theorem mass_ext {a b : PointScore.Mass} (n : a.num=b.num) (d : a.den=b.den) : a=b := by
  cases a; cases b; cases n; cases d; rfl

private theorem value_ext {a b : RationalKL.BitValue} (d : a.divisor=b.divisor) (s : a.stream=b.stream) : a=b := by
  cases a; cases b; cases d; cases s; rfl

theorem value {A B : List X} (order : A.Perm B) (q p : X → Nat) (hq hp hf hq' hp' hf') :
    RationalKL.finiteValue A q p hq hp hf = RationalKL.finiteValue B q p hq' hp' hf' := by
  apply value_ext (mass order q)
  apply congrArg LogReal.minusLogTwo
  exact mass_ext (congrArg Optimization.Ratio.denominator (sameCost order q p))
    (congrArg Optimization.Ratio.numerator (sameCost order q p))

theorem evaluate {A B : List X} (order : A.Perm B) (q p : X → Nat) (hq hp hq' hp') :
    RationalKL.evaluate A q p hq hp=RationalKL.evaluate B q p hq' hp' := by
  cases Nat.lt_or_ge 0 (cost A q p).denominator with
  | inl fa =>
    have fb : 0 < (cost B q p).denominator := (sameCost order q p) ▸ fa
    unfold RationalKL.evaluate
    rw [dite_eq_left fa,dite_eq_left fb]
    exact congrArg some (value order q p _ _ _ _ _ _)

  | inr ea =>
    have eb : 0 ≥ (cost B q p).denominator := (sameCost order q p) ▸ ea
    unfold RationalKL.evaluate
    rw [dite_eq_right (Nat.not_lt_of_ge ea),dite_eq_right (Nat.not_lt_of_ge eb)]

end Edition.MarkedSupportOrder
#print axioms Edition.MarkedSupportOrder.sorted
#print axioms Edition.MarkedSupportOrder.nodup_to
#print axioms Edition.MarkedSupportOrder.evaluate
