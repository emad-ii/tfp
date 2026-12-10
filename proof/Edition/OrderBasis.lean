import Edition.Probability
set_option genInjectivity false
namespace Edition.Probability
universe u
variable {S : Type u} {G : Grid S}

/-- A neighborhood in the inherited interval admits a one-sided order
interval below its point, or already contains bottom. -/
def HasLowerIntervalBasis (C : MarkedOrder G) (N : Neighborhoods S) : Prop :=
  ∀ x U, N.near x U → U G.bottom ∨ ∃ a, C.lt a x ∧
    ∀ y, C.lt a y → C.le y x → U y

theorem lowerMarksFromOrderBasis (C : MarkedOrder G) (N : Neighborhoods S)
    (basis : HasLowerIntervalBasis C N) :
    ∀ x U, N.near x U → ∃ d n, n ≤ d+1 ∧ C.le (G.mark d n) x ∧ U (G.mark d n) := by
  intro x U h
  cases basis x U h with
  | inl bot =>
    have order : C.le (G.mark 0 0) x := (G.first 0).symm ▸ C.bottom_le x
    have inside : U (G.mark 0 0) := (G.first 0).symm ▸ bot
    exact ⟨0,0,Nat.zero_le _,order,inside⟩
  | inr window =>
    obtain ⟨a,ax,contains⟩ := window
    obtain ⟨d,n,valid,above,below⟩ := C.between ax
    exact ⟨d,n,valid,C.weak below,contains _ above (C.weak below)⟩

theorem pointBelowTop (C : MarkedOrder G) (x : S) : C.le x G.top := by
  apply C.closedOrder
  intro h
  obtain ⟨d,n,valid,tm,_⟩ := C.between h
  have small : n*(d+1) ≤ (d+1)*(d+1) := Nat.mul_le_mul_right (d+1) valid
  have nm : C.le (G.mark d n) (G.mark d (d+1)) :=
    (C.markedOrder d n d (d+1) valid (Nat.le_refl _)).mpr small
  have below : C.le (G.mark d n) G.top := G.last d ▸ nm
  exact C.incompatible tm below
end Edition.Probability
#print axioms Edition.Probability.lowerMarksFromOrderBasis
#print axioms Edition.Probability.pointBelowTop
