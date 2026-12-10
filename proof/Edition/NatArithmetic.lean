import Init

namespace Edition.Arithmetic

/-- A direct proof avoids the transitive extensionality dependency of the
standard library proof in the pinned release. -/
theorem mul_assoc (a b c : Nat) : (a*b)*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => exact (congrArg (· + a*b) ih).trans (Nat.mul_add a (b*c) b).symm

end Edition.Arithmetic
#print axioms Edition.Arithmetic.mul_assoc
