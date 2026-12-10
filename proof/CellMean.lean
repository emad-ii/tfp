import CellLog
set_option genInjectivity false
namespace CellLog
open Edition.Optimization
open Edition.Arithmetic (mul_assoc)
open PositiveLog (digit offset grid powerMul powerAdd productPower)
universe u
variable {X : Type u}

private theorem swapPow (a b c : Nat) : (a^b)^c=(a^c)^b :=
  (powerMul a b c).symm.trans ((congrArg (a^·) (Nat.mul_comm b c)).trans (powerMul a c b))

private theorem middle (a b c d : Nat) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [←mul_assoc (a*b) c d,PositiveLog.shuffle a b c,mul_assoc (a*c) b d]

private theorem hybrid (L : List X) (w f a : X → Nat) (n : Nat) :
    weightProduct L w (fun i => 2^(f i)*a i^n) =
      2^(weightedSum L w f) * (weightProduct L w a)^n := by
  induction L with
  | nil => exact (Nat.mul_one _).symm.trans (congrArg (1*·) (Nat.one_pow n).symm)
  | cons i t ih =>
    change (2^(f i)*(a i)^n)^(w i) * weightProduct t w _ =
      2^(w i*f i + weightedSum t w f) * ((a i)^(w i)*weightProduct t w a)^n
    rw [ih, productPower,productPower,powerAdd,swapPow (a i) n (w i),
      Nat.mul_comm (w i) (f i),powerMul 2 (f i) (w i)]
    exact middle _ _ _ _

private theorem mono (L : List X) (w a b : X → Nat) (h : ∀ i∈L, a i≤b i) :
    weightProduct L w a ≤ weightProduct L w b := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons i t ih =>
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (h i (.head _)) _) (ih fun j hj => h j (.tail _ hj))

private theorem sums_one (L : List X) (w f : X → Nat) :
    weightedSum L w (fun i => f i+1) = weightedSum L w f + sumMass L w := by
  induction L with
  | nil => rfl
  | cons i t ih =>
    change w i*(f i+1)+weightedSum t w (fun i => f i+1)=
      (w i*f i+weightedSum t w f)+(w i+sumMass t w)
    rw [Nat.mul_succ,ih,←Nat.add_assoc,←Nat.add_assoc]
    have eq : w i+weightedSum t w f=weightedSum t w f+w i := Nat.add_comm _ _
    rw [Nat.add_assoc (w i*f i) (w i) _,eq,←Nat.add_assoc]

/-- Multiply the separately computed signed grid bounds, including negative logs,
retaining an error of precisely one tick per unit of total weight. -/
theorem weighted_grid (L : List X) (w : X → Nat) (r : X → PositiveLog.Ratio)
    (n : Nat) (hn : 0<n) :
    let U := weightedSum L w (fun i => digit (r i) n)
    let V := weightedSum L w (fun i => offset (r i) n)
    let A := weightProduct L w (fun i => (r i).num)
    let B := weightProduct L w (fun i => (r i).den)
    2^U*B^n ≤ 2^V*A^n ∧ 2^V*A^n ≤ 2^(U+sumMass L w)*B^n := by
  let u := fun i => digit (r i) n
  let v := fun i => offset (r i) n
  let a := fun i => (r i).num
  let b := fun i => (r i).den
  let l := fun i => 2^(u i)*b i^n
  let mid := fun i => 2^(v i)*a i^n
  let t := fun i => 2^(u i+1)*b i^n
  have low : ∀ i, l i ≤ mid i := by
    intro i
    change 2^(u i)*b i^n ≤ _
    rw [Nat.mul_comm]
    exact Nat.le_of_lt (grid (r i) n hn).1
  have high : ∀ i, mid i ≤ t i := by
    intro i
    change _ ≤ 2^(u i+1)*b i^n
    rw [Nat.mul_comm (2^(u i+1))]
    exact (grid (r i) n hn).2
  have left := mono L w l mid (fun i _ => low i)
  have right := mono L w mid t (fun i _ => high i)
  change weightProduct L w (fun i => 2^(u i)*b i^n) ≤ weightProduct L w (fun i => 2^(v i)*a i^n) at left
  change weightProduct L w (fun i => 2^(v i)*a i^n) ≤ weightProduct L w (fun i => 2^(u i+1)*b i^n) at right
  rw [hybrid,hybrid] at left right
  rw [sums_one L w u] at right
  exact ⟨left,right⟩

theorem cell_mean_grid (L : List X) (q p : X → Nat) (hq : 0<sumMass L q)
    (hp : 0<sumMass L p) (s : Supported L q p) (n : Nat) (hn : 0<n) :
    let r := cell q p (sumMass L q) (sumMass L p)
    let U := weightedSum L q (fun i => digit (r i) n)
    let V := weightedSum L q (fun i => offset (r i) n)
    let c := cost L q p
    2^U*c.denominator^n ≤ 2^V*c.numerator^n ∧
      2^V*c.numerator^n ≤ 2^(U+sumMass L q)*c.denominator^n := by
  let r := cell q p (sumMass L q) (sumMass L p)
  have bounds := weighted_grid L q r n hn
  have comp := cell_components L q p hq hp s
  dsimp only at bounds comp ⊢
  rw [←comp.1,←comp.2]
  exact bounds

#print axioms weighted_grid
#print axioms cell_mean_grid
end CellLog
