import Edition.Probability
import Edition.NatArithmetic
set_option genInjectivity false
namespace Edition.Probability
universe u
variable {S : Type u} {G : Grid S}

theorem commonDenom (C : MarkedOrder G) (d n e m : Nat)
    (hn : n ≤ d+1) (hm : m ≤ e+1) :
    ∃ D i j, i ≤ D+1 ∧ j ≤ D+1 ∧
      G.mark D i = G.mark d n ∧ G.mark D j = G.mark e m := by
  let D := d*(e+1)+e
  have eqD : D+1 = (d+1)*(e+1) := by
    change d*(e+1)+e+1 = (d+1)*(e+1)
    rw [Nat.succ_mul,Nat.add_assoc]
  have hi : n*(e+1) ≤ D+1 := eqD.symm ▸ Nat.mul_le_mul_right (e+1) hn
  have hj : m*(d+1) ≤ D+1 := by
    rw [eqD,Nat.mul_comm (d+1)]
    exact Nat.mul_le_mul_right (d+1) hm
  have hiCross : (n*(e+1))*(d+1) = n*(D+1) := by
    rw [eqD,Edition.Arithmetic.mul_assoc,Nat.mul_comm (e+1) (d+1)]
  have hjCross : (m*(d+1))*(e+1) = m*(D+1) := by rw [eqD,Edition.Arithmetic.mul_assoc]
  refine ⟨D,n*(e+1),m*(d+1),hi,hj, C.antisymm ?_ ?_, C.antisymm ?_ ?_⟩
  · exact (C.markedOrder D _ d n hi hn).mpr (Nat.le_of_eq hiCross)
  · exact (C.markedOrder d n D _ hn hi).mpr (Nat.le_of_eq hiCross.symm)
  · exact (C.markedOrder D _ e m hj hm).mpr (Nat.le_of_eq hjCross)
  · exact (C.markedOrder e m D _ hm hj).mpr (Nat.le_of_eq hjCross.symm)

/-- D3's same-row rational join and downward closure derive rational density
in the original graph, using lower scalar marks and the graph rectangle basis. -/
theorem joinDensityFromBelow (C : MarkedOrder G) (N : Neighborhoods S)
    (T : Neighborhoods (JoinPoint G))
    (lowerMarks : ∀ x U, N.near x U →
      ∃ d n, n ≤ d+1 ∧ C.le (G.mark d n) x ∧ U (G.mark d n))
    (rectangle : ∀ t U, T.near t U → ∃ V W,
      N.near t.left V ∧ N.near t.right W ∧
      ∀ q : JoinPoint G, V q.left → W q.right → U q)
    (down : ∀ {x y} {t : JoinPoint G}, C.le x t.left → C.le y t.right → ∃ z, G.join x y z)
    (cap : ∀ {d i j z}, i ≤ d+1 → j ≤ d+1 → G.join (G.mark d i) (G.mark d j) z → i+j ≤ d+1)
    (rational : ∀ d i j, i+j ≤ d+1 → G.join (G.mark d i) (G.mark d j) (G.mark d (i+j))) :
    ∀ t U, T.near t U → ∃ q, RationalJoin G q ∧ U q := by
  intro t U near
  obtain ⟨V,W,hV,hW,cover⟩ := rectangle t U near
  obtain ⟨d,n,hn,bn,vn⟩ := lowerMarks t.left V hV
  obtain ⟨e,m,hm,bm,wm⟩ := lowerMarks t.right W hW
  obtain ⟨D,i,j,hi,hj,ei,ej⟩ := commonDenom C d n e m hn hm
  obtain ⟨z,hz⟩ := down (t := t) (ei.symm ▸ bn) (ej.symm ▸ bm)
  have hcap := cap hi hj hz
  let q : JoinPoint G := ⟨G.mark D i,G.mark D j,G.mark D (i+j),rational D i j hcap⟩
  have vq : V (G.mark D i) := ei.symm ▸ vn
  have wq : W (G.mark D j) := ej.symm ▸ wm
  exact ⟨q,⟨D,i,j,hcap,rfl,rfl,rfl⟩,cover q vq wq⟩
end Edition.Probability
#print axioms Edition.Probability.commonDenom
#print axioms Edition.Probability.joinDensityFromBelow
