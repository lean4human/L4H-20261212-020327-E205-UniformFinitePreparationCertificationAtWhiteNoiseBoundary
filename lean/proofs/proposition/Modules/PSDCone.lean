import ResponseLift
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

open Matrix Set
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace WhiteNoise

variable {d : ℕ}

def psdSet (d : ℕ) : Set (Herm d) := {A | A.val.PosSemidef}

theorem psdSet_zero (d : ℕ) : (0 : Herm d) ∈ psdSet d := by
  exact Matrix.PosSemidef.zero

theorem psdSet_smul {A : Herm d} (hA : A ∈ psdSet d) (t : ℝ) (ht : 0 ≤ t) :
    t • A ∈ psdSet d := Matrix.PosSemidef.smul hA ht

theorem psdSet_convex (d : ℕ) : Convex ℝ (psdSet d) := by
  intro A hA B hB a b ha hb _
  exact (Matrix.PosSemidef.smul hA ha).add (Matrix.PosSemidef.smul hB hb)

theorem psdSet_closed (d : ℕ) : IsClosed (psdSet d) :=
  Matrix.posSemidef_is_closed.preimage continuous_subtype_val

theorem scalar_ident_interior (d : ℕ) (lam : ℝ) (hlam : 0 < lam) :
    lam • identH d ∈ interior (psdSet d) := by
  have hball : Metric.ball (lam • identH d) lam ⊆ psdSet d := by
    intro A hA
    have hnorm : ‖A.val-lam • (1:Mat d)‖ < lam := by
      simpa [Metric.mem_ball,dist_eq_norm, identH] using hA
    let D : Herm d := A-lam • identH d
    have hD : IsSelfAdjoint D.val := D.prop
    have hh := hD.neg_algebraMap_norm_le_self
    change -algebraMap ℝ (Mat d) ‖D.val‖ ≤ D.val at hh
    have hl : algebraMap ℝ (Mat d) ‖D.val‖ ≤ algebraMap ℝ (Mat d) lam :=
      (algebraMap_mono (α := ℝ) (β := Mat d)) hnorm.le
    have hneg : -(algebraMap ℝ (Mat d) lam) ≤ D.val := (neg_le_neg hl).trans hh
    have he : algebraMap ℝ (Mat d) lam = lam • (1:Mat d) := Algebra.algebraMap_eq_smul_one lam
    rw [he] at hneg
    change -(lam • (1:Mat d)) ≤ A.val-lam • (1:Mat d) at hneg
    have hpos : (0:Mat d) ≤ A.val := by
      have h := add_le_add_right hneg (lam • (1:Mat d))
      simpa using h
    exact Matrix.nonneg_iff_posSemidef.mp hpos
  exact interior_maximal hball Metric.isOpen_ball (Metric.mem_ball_self hlam)

end WhiteNoise
