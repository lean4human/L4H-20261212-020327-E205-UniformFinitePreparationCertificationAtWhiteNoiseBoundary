import PSDCone

open Matrix Set
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace WhiteNoise

variable {d : ℕ} {ι : Type*} [Fintype ι]

noncomputable def tuplePSD (M : ι → Herm d) :
    Set (↥(vertices (responseSpace M)) → Herm d) :=
  {A | ∀ i, A i ∈ psdSet d}

theorem tuplePSD_convex (M : ι → Herm d) : Convex ℝ (tuplePSD M) := by
  intro A hA B hB a b ha hb hab i
  exact psdSet_convex d (hA i) (hB i) ha hb hab

theorem tuplePSD_zero (M : ι → Herm d) : (0 : ↥(vertices (responseSpace M)) → Herm d) ∈ tuplePSD M :=
  fun _ => psdSet_zero d

theorem tuplePSD_smul (M : ι → Herm d) {A : ↥(vertices (responseSpace M)) → Herm d}
    (hA : A ∈ tuplePSD M) (r : ℝ) (hr : 0 ≤ r) : r • A ∈ tuplePSD M :=
  fun i => psdSet_smul (hA i) r hr

theorem tuplePSD_closed (M : ι → Herm d) : IsClosed (tuplePSD M) := by
  rw [show tuplePSD M = ⋂ i : ↥(vertices (responseSpace M)),
    (fun A : ↥(vertices (responseSpace M)) → Herm d => A i) ⁻¹' psdSet d by ext A; simp [tuplePSD]]
  exact isClosed_iInter fun i => (psdSet_closed d).preimage (continuous_apply i)

theorem scalar_tuple_interior (M : ι → Herm d)
    (w : ↥(vertices (responseSpace M)) → ℝ) (hw : ∀ i, 0 < w i) :
    (fun i => w i • identH d) ∈ interior (tuplePSD M) := by
  classical
  let U := ⋂ i : ↥(vertices (responseSpace M)), (fun A : ↥(vertices (responseSpace M)) → Herm d => A i) ⁻¹' interior (psdSet d)
  have hopen : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_interior.preimage (continuous_apply i)
  have hsub : U ⊆ tuplePSD M := fun A h i => interior_subset (Set.mem_iInter.mp h i)
  exact interior_maximal hsub hopen (Set.mem_iInter.mpr fun i => scalar_ident_interior d (w i) (hw i))

noncomputable def normalizedPSD (M : ι → Herm d) :
    Set (↥(vertices (responseSpace M)) → Herm d) :=
  {A ∈ tuplePSD M | ∑ i, A i = identH d}

theorem normalizedPSD_compact (M : ι → Herm d) : IsCompact (normalizedPSD M) := by
  classical
  have hc : IsClosed (normalizedPSD M) :=
    (tuplePSD_closed M).inter (isClosed_eq (continuous_finsetSum _ fun i _ =>
      continuous_apply i) continuous_const)
  apply (isCompact_closedBall (0 : ↥(vertices (responseSpace M)) → Herm d) 1).of_isClosed_subset hc
  intro A hA
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  have hn : ∀ j, 0 ≤ (A j).val := fun j => Matrix.nonneg_iff_posSemidef.mpr (hA.1 j)
  have hsum := congrArg (fun B : Herm d => B.val) hA.2
  simp only [Submodule.coe_sum] at hsum
  change (∑ j, (A j).val) = 1 at hsum
  have hle : (A i).val ≤ 1 := hsum ▸ Finset.single_le_sum
    (fun j _ => hn j) (Finset.mem_univ i)
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ (hn i)).mpr hle

end WhiteNoise
