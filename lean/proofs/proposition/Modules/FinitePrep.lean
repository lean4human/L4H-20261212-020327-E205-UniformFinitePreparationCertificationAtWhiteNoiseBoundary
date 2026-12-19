import TraceWitness

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace WhiteNoise

variable {d : ℕ} {ι : Type*} [Fintype ι]

abbrev PrepIndex (M : ι → Herm d) :=
  (ι × Fin d) ⊕
    ((↥(vertices (responseSpace M)) × Fin d) ⊕
      (Fin (Module.finrank ℝ (Herm d)) × Fin d))

noncomputable def prep (M : ι → Herm d) (Z : Herm d) (H : ι → Herm d) :
    PrepIndex M → Herm d
  | .inl (b,j) => eigenPrep (H b) j
  | .inr (.inl (i,j)) => eigenPrep (residual M Z H i) j
  | .inr (.inr (k,j)) => eigenPrep (Module.finBasis ℝ (Herm d) k) j

theorem prep_density (M : ι → Herm d) (Z : Herm d) (H : ι → Herm d)
    (a : PrepIndex M) : density (prep M Z H a) := by
  rcases a with ⟨b,j⟩ | (⟨i,j⟩ | ⟨k,j⟩) <;> exact eigenPrep_density _ _

theorem prep_span (M : ι → Herm d) (Z : Herm d) (H : ι → Herm d) :
    Submodule.span ℝ (Set.range (prep M Z H)) = ⊤ := by
  let B := Module.finBasis ℝ (Herm d)
  have hB (k) : B k ∈ Submodule.span ℝ (Set.range (prep M Z H)) := by
    rw [← eigenPrep_expansion (B k)]
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (Sum.inr (k,j)),rfl⟩)
  apply eq_top_iff.mpr
  intro A _
  rw [← B.sum_repr A]
  apply Submodule.sum_mem
  intro k _
  exact Submodule.smul_mem _ _ (hB k)

theorem prep_representation (M : ι → Herm d) (Z : Herm d) (H : ι → Herm d) :
    ∃ w : PrepIndex M → ι → ℝ, ∀ b, (∑ a, w a b • prep M Z H a) = H b := by
  classical
  choose v hv using fun b : ι => (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (show H b ∈ Submodule.span ℝ (Set.range (prep M Z H)) by rw [prep_span]; trivial)
  exact ⟨fun a b => v b a,hv⟩

theorem nonneg_residual_pair (M : ι → Herm d) (Z : Herm d) (H : ι → Herm d)
    (i : ↥(vertices (responseSpace M))) (B : Herm d)
    (hK : (residual M Z H i).val.PosSemidef)
    (hB : ∀ a : PrepIndex M, 0 ≤ tracePair B (prep M Z H a)) :
    0 ≤ tracePair B (residual M Z H i) := by
  change 0 ≤ traceDual B (residual M Z H i)
  rw [← eigenPrep_expansion (residual M Z H i),map_sum]
  apply Finset.sum_nonneg
  intro j _
  rw [map_smul,smul_eq_mul]
  exact mul_nonneg (hK.eigenvalues_nonneg j) (hB (Sum.inr (Sum.inl (i,j))))

theorem finite_prep_table_bound
    (M : ι → Herm d) (Z : Herm d) (H : ι → Herm d)
    (w : PrepIndex M → ι → ℝ) (hw : ∀ b, (∑ a, w a b • prep M Z H a)=H b)
    (hK : ∀ i, (residual M Z H i).val.PosSemidef)
    (B : ↥(vertices (responseSpace M)) → Herm d) (hBsum : ∑ i,B i=identH d)
    (hB : ∀ i a, 0 ≤ tracePair (B i) (prep M Z H a))
    (p : PrepIndex M → ι → ℝ)
    (hp : ∀ a b, p a b = ∑ i, i.val b * tracePair (B i) (prep M Z H a)) :
    (∑ a, ∑ b, w a b * p a b) ≤ tracePair Z (identH d) := by
  have hleft : (∑ a, ∑ b, w a b * p a b) = ∑ i, ∑ b, i.val b * tracePair (B i) (H b) := by
    simp_rw [hp,Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset ι))
      (t := (Finset.univ : Finset ↥(vertices (responseSpace M))))]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [← hw b]
    change _ = i.val b * traceDual (B i) (∑ a, w a b • prep M Z H a)
    simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    change w a b * (i.val b * tracePair (B i) (prep M Z H a)) =
      i.val b * (w a b * tracePair (B i) (prep M Z H a))
    ring
  have hright : tracePair Z (identH d) = ∑ i, tracePair (B i) Z := by
    change traceDual Z (identH d) = _
    rw [← hBsum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact tracePair_symm _ _
  rw [hleft,hright]
  apply Finset.sum_le_sum
  intro i _
  have h := nonneg_residual_pair M Z H i (B i) (hK i) (hB i)
  change 0 ≤ traceDual (B i) (Z-∑ b,i.val b • H b) at h
  simp only [map_sub,map_sum,map_smul,smul_eq_mul,sub_nonneg] at h
  exact h

end WhiteNoise
