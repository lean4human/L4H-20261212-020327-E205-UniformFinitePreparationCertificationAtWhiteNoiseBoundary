import HermitianSpace

open Matrix Unitary
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace WhiteNoise

variable {d : ℕ}

def density (ρ : Herm d) : Prop := ρ.val.PosSemidef ∧ ρ.val.trace = 1

noncomputable def eigenPrep (A : Herm d) (i : Fin d) : Herm d :=
  let u := fun j => (hermitian A).eigenvectorUnitary j i
  ofHerm (vecMulVec u (star u)) (posSemidef_vecMulVec_self_star u).isHermitian

theorem eigenPrep_density (A : Herm d) (i : Fin d) : density (eigenPrep A i) := by
  let U : Mat d := (hermitian A).eigenvectorUnitary
  let u := fun j => U j i
  change (vecMulVec u (star u)).PosSemidef ∧ (vecMulVec u (star u)).trace = 1
  refine ⟨posSemidef_vecMulVec_self_star u,?_⟩
  have h : Uᴴ*U=1 := by
    exact Unitary.coe_star_mul_self (hermitian A).eigenvectorUnitary
  have hi := congrArg (fun M : Mat d => M i i) h
  rw [Matrix.trace_vecMulVec,dotProduct_comm]
  simpa [u,Matrix.mul_apply,Matrix.one_apply,dotProduct] using hi

theorem eigenPrep_expansion (A : Herm d) :
    (∑ i, (hermitian A).eigenvalues i • eigenPrep A i) = A := by
  apply Subtype.ext
  simp only [Submodule.coe_sum,Submodule.coe_smul]
  change (∑ i, (hermitian A).eigenvalues i • (eigenPrep A i).val) = A.val
  calc
    _ = ((hermitian A).eigenvectorUnitary : Mat d) *
        diagonal (fun i => ((hermitian A).eigenvalues i : ℂ)) *
        ((hermitian A).eigenvectorUnitary : Mat d)ᴴ := by
      ext i j
      rw [Matrix.mul_apply]
      simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.mul_diagonal,Matrix.conjTranspose_apply,
        eigenPrep,ofHerm,Matrix.vecMulVec_apply,Pi.star_apply]
      apply Finset.sum_congr rfl
      intro k _
      rw [Complex.real_smul]
      ring
    _ = A.val := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,Function.comp_def,Matrix.mul_assoc] using (hermitian A).spectral_theorem.symm

theorem eigenPrep_pair (A : Herm d) (i : Fin d) :
    tracePair A (eigenPrep A i) = (hermitian A).eigenvalues i := by
  let u := fun j => (hermitian A).eigenvectorUnitary j i
  change (A.val * vecMulVec u (star u)).trace.re = _
  rw [Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm]
  exact ((hermitian A).eigenvalues_eq i).symm

theorem psd_of_pair_nonneg (A : Herm d) (h : ∀ ρ : Herm d, density ρ → 0 ≤ tracePair A ρ) :
    A.val.PosSemidef := by
  apply (hermitian A).posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  rw [← eigenPrep_pair A i]
  exact h _ (eigenPrep_density A i)

theorem density_span (d : ℕ) :
    Submodule.span ℝ {ρ : Herm d | density ρ} = ⊤ := by
  apply eq_top_iff.mpr
  intro A _
  rw [← eigenPrep_expansion A]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (eigenPrep_density A i))

end WhiteNoise
