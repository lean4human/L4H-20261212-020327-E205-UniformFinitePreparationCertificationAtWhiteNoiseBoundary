import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Star.Module

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace WhiteNoise

variable {d : ℕ}

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

noncomputable abbrev Herm (d : ℕ) := selfAdjoint.submodule ℝ (Mat d)

theorem hermitian (A : Herm d) : A.val.IsHermitian := by
  exact A.prop

def ofHerm (A : Mat d) (h : A.IsHermitian) : Herm d := ⟨A,h⟩

noncomputable def identH (d : ℕ) : Herm d := ⟨1,show star (1 : Mat d) = 1 from star_one (Mat d)⟩

noncomputable def tracePair (A B : Herm d) : ℝ := (A.val * B.val).trace.re

theorem tracePair_symm (A B : Herm d) : tracePair A B = tracePair B A := by
  unfold tracePair
  rw [Matrix.trace_mul_comm]

noncomputable def traceDual (A : Herm d) : Module.Dual ℝ (Herm d) where
  toFun B := tracePair A B
  map_add' B C := by simp [tracePair,mul_add,trace_add]
  map_smul' r B := by
    simp [tracePair, Matrix.trace_smul]

noncomputable def traceDualMap (d : ℕ) : Herm d →ₗ[ℝ] Module.Dual ℝ (Herm d) where
  toFun A := traceDual A
  map_add' A B := by
    ext C
    simp [traceDual,tracePair,add_mul,trace_add]
  map_smul' r A := by
    ext C
    simp [traceDual,tracePair,Matrix.trace_smul]

theorem tracePair_self_pos (A : Herm d) (hA : A ≠ 0) : 0 < tracePair A A := by
  have hH : A.valᴴ = A.val := hermitian A
  have hP := Matrix.posSemidef_conjTranspose_mul_self A.val
  have hP' : (A.val*A.val).PosSemidef := by simpa [hH] using hP
  have htr : (A.val*A.val).trace ≠ 0 := by
    intro h
    have hh : (A.valᴴ*A.val).trace = 0 := by simpa [hH] using h
    have hz := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hh
    exact hA (Subtype.ext hz)
  have hnon := hP'.trace_nonneg
  have hpos : 0 < (A.val*A.val).trace := lt_of_le_of_ne hnon htr.symm
  unfold tracePair
  exact (Complex.pos_iff.mp hpos).1

theorem traceDual_surj (d : ℕ) : Function.Surjective (traceDualMap d) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp
  apply LinearMap.ker_eq_bot.mp
  rw [eq_bot_iff]
  intro A hA
  by_contra hne
  have hz : traceDualMap d A = 0 := hA
  have hpair : tracePair A A = 0 := congrArg (fun f : Module.Dual ℝ (Herm d) => f A) hz
  exact (tracePair_self_pos A hne).ne' hpair

end WhiteNoise
