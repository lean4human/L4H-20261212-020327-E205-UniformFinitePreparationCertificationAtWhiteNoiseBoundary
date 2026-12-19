import SpectralPrep
import VertexWeights
import Mathlib.Tactic.FieldSimp

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace WhiteNoise

variable {d : ℕ} {ι : Type*} [Fintype ι]

noncomputable def traceH : Herm d →ₗ[ℝ] ℝ := traceDual (identH d)

theorem traceH_eq (A : Herm d) : traceH A = A.val.trace.re := by
  simp [traceH,traceDual,tracePair,identH]

theorem traceH_ident (d : ℕ) : traceH (identH d) = (d : ℝ) := by
  simp [traceH_eq,identH, Matrix.trace_one]

noncomputable def responseSpace (M : ι → Herm d) : Submodule ℝ (ι→ℝ) where
  carrier := {x | ∀ β : ι→ℝ, (∑ b, β b • M b) = 0 → (∑ b, β b * x b) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy β hβ
    simp [mul_add,Finset.sum_add_distrib,hx β hβ,hy β hβ]
  smul_mem' := by
    intro r x hx β hβ
    change ∑ b, β b*(r*x b) = 0
    calc
      _ = r*∑ b, β b*x b := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = 0 := by rw [hx β hβ,mul_zero]

noncomputable def qweight (M : ι → Herm d) (b : ι) : ℝ := traceH (M b)/d

theorem qweight_response (M : ι → Herm d) (hd : 0 < d)
    (hM : ∀ b, (M b).val.PosSemidef) (hsum : ∑ b, M b = identH d) :
    qweight M ∈ responseSet (responseSpace M) := by
  have hdn : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨?_,?_,?_⟩
  · intro β hβ
    have h := congrArg (traceH (d := d)) hβ
    simp only [map_sum,map_smul,smul_eq_mul,map_zero] at h
    unfold qweight
    simp_rw [div_eq_mul_inv,← mul_assoc,← Finset.sum_mul]
    rw [h,zero_mul]
  · intro b
    rw [qweight,traceH_eq]
    exact div_nonneg (Complex.nonneg_iff.mp (hM b).trace_nonneg).1 (by positivity)
  · unfold qweight
    simp_rw [div_eq_mul_inv,← Finset.sum_mul,← map_sum,hsum,traceH_ident]
    exact mul_inv_cancel₀ hdn

omit [Fintype ι] in
theorem qweight_zero_effect (M : ι → Herm d) (hd : 0 < d)
    (hM : ∀ b, (M b).val.PosSemidef) (b : ι) (h : qweight M b = 0) :
    M b = 0 := by
  have hdn : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hr : (M b).val.trace.re = 0 := by
    have := (div_eq_zero_iff.mp h).resolve_right hdn
    rwa [traceH_eq] at this
  have hi := (Complex.nonneg_iff.mp (hM b).trace_nonneg).2
  apply Subtype.ext
  exact (hM b).trace_eq_zero_iff.mp (Complex.ext hr hi.symm)

theorem qweight_forced_zero (M : ι → Herm d) (hd : 0 < d)
    (hM : ∀ b, (M b).val.PosSemidef) (x : ι→ℝ) (hx : x ∈ responseSet (responseSpace M))
    (b : ι) (hb : qweight M b = 0) : x b = 0 := by
  classical
  have he := qweight_zero_effect M hd hM b hb
  have hβ : (∑ j, ((Pi.single b (1:ℝ) : ι → ℝ) j) • M j) = 0 := by
    simp [Pi.single_apply, he]
  have h := hx.1 (Pi.single b 1 : ι → ℝ) hβ
  simpa [Pi.single_apply] using h

noncomputable def noiseH (M : ι → Herm d) (η : ℝ) (b : ι) : Herm d :=
  η • M b + ((1-η)*qweight M b) • identH d

theorem sum_noise (M : ι → Herm d) (η : ℝ) (hd : 0 < d)
    (hM : ∀ b, (M b).val.PosSemidef) (hsum : ∑ b, M b = identH d) :
    ∑ b, noiseH M η b = identH d := by
  have hq := (qweight_response M hd hM hsum).2.2
  unfold noiseH
  rw [Finset.sum_add_distrib,← Finset.smul_sum,hsum,← Finset.sum_smul,
    ← Finset.mul_sum,hq,mul_one,← add_smul]
  ring_nf
  simp

omit [Fintype ι] in
theorem trace_noise (M : ι → Herm d) (η : ℝ) (hd : 0 < d) (b : ι) :
    traceH (noiseH M η b) = traceH (M b) := by
  have hdn : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold noiseH qweight
  simp only [map_add,map_smul,smul_eq_mul,traceH_ident]
  field_simp
  ring

theorem noise_identity (M : ι → Herm d) (η : ℝ) (β : ι→ℝ) (_hd : 0 < d)
    (h : ∑ b, β b • M b = 0) : ∑ b, β b • noiseH M η b = 0 := by
  have hβ := congrArg (traceH (d := d)) h
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at hβ
  have hq : ∑ b, β b * qweight M b = 0 := by
    unfold qweight
    simp_rw [div_eq_mul_inv,← mul_assoc,← Finset.sum_mul]
    rw [hβ,zero_mul]
  unfold noiseH
  simp_rw [smul_add,smul_smul]
  rw [Finset.sum_add_distrib]
  have h1 : (∑ b, (β b*η) • M b) = η • ∑ b, β b • M b := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [smul_smul,mul_comm]
  have h2 : (∑ b, (β b*((1-η)*qweight M b)) • identH d) =
      ((1-η)*∑ b, β b*qweight M b) • identH d := by
    rw [← Finset.sum_smul,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [h1,h2,h,hq,smul_zero,mul_zero,zero_smul,add_zero]

end WhiteNoise
