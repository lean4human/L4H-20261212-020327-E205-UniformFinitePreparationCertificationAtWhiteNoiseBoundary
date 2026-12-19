import ResponseDirection
import LinearImageWitness
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace WhiteNoise

variable {d : ℕ} {ι : Type*} [Fintype ι]

noncomputable def responseMap (M : ι → Herm d) :
    (↥(vertices (responseSpace M)) → Herm d) →ₗ[ℝ] (Herm d × (ι→Herm d)) where
  toFun A := (∑ i,A i, fun b => ∑ i, i.val b • A i)
  map_add' A B := by
    apply Prod.ext
    · simp [Finset.sum_add_distrib]
    · funext b
      simp [smul_add,Finset.sum_add_distrib]
  map_smul' r A := by
    apply Prod.ext
    · simp [Finset.smul_sum]
    · funext b
      simp only [Pi.smul_apply, RingHom.id_apply]
      change (∑ i, i.val b • (r • A i)) = r • ∑ i, i.val b • A i
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul,smul_smul,mul_comm]

theorem responseMap_apply (M : ι→Herm d) (A : ↥(vertices (responseSpace M))→Herm d) :
    responseMap M A = (∑ i,A i,fun b => ∑ i,i.val b • A i) := rfl

theorem response_direction_lift (M D : ι→Herm d) (hd : 0 < d)
    (hM : ∀ b, (M b).val.PosSemidef) (hMsum : ∑ b,M b=identH d)
    (hDsum : ∑ b,D b=0)
    (hD : ∀ β : ι→ℝ, (∑ b, β b • M b)=0 → (∑ b, β b • D b)=0) :
    (0, D) ∈ LinearMap.range (responseMap M) := by
  classical
  let B := Module.finBasis ℝ (Herm d)
  let coord := fun k => B.coord k
  let v := fun k b => coord k (D b)
  have hq := qweight_response M hd hM hMsum
  have hv (k) : v k ∈ responseSpace M := by
    intro β hβ
    have h := congrArg (coord k) (hD β hβ)
    simpa [v,map_sum,map_smul,smul_eq_mul] using h
  have hvs (k) : ∑ b,v k b=0 := by
    have h := congrArg (coord k) hDsum
    simpa [v,map_sum] using h
  have hw (k) := direction_weights (responseSpace M) (qweight M) (v k) hq
    (hv k) (hvs k) (effect_direction_zero M hd hM _ (hv k))
  choose w hws hwe using hw
  let A : ↥(vertices (responseSpace M))→Herm d := fun i => ∑ k,w k i • B k
  refine ⟨A,?_⟩
  rw [responseMap_apply]
  apply Prod.ext
  · change (∑ i,A i)=0
    unfold A
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul,hws,zero_smul]
    simp
  · funext b
    change (∑ i,i.val b • A i)=D b
    unfold A
    simp_rw [Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    have hweights (k) : (∑ i : ↥(vertices (responseSpace M)), i.val b * w k i) = v k b := by
      have h := congrArg (fun f : ι→ℝ => f b) (hwe k)
      simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using h
    simp_rw [← Finset.sum_smul, hweights]
    exact B.sum_repr (D b)

end WhiteNoise
