import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith

open Set

namespace WhiteNoise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cone_boundary_witness (C : Set E) (hC : Convex ℝ C)
    (hzero : (0:E) ∈ C) (hsmul : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C)
    (x y : E) (η : ℝ) (hη : 0 ≤ η)
    (hx : x ∈ interior C) (hb : x+η • y ∈ C)
    (hboundary : x+η • y ∉ interior C) :
    ∃ L : E →L[ℝ] ℝ, (∀ z ∈ C, 0 ≤ L z) ∧ L x = η ∧ L y = -1 := by
  obtain ⟨f,hf,hsep⟩ := geometric_hahn_banach_of_nonempty_interior_point hC hboundary ⟨x,hx⟩
  let z := x+η • y
  have hz0 : f z = 0 := by
    have h1 := hsep 0 hzero
    have h2 := hsep (2 • z) (hsmul z hb 2 (by norm_num))
    change f 0 ≤ f z at h1
    change f ((2:ℝ) • z) ≤ f z at h2
    simp at h1
    simp [two_mul] at h2
    linarith
  have hbound : ∀ a ∈ C, f a ≤ 0 := by
    intro a ha
    exact (hsep a ha).trans (le_of_eq hz0)
  have hfx : f x < 0 := by
    have hsub : f '' interior C ⊆ Iic (0:ℝ) := by
      rintro _ ⟨a,ha,rfl⟩
      exact hbound a (interior_subset ha)
    have hopen : IsOpen (f '' interior C) :=
      f.isOpenMap_of_ne_zero hf _ isOpen_interior
    have hsub' := interior_maximal hsub hopen
    rw [interior_Iic] at hsub'
    exact hsub' ⟨x,hx,rfl⟩
  have hlin : f x + η * f y = 0 := by
    simpa [z] using hz0
  have hfy : 0 < f y := by
    by_contra! hn
    have hproduct := mul_nonpos_of_nonneg_of_nonpos hη hn
    linarith
  let L : E →L[ℝ] ℝ := (-(f y)⁻¹) • f
  refine ⟨L,?_,?_,?_⟩
  · intro a ha
    change 0 ≤ -(f y)⁻¹ * f a
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) (hbound a ha)
  · change -(f y)⁻¹*f x = η
    have hfxx : f x = -(η*f y) := by linarith
    rw [hfxx]
    field_simp
  · change -(f y)⁻¹*f y = -1
    rw [neg_mul,inv_mul_cancel₀ hfy.ne']

end WhiteNoise
