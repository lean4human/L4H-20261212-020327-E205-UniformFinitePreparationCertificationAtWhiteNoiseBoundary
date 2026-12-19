import ConeWitness
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace

open Set

namespace WhiteNoise

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem linear_image_boundary_witness (T : E →ₗ[ℝ] F)
    (K : Set E) (hK : Convex ℝ K) (hzero : (0:E) ∈ K)
    (hsmul : ∀ a ∈ K, ∀ t : ℝ, 0 ≤ t → t • a ∈ K)
    (x : E) (y : F) (η : ℝ) (hη : 0 ≤ η)
    (hx : x ∈ interior K) (hy : y ∈ LinearMap.range T)
    (hb : T x+η • y ∈ T '' K)
    (hmax : ∀ t : ℝ, η < t → T x+t • y ∉ T '' K) :
    ∃ L : F →L[ℝ] ℝ, (∀ a ∈ K, 0 ≤ L (T a)) ∧ L (T x) = η ∧ L y = -1 := by
  let R := LinearMap.range T
  let T' : E →ₗ[ℝ] R := T.rangeRestrict
  let C : Set R := T' '' K
  let x' : R := T' x
  let y' : R := ⟨y,hy⟩
  have hC : Convex ℝ C := hK.linear_image T'
  have h0 : (0:R) ∈ C := ⟨0,hzero,map_zero T'⟩
  have hs : ∀ a ∈ C, ∀ t : ℝ, 0 ≤ t → t • a ∈ C := by
    rintro _ ⟨a,ha,rfl⟩ t ht
    exact ⟨t • a,hsmul a ha t ht,map_smul T' t a⟩
  have hsurr : Function.Surjective T' := LinearMap.range_eq_top.mp T.range_rangeRestrict
  have hopen : IsOpenMap T' := T'.isOpenMap_of_finiteDimensional hsurr
  have hxi : x' ∈ interior C :=
    interior_maximal (image_mono interior_subset) (hopen _ isOpen_interior) ⟨x,hx,rfl⟩
  have hbi : x'+η • y' ∈ C := by
    obtain ⟨a,ha,he⟩ := hb
    exact ⟨a,ha,Subtype.ext he⟩
  have hnot : x'+η • y' ∉ interior C := by
    intro hi
    let ray : ℝ → R := fun t => x'+t • y'
    have hcont : Continuous ray := by fun_prop
    have hopen' : IsOpen (ray ⁻¹' interior C) := isOpen_interior.preimage hcont
    have hmem : η ∈ ray ⁻¹' interior C := hi
    obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hopen' η hmem
    have hplus : η+δ/2 ∈ Metric.ball η δ := by
      rw [Metric.mem_ball,Real.dist_eq,show η+δ/2-η=δ/2 by ring,abs_of_nonneg (by positivity)]
      linarith
    have hinside : ray (η+δ/2) ∈ C := interior_subset (hball hplus)
    obtain ⟨a,ha,he⟩ := hinside
    have hm : T x+(η+δ/2) • y ∈ T '' K := by
      refine ⟨a,ha,?_⟩
      exact congrArg Subtype.val he
    exact hmax (η+δ/2) (by linarith) hm
  obtain ⟨L,hL,hLx,hLy⟩ := cone_boundary_witness C hC h0 hs x' y' η hη hxi hbi hnot
  obtain ⟨M,hM⟩ := LinearMap.exists_extend L.toLinearMap
  refine ⟨M.toContinuousLinearMap,?_,?_,?_⟩
  · intro a ha
    have hh := LinearMap.congr_fun hM (T' a)
    change M (T a) = L (T' a) at hh
    simpa [hh] using hL (T' a) ⟨a,ha,rfl⟩
  · have hh := LinearMap.congr_fun hM x'
    change M (T x) = L x' at hh
    exact hh.trans hLx
  · have hh := LinearMap.congr_fun hM y'
    change M y = L y' at hh
    exact hh.trans hLy

end WhiteNoise
