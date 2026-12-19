import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

open Set

namespace WhiteNoise

variable {ι : Type*} [Fintype ι]

def responseSet (L : Submodule ℝ (ι → ℝ)) : Set (ι → ℝ) :=
  {x | x ∈ L ∧ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

theorem response_convex (L : Submodule ℝ (ι → ℝ)) : Convex ℝ (responseSet L) := by
  intro x hx y hy a b ha hb hab
  refine ⟨L.add_mem (L.smul_mem a hx.1) (L.smul_mem b hy.1),?_,?_⟩
  · intro i
    exact add_nonneg (mul_nonneg ha (hx.2.1 i)) (mul_nonneg hb (hy.2.1 i))
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,
      hx.2.2,hy.2.2,mul_one]
    exact hab

theorem response_closed (L : Submodule ℝ (ι → ℝ)) : IsClosed (responseSet L) := by
  have h : responseSet L = (L : Set (ι→ℝ)) ∩ (⋂ i, {x | 0 ≤ x i}) ∩
      {x | ∑ i, x i = 1} := by
    ext x
    simp [responseSet,and_assoc]
  rw [h]
  exact (L.closed_of_finiteDimensional.inter (isClosed_iInter fun i =>
    isClosed_le continuous_const (continuous_apply i))).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

theorem response_compact (L : Submodule ℝ (ι → ℝ)) : IsCompact (responseSet L) := by
  apply isCompact_Icc.of_isClosed_subset (response_closed L)
  intro x hx
  refine ⟨hx.2.1,?_⟩
  intro i
  have h := Finset.single_le_sum (fun j _ => hx.2.1 j) (Finset.mem_univ i)
  rw [hx.2.2] at h
  exact h

theorem small_perturb (x v : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hv : ∀ i, x i = 0 → v i = 0) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ i, 0 ≤ x i + ε*v i) ∧ (∀ i, 0 ≤ x i-ε*v i) := by
  classical
  let U : Set ℝ := ⋂ i : {i // x i ≠ 0},
    {t | 0 < x i.val + t*v i.val} ∩ {t | 0 < x i.val-t*v i.val}
  have hopen : IsOpen U := isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt continuous_const (by fun_prop))
  have h0 : 0 ∈ U := by
    rw [Set.mem_iInter]
    intro i
    have hpos := lt_of_le_of_ne (hx i.val) i.prop.symm
    simpa using And.intro hpos hpos
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  refine ⟨δ/2, by positivity,?_,?_⟩
  · intro i
    by_cases hi : x i = 0
    · simp [hi,hv i hi]
    · have hd : δ/2 ∈ Metric.ball (0:ℝ) δ := by
        rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
        linarith
      have h := Set.mem_iInter.mp (hball hd) ⟨i,hi⟩
      exact h.1.le
  · intro i
    by_cases hi : x i = 0
    · simp [hi,hv i hi]
    · have hd : δ/2 ∈ Metric.ball (0:ℝ) δ := by
        rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
        linarith
      have h := Set.mem_iInter.mp (hball hd) ⟨i,hi⟩
      exact h.2.le

theorem extreme_unique_support (L : Submodule ℝ (ι → ℝ))
    (x y : ι → ℝ)
    (hx : x ∈ (responseSet L).extremePoints ℝ)
    (hy : y ∈ responseSet L)
    (hs : ∀ i, x i = 0 → y i = 0) : x = y := by
  have hx' := extremePoints_subset hx
  obtain ⟨ε,hε,hplus,hminus⟩ := small_perturb x (y-x) hx'.2.1 (by
    intro i hi
    simp [hi,hs i hi])
  let v := ε • (y-x)
  have hv : v ∈ L := L.smul_mem _ (L.sub_mem hy.1 hx'.1)
  have hsum : ∑ i, v i = 0 := by
    simp [v,Pi.smul_apply,smul_eq_mul, ← Finset.mul_sum,Finset.sum_sub_distrib,hx'.2.2,hy.2.2]
  have h1 : x+v ∈ responseSet L := by
    exact ⟨L.add_mem hx'.1 hv,hplus,by simpa [Finset.sum_add_distrib,hsum] using hx'.2.2⟩
  have h2 : x-v ∈ responseSet L := by
    exact ⟨L.sub_mem hx'.1 hv,hminus,by simpa [Finset.sum_sub_distrib,hsum] using hx'.2.2⟩
  have he := hx.2 h2 h1 (mem_openSegment_sub_add (𝕜 := ℝ) (x := x) (y := v))
  have hv0 : v = 0 := by
    exact sub_eq_self.mp he
  have hyx : y-x=0 := by
    exact (smul_eq_zero.mp hv0).resolve_left hε.ne'
  exact (sub_eq_zero.mp hyx).symm

theorem response_extreme_finite (L : Submodule ℝ (ι → ℝ)) :
    ((responseSet L).extremePoints ℝ).Finite := by
  classical
  let e : (responseSet L).extremePoints ℝ → Finset ι :=
    fun x => Finset.univ.filter fun i => x.val i ≠ 0
  have hinj : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    apply extreme_unique_support L _ _ x.prop (extremePoints_subset y.prop)
    intro i hi
    have hn : i ∉ e x := by simp [e,hi]
    rw [h] at hn
    simpa [e] using hn
  have : Finite ((responseSet L).extremePoints ℝ) := Finite.of_injective e hinj
  exact Set.toFinite _

theorem response_convexHull (L : Submodule ℝ (ι → ℝ)) :
    convexHull ℝ ((responseSet L).extremePoints ℝ) = responseSet L := by
  have hc := closure_convexHull_extremePoints (response_compact L) (response_convex L)
  rwa [((response_extreme_finite L).isClosed_convexHull (𝕜 := ℝ)).closure_eq] at hc

end WhiteNoise
