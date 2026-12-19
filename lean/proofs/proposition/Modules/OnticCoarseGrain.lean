import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace WhiteNoise

variable {A B V Λ : Type*} [Fintype V]

theorem coarse_grain
    (μ : A → Λ → ℝ) (ξ : Λ → B → ℝ) (v : V → B → ℝ)
    (weight : Λ → V → ℝ) (table : A → B → ℝ)
    (hμ : ∀ a l, 0 ≤ μ a l) (hs : ∀ a, HasSum (μ a) 1)
    (hw : ∀ l i, 0 ≤ weight l i) (hws : ∀ l, ∑ i, weight l i = 1)
    (hv : ∀ l b, ξ l b = ∑ i, weight l i * v i b)
    (ht : ∀ a b, HasSum (fun l => ξ l b * μ a l) (table a b)) :
    ∃ mass : A → V → ℝ,
      (∀ a i, 0 ≤ mass a i) ∧
      (∀ a, ∑ i, mass a i = 1) ∧
      (∀ a b, table a b = ∑ i, v i b * mass a i) ∧
      (∀ (s : Finset A) (coeff : A → ℝ),
        (∀ l, ∑ a ∈ s, coeff a * μ a l = 0) →
        ∀ i, ∑ a ∈ s, coeff a * mass a i = 0) := by
  classical
  let mass (a : A) (i : V) := ∑' l, weight l i * μ a l
  have hw1 (l : Λ) (i : V) : weight l i ≤ 1 := by
    rw [← hws l]
    exact Finset.single_le_sum (fun j _ => hw l j) (Finset.mem_univ i)
  have hm (a : A) (i : V) : Summable (fun l => weight l i * μ a l) :=
    Summable.of_nonneg_of_le
      (fun l => mul_nonneg (hw l i) (hμ a l))
      (fun l => by simpa using mul_le_mul_of_nonneg_right (hw1 l i) (hμ a l))
      (hs a).summable
  refine ⟨mass, ?_, ?_, ?_, ?_⟩
  · intro a i
    exact tsum_nonneg (fun l => mul_nonneg (hw l i) (hμ a l))
  · intro a
    change (∑ i, ∑' l, weight l i * μ a l) = 1
    rw [← Summable.tsum_finsetSum (fun i _ => hm a i)]
    simpa only [← Finset.sum_mul, hws, one_mul] using (hs a).tsum_eq
  · intro a b
    change table a b = ∑ i, v i b * (∑' l, weight l i * μ a l)
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun i _ => (hm a i).mul_left (v i b)),
      ← (ht a b).tsum_eq]
    congr 1
    funext l
    rw [hv l b, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro s coeff hz i
    change (∑ a ∈ s, coeff a * (∑' l, weight l i * μ a l)) = 0
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun a _ => (hm a i).mul_left (coeff a))]
    have hz' (l : Λ) : (∑ a ∈ s, coeff a * (weight l i * μ a l)) = 0 := by
      calc
        _ = weight l i * (∑ a ∈ s, coeff a * μ a l) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          ring
        _ = 0 := by rw [hz l, mul_zero]
    simp [hz']

end WhiteNoise
