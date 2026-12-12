import Mathlib

open scoped BigOperators ComplexOrder MatrixOrder

def wishpool_target_prop : Prop :=
  ∀ d m : ℕ, 0 < d → 0 < m →
    let Operator := Matrix (Fin d) (Fin d) ℂ
    let isDensity : Operator → Prop := fun ρ =>
      Matrix.PosSemidef ρ ∧ Matrix.trace ρ = 1
    let born : Operator → Operator → ℝ := fun ρ E =>
      (Matrix.trace (ρ * E)).re
    let noncontextualTable := fun (ι : Type) (ρ : ι → Operator)
        (E : Fin m → Operator) (p : ι → Fin m → ℝ) =>
      ∃ (Λ : Type) (μ : ι → Λ → ℝ) (ξ : Λ → Fin m → ℝ),
        (∀ a l, 0 ≤ μ a l) ∧
        (∀ a, HasSum (μ a) 1) ∧
        (∀ l, (∀ b, 0 ≤ ξ l b) ∧ (∑ b, ξ l b) = 1 ∧
          ∀ β : Fin m → ℝ,
            (∑ b, (β b : ℂ) • E b) = 0 → (∑ b, β b * ξ l b) = 0) ∧
        (∀ l (s : Finset ι) (α : ι → ℝ),
          (∑ a ∈ s, (α a : ℂ) • ρ a) = 0 → (∑ a ∈ s, α a * μ a l) = 0) ∧
        ∀ a b, HasSum (fun l => ξ l b * μ a l) (p a b)
    let isClassical : (Fin m → Operator) → Prop := fun E =>
      noncontextualTable {ρ : Operator // isDensity ρ}
        (fun ρ => ρ.val) E (fun ρ b => born ρ.val (E b))
    ∀ M : Fin m → Operator,
      (∀ b, Matrix.PosSemidef (M b)) → (∑ b, M b) = 1 → ¬ isClassical M →
      ∃ (n : ℕ) (ρ : Fin n → Operator) (w : Fin n → Fin m → ℝ) (c : ℝ),
        (∀ a, isDensity (ρ a)) ∧
        ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
          let noisy : Fin m → Operator := fun b =>
            (η : ℂ) • M b +
              ((1 - (η : ℂ)) * (Matrix.trace (M b) / (d : ℂ))) • (1 : Operator)
          (∀ p : Fin n → Fin m → ℝ, noncontextualTable (Fin n) ρ noisy p →
            (∑ a, ∑ b, w a b * p a b) ≤ c) ∧
          (¬ isClassical noisy → c < ∑ a, ∑ b, w a b * born (ρ a) (noisy b))
