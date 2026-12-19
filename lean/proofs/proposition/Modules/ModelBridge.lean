import PrepExtension
import OnticCoarseGrain

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace WhiteNoise

variable {d m : ℕ} {P : Type}

def tableModel (ρ : P → Mat d) (E : Fin m → Mat d) (p : P → Fin m → ℝ) : Prop :=
  ∃ (Λ : Type) (μ : P → Λ → ℝ) (ξ : Λ → Fin m → ℝ),
    (∀ a l, 0 ≤ μ a l) ∧ (∀ a, HasSum (μ a) 1) ∧
    (∀ l, (∀ b, 0 ≤ ξ l b) ∧ (∑ b, ξ l b) = 1 ∧
      ∀ β : Fin m → ℝ,
        (∑ b, (β b : ℂ) • E b) = 0 → (∑ b, β b * ξ l b) = 0) ∧
    (∀ l (s : Finset P) (α : P → ℝ),
      (∑ a ∈ s, (α a : ℂ) • ρ a) = 0 → (∑ a ∈ s, α a * μ a l) = 0) ∧
    ∀ a b, HasSum (fun l => ξ l b * μ a l) (p a b)

def bornVal (ρ E : Mat d) : ℝ := (ρ*E).trace.re

def classicalMat (E : Fin m → Mat d) : Prop :=
  tableModel (fun ρ : {ρ : Mat d // ρ.PosSemidef ∧ ρ.trace=1} => ρ.val) E
    (fun ρ b => bornVal ρ.val (E b))

theorem sum_val_smul {I : Type*} (s : Finset I) (x : I→Herm d) (a : I→ℝ) :
    (↑(∑ i ∈ s,a i • x i) : Mat d) = ∑ i ∈ s,(a i : ℂ) • (x i).val := by
  simp only [Submodule.coe_sum,Submodule.coe_smul,RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

theorem effect_value (E : Fin m→Herm d) (β : Fin m→ℝ) :
    (∑ b,β b • E b)=0 ↔ (∑ b,(β b : ℂ) • (E b).val)=0 := by
  rw [← sum_val_smul Finset.univ]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem model_represented (M E : Fin m→Herm d) (ρ : P→Herm d)
    (hρ : ∀ a, density (ρ a)) (hspan : Submodule.span ℝ (Set.range ρ)=⊤)
    (hident : ∀ β : Fin m→ℝ, (∑ b,β b • M b)=0 → (∑ b,β b • E b)=0)
    (p : P → Fin m → ℝ)
    (hm : tableModel (fun a => (ρ a).val) (fun b => (E b).val) p) :
    ∃ B : ↥(vertices (responseSpace M))→Herm d, (∑ i,B i)=identH d ∧
      (∀ i a, 0 ≤ tracePair (B i) (ρ a)) ∧
      ∀ a b, p a b = ∑ i, i.val b * tracePair (B i) (ρ a) := by
  classical
  obtain ⟨Λ,μ,ξ,hμ,hs,hξ,hdep,ht⟩ := hm
  have hx (l : Λ) : ξ l ∈ responseSet (responseSpace M) :=
    ⟨fun β hβ => (hξ l).2.2 β ((effect_value E β).mp (hident β hβ)),(hξ l).1,(hξ l).2.1⟩
  choose w hw hws hξw using fun l => vertex_weights (responseSpace M) (ξ l) (hx l)
  have hrow (l : Λ) (b : Fin m) : ξ l b = ∑ i, w l i * i.val b := by
    have he := congrArg (fun g : Fin m→ℝ => g b) (hξw l)
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using he.symm
  obtain ⟨mass,hn,hmass,hp,hdep'⟩ := coarse_grain μ ξ (fun i : ↥(vertices (responseSpace M)) => i.val)
    w p hμ hs hw hws hrow ht
  have hdp (i : ↥(vertices (responseSpace M))) (s : Finset P) (α : P→ℝ)
      (h : (∑ j ∈ s, α j • ρ j)=0) : ∑ j ∈ s, α j*mass j i=0 := by
    apply hdep' s α _ i
    intro l
    apply hdep l s α
    rw [← sum_val_smul s ρ α,h]
    rfl
  obtain ⟨B,hB,hpair⟩ := represent_family_normalized ρ hρ mass hmass hspan hdp
  exact ⟨B,hB,fun i a => hpair i a ▸ hn a i,fun a b => by simpa only [hpair] using hp a b⟩

end WhiteNoise
