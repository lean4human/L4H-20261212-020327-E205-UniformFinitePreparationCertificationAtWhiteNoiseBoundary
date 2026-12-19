import FinitePrep
import Mathlib.LinearAlgebra.Isomorphisms

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace WhiteNoise

variable {d : ℕ} {P : Type*}

theorem family_ext {ρ : P → Herm d} (hspan : Submodule.span ℝ (Set.range ρ) = ⊤)
    {A B : Herm d} (h : ∀ a, tracePair A (ρ a) = tracePair B (ρ a)) : A = B := by
  have hd : traceDual A = traceDual B := by
    apply LinearMap.ext_on hspan
    rintro _ ⟨a,rfl⟩
    exact h a
  by_contra hn
  have hp := tracePair_self_pos (A-B) (sub_ne_zero.mpr hn)
  have he : traceDual (A-B) = 0 := by
    change traceDualMap d (A-B) = 0
    rw [map_sub]
    change traceDual A-traceDual B=0
    rw [hd,sub_self]
  exact hp.ne' (LinearMap.congr_fun he (A-B))

theorem represent_family (ρ : P → Herm d) (μ : P → ℝ)
    (hspan : Submodule.span ℝ (Set.range ρ) = ⊤)
    (hdep : ∀ (s : Finset P) (a : P → ℝ), (∑ i ∈ s, a i • ρ i)=0 →
      ∑ i ∈ s, a i*μ i=0) :
    ∃ B : Herm d, ∀ a, tracePair B (ρ a) = μ a := by
  classical
  let f := Finsupp.linearCombination ℝ ρ
  let g := Finsupp.linearCombination ℝ μ
  have hf : Function.Surjective f := LinearMap.range_eq_top.mp
    ((Finsupp.range_linearCombination (v := ρ) ℝ).trans hspan)
  have hg : LinearMap.ker f ≤ LinearMap.ker g := by
    intro a ha
    have hf0 : f a=0 := ha
    change g a=0
    simp only [g,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul]
    exact hdep a.support a (by simpa [f,Finsupp.linearCombination_apply,Finsupp.sum] using hf0)
  let G := f.liftOfSurjective hf ⟨g,hg⟩
  obtain ⟨B,hB⟩ := traceDual_surj d G
  refine ⟨B,fun a => ?_⟩
  have h := LinearMap.equivOfSurjective_apply (f := f) hf hg (m := Finsupp.single a 1)
  have h' : G (ρ a)=μ a := by
    simpa [G,f,g,Finsupp.linearCombination_single] using h
  exact (LinearMap.congr_fun hB (ρ a)).trans h'

theorem density_trace_ident (ρ : Herm d) (hρ : density ρ) :
    tracePair (identH d) ρ = 1 := by
  rw [show tracePair (identH d) ρ = traceH ρ from rfl,traceH_eq,hρ.2]
  rfl

theorem represent_family_normalized {V : Type*} [Fintype V]
    (ρ : P → Herm d) (hρ : ∀ a, density (ρ a))
    (μ : P → V → ℝ) (hsum : ∀ a, ∑ i,μ a i=1)
    (hspan : Submodule.span ℝ (Set.range ρ) = ⊤)
    (hdep : ∀ i (s : Finset P) (a : P → ℝ), (∑ j ∈ s,a j • ρ j)=0 →
      ∑ j ∈ s,a j*μ j i=0) :
    ∃ B : V → Herm d, (∑ i,B i)=identH d ∧ ∀ i a,tracePair (B i) (ρ a)=μ a i := by
  classical
  choose B hB using fun i => represent_family ρ (fun a => μ a i) hspan (hdep i)
  refine ⟨B,?_ ,hB⟩
  apply family_ext hspan
  intro a
  rw [density_trace_ident _ (hρ a),tracePair_symm]
  change traceDual (ρ a) (∑ i,B i)=1
  rw [map_sum]
  simp only [show ∀ i, traceDual (ρ a) (B i)=μ a i from
    fun i => (tracePair_symm _ _).trans (hB i a),hsum a]

end WhiteNoise
