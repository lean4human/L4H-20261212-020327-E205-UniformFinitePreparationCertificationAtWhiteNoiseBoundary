import UniformWitness

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace WhiteNoise

variable {d m : ℕ}

theorem table_reindex {P Q : Type} (e : P ≃ Q)
    (ρ : Q → Mat d) (E : Fin m → Mat d) (p : P → Fin m → ℝ)
    (h : tableModel (fun a => ρ (e a)) E p) :
    tableModel ρ E (fun a b => p (e.symm a) b) := by
  classical
  obtain ⟨Λ,μ,ξ,hμ,hs,hξ,hdep,ht⟩ := h
  refine ⟨Λ,fun a => μ (e.symm a),ξ,fun a => hμ (e.symm a),fun a => hs (e.symm a),hξ,?_,fun a => ht (e.symm a)⟩
  intro l s α he
  have he' : (∑ a ∈ s.map e.symm.toEmbedding, ((α (e a) : ℝ) : ℂ) • ρ (e a))=0 := by
    simpa only [Finset.sum_map,Equiv.toEmbedding_apply,Equiv.apply_symm_apply] using he
  have h := hdep l (s.map e.symm.toEmbedding) (fun a => α (e a)) he'
  simpa only [Finset.sum_map,Equiv.toEmbedding_apply,Equiv.apply_symm_apply] using h

theorem noise_val (M : Fin m→Herm d) (hM : ∀ b,(M b).val.PosSemidef) (t : ℝ) (b : Fin m) :
    (noiseH M t b).val =
      (t : ℂ) • (M b).val +
        ((1-(t:ℂ))*((M b).val.trace/(d:ℂ))) • (1:Mat d) := by
  have him := (Complex.nonneg_iff.mp (hM b).trace_nonneg).2
  have htrace : ((traceH (M b) : ℝ) : ℂ) = (M b).val.trace := by
    apply Complex.ext
    · rw [Complex.ofReal_re,traceH_eq]
    · simpa using him
  change t • (M b).val + ((1-t)*qweight M b) • (1:Mat d) = _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.real_smul_eq_coe_smul (K := ℂ)]
  change (t:ℂ) • (M b).val + (((1-t)*qweight M b : ℝ) : ℂ) • (1:Mat d) = _
  push_cast
  unfold qweight
  push_cast
  rw [htrace]

theorem finite_index_witness
    (M : Fin m→Mat d) (hd : 0<d) (hM : ∀ b,(M b).PosSemidef)
    (hMsum : ∑ b,M b=1) (hbad : ¬ classicalMat M) :
    ∃ (n : ℕ) (ρ : Fin n → Mat d) (w : Fin n → Fin m → ℝ) (c : ℝ),
      (∀ a,(ρ a).PosSemidef ∧ (ρ a).trace=1) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        let noisy : Fin m → Mat d := fun b =>
          (t : ℂ) • M b + ((1-(t:ℂ))*(Matrix.trace (M b)/(d:ℂ))) • (1:Mat d)
        (∀ p, tableModel ρ noisy p → (∑ a,∑ b,w a b*p a b) ≤ c) ∧
        (¬ classicalMat noisy → c < ∑ a,∑ b,w a b*bornVal (ρ a) (noisy b)) := by
  classical
  let Mh : Fin m→Herm d := fun b => ofHerm (M b) (hM b).isHermitian
  have hMs : (∑ b,Mh b)=identH d := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact hMsum
  obtain ⟨ρ,w,c,hρ,hw⟩ := uniform_witness Mh hd hM hMs hbad
  let n := Fintype.card (PrepIndex Mh)
  let e : Fin n ≃ PrepIndex Mh := (Fintype.equivFin (PrepIndex Mh)).symm
  refine ⟨n,fun a => (ρ (e a)).val,fun a => w (e a),c,fun a => hρ (e a),?_⟩
  intro t ht0 ht1 noisy
  have he : (fun b => (noiseH Mh t b).val) = noisy := funext (noise_val Mh hM t)
  obtain ⟨hv,hviol⟩ := hw t ht0 ht1
  rw [he] at hv hviol
  constructor
  · intro p hp
    have h := hv (fun a b => p (e.symm a) b) (table_reindex e (fun a => (ρ a).val) noisy p hp)
    convert h using 1
    exact Fintype.sum_equiv e _ _ (by intro a; simp)
  · intro hb
    have h := hviol hb
    convert h using 1
    exact Fintype.sum_equiv e _ _ (by intro a; simp_rw [← he])

end WhiteNoise
