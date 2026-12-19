import ModelBridge

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace WhiteNoise

variable {d m : ℕ}

abbrev DensMat (d : ℕ) := {ρ : Mat d // ρ.PosSemidef ∧ ρ.trace=1}

def densHerm (ρ : DensMat d) : Herm d := ofHerm ρ.val ρ.prop.1.isHermitian

theorem densHerm_span (d : ℕ) : Submodule.span ℝ (Set.range (densHerm (d := d)))=⊤ := by
  rw [← density_span d]
  congr 1
  ext ρ
  exact ⟨fun ⟨a,ha⟩ => ha ▸ a.prop,fun h => ⟨⟨ρ.val,h⟩,Subtype.ext rfl⟩⟩

theorem tracePair_psd_nonneg (A B : Herm d) (hA : A.val.PosSemidef) (hB : B.val.PosSemidef) :
    0 ≤ tracePair A B := by
  change 0 ≤ traceDual A B
  rw [← eigenPrep_expansion B,map_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [map_smul,smul_eq_mul]
  apply mul_nonneg (hB.eigenvalues_nonneg i)
  let u := fun j => (hermitian B).eigenvectorUnitary j i
  change 0 ≤ (A.val * vecMulVec u (star u)).trace.re
  rw [Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm]
  exact (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg u)).1

theorem classical_decomp {V : Type} [Fintype V] (E : Fin m→Herm d) (v : V→Fin m→ℝ)
    (hv : ∀ i, v i ∈ responseSet (responseSpace E))
    (A : V→Herm d) (hA : ∀ i,(A i).val.PosSemidef)
    (hAs : ∑ i,A i=identH d) (hEq : ∀ b, ∑ i,v i b • A i=E b) :
    classicalMat (fun b => (E b).val) := by
  let μ : DensMat d → V → ℝ := fun ρ i => tracePair (A i) (densHerm ρ)
  refine ⟨V,μ,v,?_,?_,?_,?_,?_⟩
  · intro a i
    exact tracePair_psd_nonneg (A i) (densHerm a) (hA i) a.prop.1
  · intro a
    suffices he : (∑ i, μ a i) = 1 by rw [← he]; exact hasSum_fintype _
    change ∑ i,tracePair (A i) (densHerm a)=1
    simp_rw [tracePair_symm (A _) (densHerm a)]
    change (∑ i,traceDual (densHerm a) (A i))=1
    rw [← map_sum,hAs]
    exact (tracePair_symm _ _).trans (density_trace_ident _ a.prop)
  · intro i
    exact ⟨(hv i).2.1,(hv i).2.2,fun β h => (hv i).1 β ((effect_value E β).mpr h)⟩
  · intro i s α h
    have hh : (∑ a ∈ s,α a • densHerm a)=0 := by
      apply Subtype.ext
      rwa [sum_val_smul]
    have he := congrArg (traceDual (A i)) hh
    simp only [map_sum,map_smul,smul_eq_mul,map_zero] at he
    exact he
  · intro a b
    change HasSum (fun i => v i b * μ a i) (bornVal a.val (E b).val)
    suffices he : (∑ i, v i b * μ a i) = bornVal a.val (E b).val by
      rw [← he]
      exact hasSum_fintype _
    change (∑ i,v i b * tracePair (A i) (densHerm a)) = tracePair (densHerm a) (E b)
    rw [← hEq b]
    change _ = traceDual (densHerm a) (∑ i,v i b • A i)
    simp [map_sum,map_smul,smul_eq_mul,tracePair_symm,traceDual]

theorem classical_in_slice (M : Fin m→Herm d) (h : classicalMat (fun b => (M b).val)) :
    M ∈ mixedEffects M '' normalizedPSD M := by
  obtain ⟨A,hAs,hA,he⟩ := model_represented M M densHerm (fun a => a.prop)
    (densHerm_span d) (fun _ h => h) _ h
  have hs (i) : (A i).val.PosSemidef :=
    psd_of_pair_nonneg (A i) (fun ρ hρ => hA i ⟨ρ.val,hρ⟩)
  refine ⟨A,⟨hs,hAs⟩,?_⟩
  funext b
  apply family_ext (densHerm_span d)
  intro a
  have hh := he a b
  change tracePair (densHerm a) (M b) = _ at hh
  change tracePair (∑ i,i.val b • A i) (densHerm a) = _
  rw [tracePair_symm, tracePair_symm (M b) (densHerm a)]
  change traceDual (densHerm a) (∑ i,i.val b • A i) = _
  simp only [map_sum,map_smul,smul_eq_mul]
  rw [hh]
  apply Finset.sum_congr rfl
  intro i _
  rw [show traceDual (densHerm a) (A i)=tracePair (A i) (densHerm a) from tracePair_symm _ _]

theorem reverse_noise_identity (M : Fin m→Herm d) (η : ℝ) (hη : η ≠ 0)
    (hd : 0 < d) (β : Fin m→ℝ) (h : ∑ b,β b • noiseH M η b=0) :
    ∑ b,β b • M b=0 := by
  have hβ := congrArg (traceH (d := d)) h
  simp only [map_sum,map_smul,smul_eq_mul,trace_noise M η hd,map_zero] at hβ
  have hq : ∑ b,β b*qweight M b=0 := by
    unfold qweight
    simp_rw [div_eq_mul_inv,← mul_assoc,← Finset.sum_mul]
    rw [hβ,zero_mul]
  unfold noiseH at h
  simp_rw [smul_add,smul_smul,Finset.sum_add_distrib] at h
  have hs : (∑ b,(β b*( (1-η)*qweight M b)) • identH d)=0 := by
    rw [← Finset.sum_smul]
    have he : (∑ b,β b*((1-η)*qweight M b))=(1-η)*(∑ b,β b*qweight M b) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    rw [he,hq,mul_zero,zero_smul]
  rw [hs,add_zero] at h
  have hh : η • (∑ b,β b • M b)=0 := by
    rw [Finset.smul_sum]
    simpa only [smul_smul,mul_comm η] using h
  exact (smul_eq_zero.mp hh).resolve_left hη

theorem feasible_noise_classical (M : Fin m→Herm d) (η : ℝ) (hη : η ≠ 0)
    (hd : 0 < d) (h : noiseH M η ∈ mixedEffects M '' normalizedPSD M) :
    classicalMat (fun b => (noiseH M η b).val) := by
  obtain ⟨A,hA,he⟩ := h
  apply classical_decomp (noiseH M η)
    (fun i : ↥(vertices (responseSpace M)) => i.val) ?_ A hA.1 hA.2 ?_
  · intro i
    have hi := vertex_mem i
    exact ⟨fun β hβ => hi.1 β (reverse_noise_identity M η hη hd β hβ), hi.2⟩
  · intro b
    exact congrArg (fun E : Fin m→Herm d => E b) he

end WhiteNoise
