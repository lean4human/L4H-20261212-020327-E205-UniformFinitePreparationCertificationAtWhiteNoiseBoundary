import ClassicalBridge

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace WhiteNoise

variable {d m : ℕ}

theorem zero_noise_classical (M : Fin m→Herm d) (hd : 0<d)
    (hM : ∀ b,(M b).val.PosSemidef) (hMsum : ∑ b,M b=identH d) :
    classicalMat (fun b => (noiseH M 0 b).val) := by
  have hq := qweight_response M hd hM hMsum
  have hq' : qweight M ∈ responseSet (responseSpace (noiseH M 0)) := by
    refine ⟨?_,hq.2⟩
    intro β he
    have h := congrArg (traceH (d := d)) he
    simp only [map_sum,map_smul,smul_eq_mul,trace_noise M 0 hd,map_zero] at h
    unfold qweight
    simp_rw [div_eq_mul_inv,← mul_assoc,← Finset.sum_mul]
    rw [h,zero_mul]
  apply classical_decomp (noiseH M 0) (V := Unit) (fun _ => qweight M) (fun _ => hq')
    (fun _ => identH d)
  · intro _
    exact Matrix.PosSemidef.one
  · simp
  · intro b
    simp [noiseH]

theorem born_witness_sum (M E : Fin m→Herm d) (Z : Herm d) (H : Fin m→Herm d)
    (w : PrepIndex M → Fin m → ℝ) (hw : ∀ b, (∑ a,w a b • prep M Z H a)=H b) :
    (∑ a, ∑ b,w a b * bornVal (prep M Z H a).val (E b).val) =
        ∑ b, tracePair (H b) (E b) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [tracePair_symm,← hw b]
  change _ = traceDual (E b) (∑ a,w a b • prep M Z H a)
  simp only [map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  exact congrArg (fun z : ℝ => w a b*z) (tracePair_symm _ _)

theorem uniform_witness (M : Fin m→Herm d) (hd : 0<d)
    (hM : ∀ b,(M b).val.PosSemidef) (hMsum : ∑ b,M b=identH d)
    (hbad : ¬ classicalMat (fun b => (M b).val)) :
    ∃ (ρ : PrepIndex M → Herm d) (w : PrepIndex M → Fin m → ℝ) (c : ℝ),
      (∀ a,density (ρ a)) ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        (∀ p, tableModel (fun a => (ρ a).val) (fun b => (noiseH M t b).val) p →
          (∑ a,∑ b,w a b*p a b) ≤ c) ∧
        (¬ classicalMat (fun b => (noiseH M t b).val) →
          c < ∑ a,∑ b,w a b*bornVal (ρ a).val (noiseH M t b).val) := by
  obtain ⟨η,hη,_,hfeas,L,hcone,hLx,hLy⟩ := threshold_witness M hd hM hMsum (fun hm => by
    apply hbad
    have h := feasible_noise_classical M 1 (by norm_num) hd (by
      have he : noiseH M 1 = M := by funext b; simp [noiseH]
      rwa [he])
    have he : noiseH M 1 = M := by funext b; simp [noiseH]
    rwa [he] at h)
  obtain ⟨Z,H,hL⟩ := trace_functional_decomp L
  obtain ⟨w,hw⟩ := prep_representation M Z H
  have hK := residual_psd M Z H L hL hcone
  refine ⟨prep M Z H,w,tracePair Z (identH d),prep_density M Z H,?_⟩
  intro t ht0 _
  constructor
  · intro p hp
    obtain ⟨B,hB,hpos,he⟩ := model_represented M (noiseH M t) (prep M Z H)
      (prep_density M Z H) (prep_span M Z H) (fun β h => noise_identity M t β hd h) p hp
    exact finite_prep_table_bound M Z H w hw hK B hB hpos p he
  · intro htbad
    have ht : η<t := by
      by_contra! ht
      apply htbad
      by_cases hz : t=0
      · subst t
        exact zero_noise_classical M hd hM hMsum
      · exact feasible_noise_classical M t hz hd (hfeas t ht0 ht)
    rw [born_witness_sum M _ Z H w hw]
    have hray : (identH d,noiseH M t) = (identH d,noiseBase M)+t • (0,noiseDir M) := by
      rw [noiseH_affine]
      simp
    have he : L (identH d,noiseH M t) = η-t := by
      rw [hray,map_add,map_smul,smul_eq_mul,hLx,hLy]
      ring
    rw [hL] at he
    linarith

end WhiteNoise
