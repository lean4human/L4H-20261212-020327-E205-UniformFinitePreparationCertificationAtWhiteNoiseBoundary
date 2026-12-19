import ThresholdWitness

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace WhiteNoise

variable {d : ℕ} {ι : Type*} [Fintype ι]

theorem trace_functional_decomp (L : (Herm d × (ι→Herm d)) →L[ℝ] ℝ) :
    ∃ Z : Herm d, ∃ H : ι → Herm d, ∀ A B,
      L (A,B) = tracePair Z A - ∑ b, tracePair (H b) (B b) := by
  classical
  obtain ⟨Z,hZ⟩ := traceDual_surj d
    (L.toLinearMap.comp (LinearMap.inl ℝ (Herm d) (ι→Herm d)))
  have hH (b : ι) : ∃ H : Herm d, traceDualMap d H =
      -(L.toLinearMap.comp ((LinearMap.inr ℝ (Herm d) (ι→Herm d)).comp
        (LinearMap.single ℝ (fun _ : ι => Herm d) b))) :=
    traceDual_surj d _
  choose H hH using hH
  refine ⟨Z,H,?_⟩
  intro A B
  have hZA : tracePair Z A = L (A,0) :=
    LinearMap.congr_fun hZ A
  have hHB (b : ι) : tracePair (H b) (B b) = -L (0,Pi.single b (B b)) :=
    LinearMap.congr_fun (hH b) (B b)
  have hB : (∑ b, ((0 : Herm d),Pi.single b (B b))) = (0,B) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · simp only [Prod.snd_sum]
      funext j
      rw [Finset.sum_apply]
      simp [Pi.single_apply]
  have hsum : L (0,B) = ∑ b, L (0,Pi.single b (B b)) := by
    rw [← map_sum,hB]
  calc
    _ = L ((A,0)+(0,B)) := by simp
    _ = _ := by simp only [map_add,hZA,hHB,Finset.sum_neg_distrib,sub_neg_eq_add,hsum]

noncomputable def residual (M : ι→Herm d) (Z : Herm d) (H : ι→Herm d)
    (i : ↥(vertices (responseSpace M))) : Herm d :=
  Z-∑ b,i.val b • H b

theorem residual_psd (M : ι→Herm d) (Z : Herm d) (H : ι→Herm d)
    (L : (Herm d × (ι→Herm d)) →L[ℝ] ℝ)
    (hL : ∀ A B, L (A,B) = tracePair Z A - ∑ b, tracePair (H b) (B b))
    (hcone : ∀ A ∈ tuplePSD M, 0 ≤ L (responseMap M A))
    (i : ↥(vertices (responseSpace M))) : (residual M Z H i).val.PosSemidef := by
  classical
  apply psd_of_pair_nonneg
  intro ρ hρ
  let A : ↥(vertices (responseSpace M)) → Herm d := Pi.single i ρ
  have hA : A ∈ tuplePSD M := by
    intro j
    by_cases h : j=i
    · subst j
      simpa [A,psdSet] using hρ.1
    · simpa [A,Pi.single_apply,h] using psdSet_zero d
  have he : responseMap M A = (ρ,fun b => i.val b • ρ) := by
    rw [responseMap_apply]
    apply Prod.ext
    · simp [A,Pi.single_apply]
    · funext b
      simp [A,Pi.single_apply,smul_ite]
  have h := hcone A hA
  rw [he,hL] at h
  have htrace : tracePair (residual M Z H i) ρ =
    tracePair Z ρ - ∑ b, i.val b * tracePair (H b) ρ := by
    rw [show tracePair (residual M Z H i) ρ = traceDual ρ (residual M Z H i) from tracePair_symm _ _]
    simp only [residual,map_sub,map_sum,map_smul,smul_eq_mul]
    simp only [show ∀ A : Herm d, traceDual ρ A = tracePair A ρ from fun A => tracePair_symm _ _]
  rw [htrace]
  change 0 ≤ tracePair Z ρ - ∑ b, traceDual (H b) (i.val b • ρ) at h
  simp only [map_smul,smul_eq_mul] at h
  exact h

end WhiteNoise
