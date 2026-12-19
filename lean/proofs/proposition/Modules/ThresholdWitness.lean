import FeasibleSlice

open Matrix Set
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace WhiteNoise

variable {d : ℕ} {ι : Type*} [Fintype ι]

noncomputable def mixedEffects (M : ι → Herm d) (A : ↥(vertices (responseSpace M)) → Herm d) :
    ι → Herm d := (responseMap M A).2

noncomputable def noiseBase (M : ι → Herm d) : ι → Herm d := noiseH M 0

noncomputable def noiseDir (M : ι → Herm d) : ι → Herm d := M-noiseBase M

omit [Fintype ι] in
theorem noiseH_affine (M : ι → Herm d) (t : ℝ) :
    noiseH M t = noiseBase M+t • noiseDir M := by
  funext b
  simp only [noiseH,noiseBase,noiseDir,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,zero_smul,sub_zero,one_mul,zero_add,smul_sub,smul_smul]
  rw [sub_mul,one_mul]
  have he := sub_smul (qweight M b) (t*qweight M b) (identH d)
  rw [he]
  abel

theorem zero_lift (M : ι → Herm d) (hd : 0 < d)
    (hM : ∀ b, (M b).val.PosSemidef) (hMsum : ∑ b,M b=identH d) :
    ∃ A : ↥(vertices (responseSpace M)) → Herm d, A ∈ interior (tuplePSD M) ∧
      responseMap M A = (identH d,noiseBase M) := by
  have hq := qweight_response M hd hM hMsum
  obtain ⟨w,hw,hs,he⟩ := positive_vertex_weights (responseSpace M) (qweight M) hq
    (fun x hx => qweight_forced_zero M hd hM x hx)
  refine ⟨fun i => w i • identH d,scalar_tuple_interior M w hw,?_⟩
  rw [responseMap_apply]
  apply Prod.ext
  · change (∑ i,w i • identH d)=identH d
    rw [← Finset.sum_smul,hs,one_smul]
  · funext b
    have h := congrArg (fun u : ι→ℝ => u b) he
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
    change (∑ i, i.val b • (w i • identH d)) = noiseBase M b
    simp_rw [smul_smul,mul_comm, ← Finset.sum_smul]
    rw [h]
    simp [noiseBase,noiseH]

theorem noise_dir_range (M : ι → Herm d) (hd : 0 < d)
    (hM : ∀ b, (M b).val.PosSemidef) (hMsum : ∑ b,M b=identH d) :
    (0,noiseDir M) ∈ LinearMap.range (responseMap M) := by
  apply response_direction_lift M _ hd hM hMsum
  · simp [noiseDir,Finset.sum_sub_distrib,hMsum,noiseBase,sum_noise M 0 hd hM hMsum]
  · intro β hβ
    simp [noiseDir,noiseBase,smul_sub,Finset.sum_sub_distrib,hβ,noise_identity M 0 β hd hβ]

theorem threshold_witness (M : ι → Herm d) (hd : 0 < d)
    (hM : ∀ b, (M b).val.PosSemidef) (hMsum : ∑ b,M b=identH d)
    (hbad : M ∉ mixedEffects M '' normalizedPSD M) :
    ∃ η : ℝ, 0 ≤ η ∧ η < 1 ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ η → noiseH M t ∈ mixedEffects M '' normalizedPSD M) ∧
      ∃ L : (Herm d × (ι→Herm d)) →L[ℝ] ℝ,
        (∀ A ∈ tuplePSD M, 0 ≤ L (responseMap M A)) ∧
        L (identH d,noiseBase M)=η ∧ L (0,noiseDir M) = -1 := by
  obtain ⟨A0,hA0,he0⟩ := zero_lift M hd hM hMsum
  let S := mixedEffects M '' normalizedPSD M
  have hSc : IsCompact S := (normalizedPSD_compact M).image
    (continuous_snd.comp (responseMap M).toContinuousLinearMap.continuous)
  have hSv : Convex ℝ S := by
    have hnorm : Convex ℝ (normalizedPSD M) := by
      intro A hA B hB a b ha hb hab
      refine ⟨tuplePSD_convex M hA.1 hB.1 ha hb hab,?_⟩
      simp only [Pi.add_apply,Pi.smul_apply,Finset.sum_add_distrib,← Finset.smul_sum]
      rw [hA.2,hB.2,← add_smul,hab,one_smul]
    exact hnorm.linear_image ((LinearMap.snd ℝ (Herm d) (ι→Herm d)).comp (responseMap M))
  have hdir : noiseDir M ≠ 0 := by
    intro hz
    have he : M = noiseBase M := sub_eq_zero.mp hz
    apply hbad
    refine ⟨A0,⟨interior_subset hA0,congrArg Prod.fst he0⟩,?_⟩
    exact (congrArg Prod.snd he0).trans he.symm
  let T : Set ℝ := (fun t => noiseH M t) ⁻¹' S
  have hTc : IsCompact T := by
    have he : (fun t : ℝ => noiseH M t) = fun t => noiseBase M + t • noiseDir M :=
      funext (noiseH_affine M)
    unfold T
    rw [he]
    have hl := isClosedEmbedding_smul_left (𝕜 := ℝ) hdir
    exact ((Homeomorph.addLeft (noiseBase M)).isClosedEmbedding.comp hl).isCompact_preimage hSc
  have hT0 : (0:ℝ) ∈ T := by
    exact ⟨A0,⟨interior_subset hA0,congrArg Prod.fst he0⟩,congrArg Prod.snd he0⟩
  obtain ⟨η,hη,hmax⟩ := hTc.exists_isMaxOn ⟨0,hT0⟩ continuousOn_id
  have hη0 : 0 ≤ η := hmax hT0
  have hseg (t : ℝ) (ht0 : 0 ≤ t) (htη : t ≤ η) : t ∈ T := by
    by_cases hz : η = 0
    · have : t = 0 := by linarith
      simpa [this] using hT0
    · have hp : 0 < η := lt_of_le_of_ne hη0 (Ne.symm hz)
      have htη' : t/η ≤ 1 := (div_le_iff₀ hp).mpr (by simpa using htη)
      have hi := hSv hT0 hη (sub_nonneg.mpr htη') (div_nonneg ht0 hp.le)
        (show 1-t/η+t/η=1 by ring)
      have he : (1-t/η) • noiseH M 0 + (t/η) • noiseH M η = noiseH M t := by
        rw [show noiseH M 0 = noiseBase M from rfl,noiseH_affine M η,noiseH_affine M t]
        rw [smul_add,← add_assoc,← add_smul,show 1-t/η+t/η=1 by ring,one_smul,smul_smul,
          div_mul_cancel₀ _ hp.ne']
      change noiseH M t ∈ S
      rwa [he] at hi
  have hη1 : η < 1 := by
    by_contra! hh
    have h1 : (1:ℝ) ∈ T := hseg 1 (by norm_num) hh
    apply hbad
    change noiseH M 1 ∈ S at h1
    have h1eq : noiseH M 1 = M := by funext b; simp [noiseH]
    rwa [h1eq] at h1
  refine ⟨η,hη0,hη1,hseg,?_⟩
  have hray (t : ℝ) : responseMap M A0+t • (0,noiseDir M) = (identH d,noiseH M t) := by
    rw [he0,noiseH_affine]
    simp
  have hmem (t : ℝ) : (identH d,noiseH M t) ∈ responseMap M '' tuplePSD M ↔ t ∈ T := by
    constructor
    · rintro ⟨A,hA,he⟩
      exact ⟨A,⟨hA,congrArg Prod.fst he⟩,congrArg Prod.snd he⟩
    · rintro ⟨A,hA,he⟩
      exact ⟨A,hA.1,Prod.ext hA.2 he⟩
  obtain ⟨L,hL,hLx,hLd⟩ := linear_image_boundary_witness (responseMap M) (tuplePSD M)
    (tuplePSD_convex M) (tuplePSD_zero M) (fun A hA r hr => tuplePSD_smul M hA r hr)
    A0 (0,noiseDir M) η hη0 hA0 (noise_dir_range M hd hM hMsum)
    (hray η ▸ (hmem η).mpr hη) (fun t ht hm => by
      rw [hray] at hm
      exact (not_le_of_gt ht) (hmax ((hmem t).mp hm)))
  exact ⟨L,hL,he0 ▸ hLx,hLd⟩

end WhiteNoise
