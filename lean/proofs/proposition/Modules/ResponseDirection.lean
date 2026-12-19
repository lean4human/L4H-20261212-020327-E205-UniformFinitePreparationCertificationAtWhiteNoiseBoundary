import EffectSpace

open Set
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace WhiteNoise

variable {ι : Type*} [Fintype ι]

theorem direction_weights (L : Submodule ℝ (ι→ℝ)) (q v : ι→ℝ)
    (hq : q ∈ responseSet L) (hv : v ∈ L) (hvsum : ∑ b, v b = 0)
    (hvzero : ∀ b, q b = 0 → v b=0) :
    ∃ w : ↥(vertices L) → ℝ, (∑ i,w i)=0 ∧ (∑ i, w i • i.val)=v := by
  obtain ⟨ε,hε,hplus,_⟩ := small_perturb q v hq.2.1 hvzero
  have hp : q+ε • v ∈ responseSet L := by
    refine ⟨L.add_mem hq.1 (L.smul_mem _ hv),hplus,?_⟩
    simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,hq.2.2,hvsum]
  obtain ⟨w,_,hws,hw⟩ := vertex_weights L (q+ε • v) hp
  obtain ⟨u,_,hus,hu⟩ := vertex_weights L q hq
  refine ⟨fun i => ε⁻¹*(w i-u i),?_,?_⟩
  · rw [← Finset.mul_sum,Finset.sum_sub_distrib,hws,hus,sub_self,mul_zero]
  · simp_rw [mul_smul,sub_smul]
    rw [← Finset.smul_sum,Finset.sum_sub_distrib,hw,hu,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hε.ne',one_smul]

variable {d : ℕ}

theorem effect_direction_zero (M : ι → Herm d) (hd : 0 < d)
    (hM : ∀ b, (M b).val.PosSemidef) (v : ι→ℝ) (hv : v ∈ responseSpace M)
    (b : ι) (hb : qweight M b=0) : v b=0 := by
  classical
  have he := qweight_zero_effect M hd hM b hb
  have hβ : (∑ j, ((Pi.single b (1:ℝ) : ι→ℝ) j) • M j) = 0 := by
    simp [Pi.single_apply,he]
  have h := hv (Pi.single b 1 : ι→ℝ) hβ
  simpa [Pi.single_apply] using h

end WhiteNoise
