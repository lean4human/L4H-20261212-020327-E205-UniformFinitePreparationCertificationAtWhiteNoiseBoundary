import ResponsePolytope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Set

namespace WhiteNoise

variable {ι : Type*} [Fintype ι]

noncomputable def vertices (L : Submodule ℝ (ι → ℝ)) : Finset (ι → ℝ) :=
  (response_extreme_finite L).toFinset

theorem vertex_mem {L : Submodule ℝ (ι → ℝ)} (v : ↥(vertices L)) :
    v.val ∈ responseSet L := extremePoints_subset ((Set.Finite.mem_toFinset _).mp v.prop)

theorem vertex_weights (L : Submodule ℝ (ι → ℝ)) (x : ι → ℝ) (hx : x ∈ responseSet L) :
    ∃ w : ↥(vertices L) → ℝ, (∀ v, 0 ≤ w v) ∧ ∑ v, w v = 1 ∧
      (∑ v, w v • v.val) = x := by
  classical
  have h : x ∈ convexHull ℝ (vertices L : Set (ι → ℝ)) := by
    rw [vertices, Set.Finite.coe_toFinset, response_convexHull]
    exact hx
  obtain ⟨w,hw₀,hw₁,hxw⟩ := Finset.mem_convexHull'.mp h
  refine ⟨fun v => w v.val,fun v => hw₀ _ v.prop,?_,?_⟩
  · rw [Finset.univ_eq_attach,Finset.sum_attach (vertices L) w]
    exact hw₁
  · rw [Finset.univ_eq_attach,Finset.sum_attach (vertices L) (fun v => w v • v)]
    exact hxw

theorem vertices_nonempty (L : Submodule ℝ (ι → ℝ)) (q : ι → ℝ) (hq : q ∈ responseSet L) :
    Nonempty (vertices L) := by
  obtain ⟨w,_,hw,_⟩ := vertex_weights L q hq
  by_contra h
  have := not_nonempty_iff.mp h
  simp at hw

theorem positive_vertex_weights (L : Submodule ℝ (ι → ℝ)) (q : ι → ℝ)
    (hq : q ∈ responseSet L) (hzero : ∀ x ∈ responseSet L, ∀ i, q i=0 → x i=0) :
    ∃ w : ↥(vertices L) → ℝ, (∀ v, 0 < w v) ∧ ∑ v, w v = 1 ∧
      (∑ v, w v • v.val) = q := by
  classical
  have := vertices_nonempty L q hq
  let n := Fintype.card (vertices L)
  have hn : 0 < (n:ℝ) := by exact_mod_cast Fintype.card_pos
  let avg : ι → ℝ := ∑ v : ↥(vertices L), (n:ℝ)⁻¹ • v.val
  have havg : avg ∈ responseSet L := by
    apply (response_convex L).sum_mem
    · intro v _
      positivity
    · rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
      change (n:ℝ)*(n:ℝ)⁻¹=1
      exact mul_inv_cancel₀ hn.ne'
    · intro v _
      exact vertex_mem v
  obtain ⟨ε,hε,hplus,_⟩ := small_perturb q (q-avg) hq.2.1 (by
    intro i hi
    simp [hi,hzero avg havg i hi])
  let q' := q+ε • (q-avg)
  have hq' : q' ∈ responseSet L := by
    refine ⟨L.add_mem hq.1 (L.smul_mem _ (L.sub_mem hq.1 havg.1)), hplus,?_⟩
    simp [q',Finset.sum_add_distrib,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,
      Finset.sum_sub_distrib,hq.2.2,havg.2.2]
  obtain ⟨w,hw₀,hw₁,hwq⟩ := vertex_weights L q' hq'
  let z : ↥(vertices L) → ℝ := fun i => (w i+ε*(n:ℝ)⁻¹)/(1+ε)
  refine ⟨z,fun i => div_pos (add_pos_of_nonneg_of_pos (hw₀ i) (by positivity)) (by positivity),?_,?_⟩
  · unfold z
    simp only [div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib,hw₁,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    change (1+(n:ℝ)*ε*(n:ℝ)⁻¹)*(1+ε)⁻¹=1
    field_simp
  · ext i
    have hw' := congrArg (fun v : ι→ℝ => v i) hwq
    have ha' : (∑ v : ↥(vertices L), (n:ℝ)⁻¹ * v.val i) = avg i := by simp [avg,Finset.sum_apply]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hw' ⊢
    calc
      _ = (∑ v : ↥(vertices L), (w v*v.val i + ε*((n:ℝ)⁻¹*v.val i)))/(1+ε) := by
        rw [div_eq_mul_inv,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro v _
        dsimp [z]
        ring
      _ = (q' i + ε*avg i)/(1+ε) := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum, hw',ha']
      _ = _ := by
        dsimp [q']
        field_simp
        ring

end WhiteNoise
