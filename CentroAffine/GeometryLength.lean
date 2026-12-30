import CentroAffine.GeometryPosition

/-! # The length-minimizing special linear transformation in Corollary 3.8

Cauchy's formula expresses the Euclidean length as the integral
of the support function. In John's coordinates, bounded length implies
a uniform bound for the operator norm of the change of coordinates.
-/

noncomputable section
open Real Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open UnifiedFlow.Polar (Body)
open GaussFlow.Transform (body transpose)
open RadiiFlow (dω)

namespace CentroAffine.Geometry
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000

abbrev Operator := Space →L[ℝ] Space

def perimeter (A : Body 1) := integral (r (support A))

theorem cauchy_formula (A : Body 1) :
    perimeter A = ∫ u, A.h u ∂dω 1 := by
  let f := support A
  have hc : ContDiff ℝ ∞ f := GaussFlow.Circle.smooth_of A.smooth.contDiffOn (fun _ => rfl)
  have hc' := (contDiff_infty_iff_deriv.mp hc).2
  have hc'' := (contDiff_infty_iff_deriv.mp hc').2
  have he : deriv f (2*π) = deriv f 0 := by
    simpa only [zero_add] using GaussFlow.Circle.deriv_periodic A.h 0
  change (∫ x in (0:ℝ)..2*π, deriv (deriv f) x + f x) = _
  rw [intervalIntegral.integral_add (hc''.continuous.intervalIntegrable _ _)
    (hc.continuous.intervalIntegrable _ _),
    intervalIntegral.integral_deriv_eq_sub
      (fun x _ => (contDiff_infty_iff_deriv.mp hc').1 x)
      (hc''.continuous.intervalIntegrable _ _),he,sub_self,zero_add]
  exact GaussFlow.Circle.integral (h_cont A)

def objective (A : Body 1) (U : Operator) :=
  ∫ u : Direction, A.K.innerSupportFun (U u.val) ∂dω 1

theorem objective_cont (A : Body 1) : Continuous (objective A) := by
  have hc : Continuous A.K.innerSupportFun := by
    simpa only [← funext (CurvatureImageIterations.supportFn_eq_innerSupportFun A.K)]
      using CurvatureImageIterations.continuous_supportFn A.K
  have hd : Continuous (fun z : Operator × Direction => A.K.innerSupportFun (z.1 z.2.val)) :=
    hc.comp (continuous_fst.clm_apply (continuous_subtypeVal.comp continuous_snd))
  exact continuousOn_univ.mp
    (continuousOn_integral_of_compact_support (μ := dω 1) (k := univ)
      (f := fun U : Operator => fun u : Direction => A.K.innerSupportFun (U u.val))
      isCompact_univ hd.continuousOn (fun _ u _ hu => (hu (mem_univ _)).elim))

theorem objective_eq (A : Body 1) (T : Space ≃ₗ[ℝ] Space) :
    objective A (transpose T) = perimeter (body T A) := by
  rw [cauchy_formula]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  change A.K.innerSupportFun (transpose T u.val) =
    (GaussFlow.Transform.image T A).innerSupportFun u.val
  rw [GaussFlow.Transform.support,Function.comp_apply]

private def meanNorm (U : Operator) := ∫ u : Direction, ‖U u.val‖ ∂dω 1

private theorem meanNorm_cont : Continuous meanNorm := by
  have hd : Continuous (fun z : Operator × Direction => ‖z.1 z.2.val‖) :=
    (continuous_fst.clm_apply (continuous_subtypeVal.comp continuous_snd)).norm
  exact continuousOn_univ.mp
    (continuousOn_integral_of_compact_support (μ := dω 1) (k := univ)
      (f := fun U : Operator => fun u : Direction => ‖U u.val‖)
      isCompact_univ hd.continuousOn (fun _ u _ hu => (hu (mem_univ _)).elim))

private theorem meanNorm_pos (U : Operator) (hU : U ≠ 0) : 0 < meanNorm U := by
  have hx : ∃ u : Direction, U u.val ≠ 0 := by
    by_contra! h
    apply hU
    ext x : 1
    by_cases hz : x = 0
    · simp [hz]
    let u : Direction := ⟨‖x‖⁻¹ • x,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)])⟩
    have hu : ‖x‖ • u.val = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) x
    calc U x = U (‖x‖ • u.val) := congrArg U hu.symm
      _ = 0 := by rw [map_smul,h u,smul_zero]
  obtain ⟨u,hu⟩ := hx
  have hc : Continuous (fun u : Direction => ‖U u.val‖) :=
    (U.continuous.comp continuous_subtypeVal).norm
  exact hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) (fun _ => norm_nonneg _)
    (x := u) (norm_ne_zero_iff.mpr hu)

private theorem norm_estimate : ∃ c : ℝ, 0 < c ∧ ∀ U : Operator, c * ‖U‖ ≤ meanNorm U := by
  have hn : (sphere (0 : Operator) 1).Nonempty :=
    ⟨ContinuousLinearMap.id ℝ Space,mem_sphere_zero_iff_norm.mpr (by simp)⟩
  obtain ⟨V,hV,hmin⟩ := (isCompact_sphere _ _).exists_isMinOn hn meanNorm_cont.continuousOn
  have hv := mem_sphere_zero_iff_norm.mp hV
  refine ⟨meanNorm V,meanNorm_pos V (norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)),fun U => ?_⟩
  by_cases h : U = 0
  · simp [h,meanNorm]
  have hu := norm_pos_iff.mpr h
  have hmin' := hmin (show ‖U‖⁻¹ • U ∈ sphere (0 : Operator) 1 from
    mem_sphere_zero_iff_norm.mpr (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hu),
      inv_mul_cancel₀ hu.ne']))
  have he : meanNorm (‖U‖⁻¹ • U) = ‖U‖⁻¹ * meanNorm U := by
    change (∫ u : Direction, ‖‖U‖⁻¹ • (U u.val)‖ ∂dω 1) = _
    simp only [meanNorm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hu),integral_const_mul]
  change meanNorm V ≤ meanNorm (‖U‖⁻¹ • U) at hmin'
  rw [he,inv_mul_eq_div] at hmin'
  exact (le_div_iff₀ hu).mp hmin'

private theorem transpose_exists (U : Operator) (hd : U.det = 1) :
    ∃ T : Space ≃ₗ[ℝ] Space, LinearMap.det T.toLinearMap = 1 ∧ transpose T = U := by
  have he : LinearMap.det (LinearMap.adjoint U.toLinearMap) = 1 := by
    change LinearMap.det U.toLinearMap = 1 at hd
    rw [LinearMap.det_adjoint,hd,star_one]
  refine ⟨LinearMap.equivOfDetNeZero _ (he.trans_ne one_ne_zero),he,?_⟩
  change (LinearMap.adjoint (LinearMap.adjoint U.toLinearMap)).toContinuousLinearMap = U
  rw [LinearMap.adjoint_adjoint]
  rfl

private theorem coercive (A : Body 1) (hl : ∀ u, 1 / Real.sqrt 2 ≤ A.h u)
    (U : Operator) (hd : U.det = 1) :
    1 / Real.sqrt 2 * meanNorm U ≤ objective A U := by
  obtain ⟨T,_,rfl⟩ := transpose_exists U hd
  rw [objective_eq,cauchy_formula,meanNorm,← integral_const_mul]
  have hc : Continuous (fun u : Direction => ‖transpose T u.val‖) :=
    ((transpose T).continuous.comp continuous_subtypeVal).norm
  refine integral_mono ((continuous_const.mul hc).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
    ((h_cont _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_
  intro u
  change 1 / Real.sqrt 2 * ‖transpose T u.val‖ ≤ (body T A).h u
  rw [GaussFlow.Transform.height,mul_comm]
  exact mul_le_mul_of_nonneg_left (hl _) (norm_nonneg _)

theorem minimum : ∃ D : ℝ, 0 < D ∧ ∀ (A : Body 1),
    (∀ u, 1 / Real.sqrt 2 ≤ A.h u ∧ A.h u ≤ Real.sqrt 2) →
    ∃ T : Space ≃ₗ[ℝ] Space, LinearMap.det T.toLinearMap = 1 ∧
      (∀ R : Space ≃ₗ[ℝ] Space, LinearMap.det R.toLinearMap = 1 →
        perimeter (body T A) ≤ perimeter (body R A)) ∧ (∀ u, (body T A).h u ≤ D) := by
  obtain ⟨c,hc,hc'⟩ := norm_estimate
  let L := 2*π * Real.sqrt 2
  let M := L / (1 / Real.sqrt 2 * c)
  have hp : 0 < 1 / Real.sqrt 2 := by positivity
  have hm : 0 < M := by unfold M L; positivity
  refine ⟨M * Real.sqrt 2,by positivity,fun A hh => ?_⟩
  let F : Set Operator := {U | U.det = 1 ∧ objective A U ≤ L}
  have hb (U : Operator) (hU : U ∈ F) : ‖U‖ ≤ M := by
    apply (le_div_iff₀ (mul_pos hp hc)).mpr
    rw [mul_comm,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hc' U) hp.le).trans
      ((coercive A (fun u => (hh u).1) U hU.1).trans hU.2)
  have hn : F.Nonempty := by
    refine ⟨ContinuousLinearMap.id ℝ Space,?_,?_⟩
    · change LinearMap.det (LinearMap.id : Space →ₗ[ℝ] Space) = 1
      exact LinearMap.det_id
    · change (∫ u, A.h u ∂dω 1) ≤ L
      have h := integral_mono ((h_cont A).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _) (μ := dω 1))
        (integrable_const (Real.sqrt 2)) (show A.h ≤ fun _ => Real.sqrt 2 from fun u => (hh u).2)
      rwa [integral_const,GaussFlow.Circle.mass,smul_eq_mul] at h
  have hclosed : IsClosed F :=
    (isClosed_eq ContinuousLinearMap.continuous_det continuous_const).inter
      (isClosed_le (objective_cont A) continuous_const)
  have hcompact : IsCompact F :=
    (isCompact_closedBall (0 : Operator) M).of_isClosed_subset hclosed
      (fun U hU => mem_closedBall_zero_iff.mpr (hb _ hU))
  obtain ⟨U,hU,hmin⟩ := hcompact.exists_isMinOn hn (objective_cont A).continuousOn
  obtain ⟨T,hT,rfl⟩ := transpose_exists U hU.1
  refine ⟨T,hT,fun R hR => ?_,fun u => ?_⟩
  · rw [← objective_eq,← objective_eq]
    by_cases h : objective A (transpose R) ≤ L
    · apply hmin
      refine ⟨?_,h⟩
      change LinearMap.det (LinearMap.adjoint R.toLinearMap) = 1
      rw [LinearMap.det_adjoint,hR,star_one]
    · exact hU.2.trans (le_of_not_ge h)
  · rw [GaussFlow.Transform.height]
    have hn' := (transpose T).le_opNorm u.val
    rw [mem_sphere_zero_iff_norm.mp u.property,mul_one] at hn'
    exact mul_le_mul (hn'.trans (hb _ hU)) (hh _).2 (A.h_pos _).le hm.le

end CentroAffine.Geometry

namespace CentroAffine
open CentroAffine.Geometry
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000

def HasLeastLength (g : Profile) : Prop :=
  ∃ A : Body 1, g = support A ∧ ∀ R : Space ≃ₗ[ℝ] Space, LinearMap.det R.toLinearMap = 1 →
    perimeter A ≤ perimeter (body R A)

theorem minimizing_position : ∃ D : ℝ, 0 < D ∧ ∀ {f : Profile}, Planar f → area f = π →
    ∃ g, Planar g ∧ area g = π ∧ (∀ l, omega l g = omega l f) ∧ (∀ x, g x ≤ D) ∧
      (∀ x, ∃ y, sigma g x = sigma f y) ∧ HasLeastLength g := by
  obtain ⟨D,hD,hmin⟩ := Geometry.minimum
  refine ⟨D,hD,?_⟩
  rintro f ⟨A,hs,rfl⟩ ha
  have hv : CurvatureImageIterations.vol A.K = π := (area_eq A).symm.trans ha
  obtain ⟨T,ht,hh⟩ := John.normalized hs A.inside hv
  obtain ⟨_,hg',ho,hσ⟩ := change_frame A hs T ht
  let B := body T A
  obtain ⟨S,hS,hP,hH⟩ := hmin B hh
  obtain ⟨hc,hc',hoc,hσc⟩ := change_frame B (symmetric_image A hs T) S hS
  refine ⟨_,hc,hc'.trans (hg'.trans ha),fun l => (hoc l).trans (ho l),
    fun x => hH (direction x),fun x => ?_,body S B,rfl,fun R hR => ?_⟩
  · obtain ⟨y,hy⟩ := hσc x
    obtain ⟨z,hz⟩ := hσ y
    exact ⟨z,hy.trans hz⟩
  · have hd : LinearMap.det (S.trans R).toLinearMap = 1 := by
      change LinearMap.det (R.toLinearMap.comp S.toLinearMap) = 1
      rw [LinearMap.det_comp,hR,hS,one_mul]
    refine (hP _ hd).trans_eq ?_
    have he : (body (S.trans R) B).K = (body R (body S B)).K :=
      CurvatureImageIterations.linearImage_comp _ _ B.K
    rw [cauchy_formula,cauchy_formula]
    exact integral_congr_ae (ae_of_all _ fun u =>
      congrArg (fun K : ConvexBody Space => K.innerSupportFun u.val) he)

theorem length_position : ∃ D : ℝ, 0 < D ∧ ∀ {f : Profile}, Planar f → area f = π →
    ∃ g, Planar g ∧ area g = π ∧ (∀ l, omega l g = omega l f) ∧ (∀ x, g x ≤ D) ∧
      (∀ x, ∃ y, sigma g x = sigma f y) := by
  obtain ⟨D,hD,hm⟩ := minimizing_position
  refine ⟨D,hD,fun hf ha => ?_⟩
  obtain ⟨g,hg,hga,ho,hb,hσ,_⟩ := hm hf ha
  exact ⟨g,hg,hga,ho,hb,hσ⟩

end CentroAffine
