import CentroAffine.GeometryBase
import CentroAffine.GeometryJohn
import GaussFlow.Covariance

/-! # Special linear transformations

The mixed volume identity determines the pushforward of the area
measure with the factor ‖Tᵗu‖. We integrate powers of the affine
support function against the cone measure.
-/

noncomputable section
open Real Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open UnifiedFlow.Polar (Body)
open GaussFlow.Transform (body transpose length_pos radial)
open CurvatureImageIterations (linearImage supportFn supportFn_eq_innerSupportFun)
open UnifiedFlow.Image (vol mix)
open ConvexBody (areaMeasure)

namespace CentroAffine.Geometry
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable (A : Body 1) (T : Space ≃ₗ[ℝ] Space)

private theorem transformed_support (K : ConvexBody Space) (u : Direction) :
    (linearImage T.toLinearMap K).innerSupportFun u.val =
      ‖transpose T u.val‖ * K.innerSupportFun (GaussFlow.Transform.direction T u).val := by
  have he : supportFn (linearImage T.toLinearMap K) u.val = supportFn K (transpose T u.val) := by
    rw [supportFn,supportFn]
    congr 1
    ext t
    simp only [Set.mem_image,CurvatureImageIterations.coe_linearImage]
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,LinearMap.adjoint_inner_right T.toLinearMap x u.val⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨T x,⟨x,hx,rfl⟩,(LinearMap.adjoint_inner_right T.toLinearMap x u.val).symm⟩
  rw [supportFn_eq_innerSupportFun,supportFn_eq_innerSupportFun] at he
  exact he.trans ((congrArg K.innerSupportFun (radial T u)).trans
    (K.innerSupportFun_smul_of_nonneg _ (length_pos T u).le))

theorem direction_cont : Continuous (GaussFlow.Transform.direction T) := by
  have ht := (transpose T).continuous.comp
    (continuous_subtypeVal : Continuous (fun u : Direction => u.val))
  exact continuous_induced_rng.mpr
    ((ht.norm.inv₀ (fun u => (length_pos T u).ne')).smul ht)

private def weighted : Measure Direction :=
  (areaMeasure 1 (body T A).K).withDensity (fun u => ENNReal.ofReal ‖transpose T u.val‖)

private theorem weighted_apply {g : Direction → ℝ} (hg : Continuous g) :
    (∫ v, g v ∂(weighted A T).map (GaussFlow.Transform.direction T)) =
    ∫ u, ‖transpose T u.val‖ * g (GaussFlow.Transform.direction T u)
      ∂areaMeasure 1 (body T A).K := by
  have hlen : Continuous (fun u : Direction => ‖transpose T u.val‖) :=
    ((transpose T).continuous.comp continuous_subtypeVal).norm
  rw [integral_map (direction_cont T).aemeasurable hg.aestronglyMeasurable,weighted,
    integral_withDensity_eq_integral_toReal_smul
      hlen.measurable.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (norm_nonneg _),smul_eq_mul]

theorem area_transport (ht : LinearMap.det T.toLinearMap = 1)
    {g : Direction → ℝ} (hg : Continuous g) :
    (∫ u, ‖transpose T u.val‖ * g (GaussFlow.Transform.direction T u)
      ∂areaMeasure 1 (body T A).K) = ∫ u, g u ∂areaMeasure 1 A.K := by
  have hlen : Continuous (fun u : Direction => ‖transpose T u.val‖) :=
    ((transpose T).continuous.comp continuous_subtypeVal).norm
  have hi : Integrable (fun u : Direction => ‖transpose T u.val‖) (areaMeasure 1 (body T A).K) :=
    hlen.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let : IsFiniteMeasure (weighted A T) := isFiniteMeasure_withDensity_ofReal hi.2
  rw [← weighted_apply A T hg]
  congr 1
  apply Convex.measure_eq_of_integral_innerSupportFun_eq (E := Space)
  intro L
  rw [weighted_apply A T (Convex.continuous_innerSupportFun_sphere L)]
  simp_rw [← transformed_support]
  have hm := GaussFlow.Critical.mix_map (show 0 < 1 by decide) T ht A.K L
  unfold mix at hm
  exact (div_left_inj₀ (by norm_num : ((1:ℕ):ℝ)+1 ≠ 0)).mp hm

theorem omega_integral (l : ℝ) :
    omega l (support A) = ∫ u, A.h u * affine A u ^ (-(3*l/(l+2))) ∂areaMeasure 1 A.K := by
  let b := -(3*l/(l+2))
  have hi (x : ℝ) : sigma (support A) x ^ (1-3*l/(l+2)) * ds (support A) x =
      A.h (direction x) * affine A (direction x) ^ b * A.S (direction x) := by
    rw [sigma_eq,ds,radius,sub_eq_add_neg,Real.rpow_add (affine_pos A _),Real.rpow_one]
    rw [show affine A (direction x) = A.h (direction x) * A.S (direction x) ^ (1/3 : ℝ)
      from rfl]
    have hr : A.S (direction x) ^ (1/3 : ℝ) * A.S (direction x) ^ (2/3 : ℝ) = A.S (direction x) := by
      rw [← Real.rpow_add (A.S_pos _),show (1/3:ℝ)+2/3 = 1 by norm_num,Real.rpow_one]
    unfold b
    linear_combination A.h (direction x) *
      (A.h (direction x) * A.S (direction x) ^ (1/3:ℝ)) ^ (-(3*l/(l+2))) * hr
  have hc : Continuous (fun u => A.h u * affine A u ^ b * A.S u) :=
    ((h_cont A).mul ((affine_cont A).rpow_const (fun u => Or.inl (affine_pos A u).ne'))).mul
      (S_cont A)
  rw [omega,affInt,integral,area_measure,integral_withDensity_eq_integral_toReal_smul
    (S_cont A).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [hi]
  refine (GaussFlow.Circle.integral hc).trans (integral_congr_ae (ae_of_all _ fun u => ?_))
  dsimp only
  rw [ENNReal.toReal_ofReal (A.S_pos u).le,smul_eq_mul,mul_comm (A.S u)]

theorem omega_SL (ht : LinearMap.det T.toLinearMap = 1) (l : ℝ) :
    omega l (support (body T A)) = omega l (support A) := by
  rw [omega_integral,omega_integral]
  have hc : Continuous (fun u => A.h u * affine A u ^ (-(3*l/(l+2)))) :=
    (h_cont A).mul ((affine_cont A).rpow_const (fun u => Or.inl (affine_pos A u).ne'))
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun u => ?_)) (area_transport A T ht hc)
  dsimp only
  rw [GaussFlow.Transform.height,sigma_map A T ht,mul_assoc]

end CentroAffine.Geometry
