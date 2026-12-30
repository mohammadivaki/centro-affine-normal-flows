import CentroAffine.GeometryInvariance

/-! # The affine support and the area measure under GL(2)

The determinant of the derivative of the map h∇h gives the square
of the determinant factor. The mixed volume formula gives the absolute
determinant in the integral of a test function.
-/

noncomputable section
open Real Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open UnifiedFlow.Polar (Body)
open GaussFlow.Transform (body transpose length_pos radial Q Q_radial Q_comp determinant)
open CurvatureImageIterations (linearImage)
open UnifiedFlow.Image (mix mix_eq)
open ConvexBody (areaMeasure)

namespace CentroAffine.Geometry
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable (A : Body 1) (T : Space ≃ₗ[ℝ] Space)

theorem affine_GL (u : Direction) :
    affine (body T A) u = |LinearMap.det T.toLinearMap| ^ (2/3:ℝ) *
      affine A (GaussFlow.Transform.direction T u) := by
  have hn (w : Direction) : w.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have he (B : Body 1) (w : Direction) :
      affine B w ^ 3 = LinearMap.det (fderiv ℝ (Q B) w.val).toLinearMap :=
    (affine_cube B w).trans (determinant B w).symm
  apply (Odd.strictMono_pow (by decide : Odd 3)).injective
  dsimp only
  rw [mul_pow,← Real.rpow_mul_natCast (abs_nonneg _),show (2/3:ℝ)*(↑(3:ℕ):ℝ) = 2 by norm_num,
    Real.rpow_two,sq_abs,he,he,Q_comp T A (hn u),radial T u,
    Q_radial A (length_pos T u) (hn _)]
  change LinearMap.det (T.toLinearMap.comp
    ((fderiv ℝ (Q A) (GaussFlow.Transform.direction T u).val).toLinearMap.comp
      (LinearMap.adjoint T.toLinearMap))) = _
  rw [LinearMap.det_comp,LinearMap.det_comp,LinearMap.det_adjoint,star_trivial]
  ring

private theorem test_transform (L : ConvexBody Space) (u : Direction) :
    ‖transpose T u.val‖ * L.innerSupportFun (GaussFlow.Transform.direction T u).val =
      (linearImage T.toLinearMap L).innerSupportFun u.val := by
  rw [← L.innerSupportFun_smul_of_nonneg _ (norm_nonneg _),← radial]
  apply le_antisymm
  · refine ConvexBody.innerSupportFun_le_iff.mpr fun y hy => ?_
    rw [show ⟪y,transpose T u.val⟫ = ⟪T y,u.val⟫ from
      LinearMap.adjoint_inner_right T.toLinearMap y u.val]
    exact ConvexBody.inner_le_innerSupportFun _ ⟨y,hy,rfl⟩
  · apply ConvexBody.innerSupportFun_le_iff.mpr
    rintro _ ⟨y,hy,rfl⟩
    rw [← LinearMap.adjoint_inner_right]
    exact ConvexBody.inner_le_innerSupportFun _ hy

theorem area_transport_GL {g : Direction → ℝ} (hg : Continuous g) :
    (∫ u, ‖transpose T u.val‖ * g (GaussFlow.Transform.direction T u)
      ∂areaMeasure 1 (body T A).K) =
      |LinearMap.det T.toLinearMap| * ∫ u, g u ∂areaMeasure 1 A.K := by
  let μ := (areaMeasure 1 (body T A).K).withDensity
    (fun u => ENNReal.ofReal ‖transpose T u.val‖)
  let d := |LinearMap.det T.toLinearMap|
  have hc : Continuous (fun u : Direction => ‖transpose T u.val‖) :=
    ((transpose T).continuous.comp continuous_subtypeVal).norm
  have hi : Integrable (fun u : Direction => ‖transpose T u.val‖) (areaMeasure 1 (body T A).K) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hi.2
  have hμ {f : Direction → ℝ} (hf : Continuous f) :
      (∫ u, f u ∂μ.map (GaussFlow.Transform.direction T)) =
      ∫ u, ‖transpose T u.val‖ * f (GaussFlow.Transform.direction T u)
        ∂areaMeasure 1 (body T A).K := by
    rw [integral_map (direction_cont T).aemeasurable hf.aestronglyMeasurable]
    unfold μ
    rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (norm_nonneg _),smul_eq_mul]
  have he : μ.map (GaussFlow.Transform.direction T) =
      ENNReal.ofReal d • areaMeasure 1 A.K := by
    let : IsFiniteMeasure (ENNReal.ofReal d • areaMeasure 1 A.K) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    apply Convex.measure_eq_of_integral_innerSupportFun_eq (E := Space)
    intro L
    rw [hμ (Convex.continuous_innerSupportFun_sphere L),integral_smul_measure,
      ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul]
    simp_rw [test_transform]
    have hm : mix (body T A).K (linearImage T.toLinearMap L) = d * mix A.K L := by
      rw [mix_eq,mix_eq]
      exact GaussFlow.Affine.mixed_covariant (show 2 ≤ 2 from le_rfl) T A.K L
    rw [mix,mix,← mul_div_assoc] at hm
    exact (div_left_inj₀ (by norm_num : ((1:ℕ):ℝ)+1 ≠ 0)).mp hm
  rw [← hμ hg,he,integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul]

end CentroAffine.Geometry
