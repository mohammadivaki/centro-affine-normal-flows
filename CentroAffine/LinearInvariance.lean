import CentroAffine.LinearCovariance
import CentroAffine.Ratio

/-! # The invariants on pp. 1193 and 1195

The power of the absolute determinant in the p-affine perimeter
vanishes for p = 2. In the p-affine isoperimetric ratio the two powers
of the absolute determinant cancel.
-/

noncomputable section
open Real Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open UnifiedFlow.Polar (Body)
open GaussFlow.Transform (body transpose)
open ConvexBody (areaMeasure)

namespace CentroAffine.Geometry
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000

variable (A : Body 1) (T : Space ≃ₗ[ℝ] Space)

theorem area_GL :
    area (support (body T A)) = |LinearMap.det T.toLinearMap| * area (support A) := by
  rw [area_eq,area_eq]
  exact CurvatureImageIterations.vol_linearImage _ _

theorem omega_GL (p : ℝ) :
    omega p (support (body T A)) =
      |LinearMap.det T.toLinearMap| ^ (1-2*p/(p+2)) * omega p (support A) := by
  let d := |LinearMap.det T.toLinearMap|
  let b := -(3*p/(p+2))
  have hd : 0 < d := abs_pos.mpr (GaussFlow.Affine.det_ne_zero T)
  have hc : Continuous (fun u => A.h u * affine A u ^ b) :=
    (h_cont A).mul ((affine_cont A).rpow_const (fun u => Or.inl (affine_pos A u).ne'))
  have he : 1-2*p/(p+2) = 2/3*b+1 := by unfold b; ring
  rw [omega_integral,omega_integral,he,Real.rpow_add_one hd.ne',mul_assoc,← area_transport_GL A T hc,
    ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [GaussFlow.Transform.height,affine_GL,Real.mul_rpow (Real.rpow_nonneg hd.le _)
    (affine_pos _ _).le,← Real.rpow_mul hd.le]
  unfold b d
  ring

/-- GL(2) invariance in Corollary 3.8, including orientation-reversing maps. -/
theorem omega_two_GL : omega 2 (support (body T A)) = omega 2 (support A) := by
  rw [omega_GL]
  norm_num

/-- GL(2) invariance of the p-affine isoperimetric ratio on p. 1193. -/
theorem isoRatio_GL {p : ℝ} (hp : 1 < p) :
    isoRatio p (support (body T A)) = isoRatio p (support A) := by
  have hd := abs_pos.mpr (GaussFlow.Affine.det_ne_zero T)
  have ha : 0 < area (support A) := by
    rw [area_eq]
    exact UnifiedFlow.Image.vol_pos ⟨0,A.inside⟩
  have ho : 0 ≤ omega p (support A) := by
    rw [omega_integral]
    exact integral_nonneg (fun u => mul_nonneg (A.h_pos u).le (Real.rpow_nonneg (affine_pos A u).le _))
  have he : (1-2*p/(p+2))*(2+p) = 2-p := by
    rw [add_comm 2 p,sub_mul,div_mul_cancel₀ _ (by linarith : p+2 ≠ 0)]
    ring
  rw [isoRatio,isoRatio,omega_GL,area_GL,Real.mul_rpow (Real.rpow_nonneg hd.le _) ho,
    Real.mul_rpow hd.le ha.le,← Real.rpow_mul hd.le,he,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos hd _).ne']

end CentroAffine.Geometry
