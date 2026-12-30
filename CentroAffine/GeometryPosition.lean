import CentroAffine.GeometryInvariance

/-! # The uniform support bound after a change of frame -/

noncomputable section
open Real Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open UnifiedFlow.Polar (Body)
open GaussFlow.Transform (body)
open CurvatureImageIterations (vol vol_linearImage_of_det_eq_one)

namespace CentroAffine
open CentroAffine.Geometry
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 180000

theorem Geometry.change_frame (A : Body 1) (hs : CurvatureImageIterations.IsOriginSymmetric A.K)
    (T : Space ≃ₗ[ℝ] Space) (ht : LinearMap.det T.toLinearMap = 1) :
    Planar (support (body T A)) ∧ area (support (body T A)) = area (support A) ∧
      (∀ l, omega l (support (body T A)) = omega l (support A)) ∧
      ∀ x, ∃ y, sigma (support (body T A)) x = sigma (support A) y := by
  refine ⟨⟨body T A,symmetric_image A hs T,rfl⟩,?_,omega_SL A T ht,fun x => ?_⟩
  · rw [area_eq,area_eq]
    exact vol_linearImage_of_det_eq_one ht A.K
  · obtain ⟨y,hy⟩ := GaussFlow.Circle.surjective (GaussFlow.Transform.direction T (direction x))
    exact ⟨y,(sigma_eq _ _).trans ((sigma_map A T ht _).trans
      ((congrArg (affine A) hy.symm).trans (sigma_eq A y).symm))⟩

theorem Planar.position {f : Profile} (h : Planar f) (ha : area f = π) :
    ∃ g, Planar g ∧ area g = π ∧ (∀ l, omega l g = omega l f) ∧
      (∀ x, g x ≤ Real.sqrt 2) ∧ (∀ x, ∃ y, sigma g x = sigma f y) := by
  obtain ⟨A,hs,rfl⟩ := h
  have hv : vol A.K = π := (area_eq A).symm.trans ha
  obtain ⟨T,ht,hh⟩ := John.normalized hs A.inside hv
  obtain ⟨hg,hg',ho,hσ⟩ := change_frame A hs T ht
  exact ⟨_,hg,hg'.trans ha,ho,fun x => (hh (direction x)).2,hσ⟩

end CentroAffine
