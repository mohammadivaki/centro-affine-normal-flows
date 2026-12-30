import CentroAffine.GeometrySantalo
import CentroAffine.GeometryWeak
import GaussFlow.Centroid

/-! # Blaschke–Santaló for a body with centroid at the origin -/

noncomputable section
open Real Set Metric MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open UnifiedFlow.Polar (Body)
open CurvatureImageIterations (vol polarBody unitBall vol_unitBall_pos vol_polarBody
  hasOriginInInterior_translate_neg blaschke_santalo)

namespace CentroAffine
open CentroAffine.Geometry
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000


theorem Geometry.centroid_santalo (A : Body 1) (hc : UnifiedFlow.Image.center A.K = 0) :
    area (support A) * polarArea (support A) ≤ π^2 := by
  let L := A.K.polarBody A.inside
  have hi := A.K.zero_mem_interior_polarBody A.inside
  have hs := (GaussFlow.Critical.centroid_iff (n := 1) A.inside).mp hc
  have he := GaussFlow.Critical.santalo_of_centered (n := 1) (K := L) hi hs
  obtain ⟨x,hx,hb⟩ := blaschke_santalo (show 2 ≤ 2 from le_rfl) L hi
  have hmin := he.2 x hx
  rw [GaussFlow.Affine.mean_polar (n := 2) le_rfl hi,
    GaussFlow.Affine.mean_polar (n := 2) le_rfl (hasOriginInInterior_translate_neg hx),
    div_le_div_iff_of_pos_right (vol_unitBall_pos 2)] at hmin
  have hd : vol (unitBall 2) = π := GaussFlow.disk_area
  rw [hd] at hb
  have h' := (mul_le_mul_of_nonneg_left hmin (CurvatureImageIterations.vol_nonneg L)).trans hb
  rw [GaussFlow.Affine.polar_eq hi,show L.polarBody hi = A.K from A.K.polarBody_polarBody A.inside] at h'
  rw [area_eq,polar_eq,GaussFlow.Affine.polar_eq A.inside,mul_comm]
  exact h'

theorem Geometry.ellipse_of_constant (A : Body 1)
    (he : ∀ x, sigma (support A) x = sigma (support A) 0) : GaussFlow.IsEllipsoid A.K := by
  have hc : 0 < affine A (direction 0) := affine_pos A _
  apply petty A.inside (pow_pos hc 3)
  rw [area_measure]
  congr 1
  funext u
  obtain ⟨x,rfl⟩ := GaussFlow.Circle.surjective u
  have hh : affine A (direction x) = affine A (direction 0) :=
    (sigma_eq A x).symm.trans ((he x).trans (sigma_eq A 0))
  rw [← hh,affine_cube]
  change ENNReal.ofReal (A.S (direction x)) =
    ENNReal.ofReal (A.h (direction x) ^ 3 * A.S (direction x) / A.h (direction x) ^ 3)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (A.h_pos _).ne')]

end CentroAffine
