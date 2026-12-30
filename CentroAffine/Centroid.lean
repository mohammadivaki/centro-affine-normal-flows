import CentroAffine.CentroidMean
import CentroAffine.CentroidSantalo

/-! # The p-affine isoperimetric inequality (3.1) with centroid at the origin -/

noncomputable section
open Real
open UnifiedFlow.Polar (Body)
namespace CentroAffine.Geometry

variable (A : Body 1) (hc : UnifiedFlow.Image.center A.K = 0) {p : ℝ}
include hc

private theorem centroid_data : Centroid.Data (support A) := by
  refine ⟨GaussFlow.Circle.smooth_of A.smooth.contDiffOn (fun _ => rfl),
    fun _ => A.h_pos _,fun x => ?_,fun x => ?_,centroid_santalo A hc⟩
  · rw [radius]
    exact A.S_pos _
  · change A.K.innerSupportFun (GaussFlow.Circle.u (x + 2*π)).val =
      A.K.innerSupportFun (GaussFlow.Circle.u x).val
    rw [show x+2*π = x+π+π by ring,GaussFlow.Circle.antipodal,
      GaussFlow.Circle.antipodal,neg_neg]

/-- Equation (3.1) on p. 1193, without central symmetry. -/
theorem centroid_isoperimetric (hp : 1 < p) :
    isoRatio p (support A) ≤ 2 ^ (2+p) * π ^ (2*p) :=
  (centroid_data A hc).isoperimetric hp

/-- Equality in (3.1) implies that the body is an ellipse. -/
theorem centroid_isoperimetric_equality (hp : 1 < p)
    (he : isoRatio p (support A) = 2 ^ (2+p) * π ^ (2*p)) :
    GaussFlow.IsEllipsoid A.K :=
  ellipse_of_constant A ((centroid_data A hc).isoperimetric_constant hp he)

end CentroAffine.Geometry
