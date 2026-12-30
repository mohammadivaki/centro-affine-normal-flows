import CentroAffine.Regular
import GaussFlow.TransformDensity
import GaussFlow.CircleIntegral
import GaussFlow.Classification
import LpStability.Curvature
import UnifiedFlow.ImageVariation

/-! # The angular and convex body formulations of the affine support function -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open UnifiedFlow.Polar (Body)
open CurvatureImageIterations (IsOriginSymmetric supportFn_neg_of_symmetric
  supportFn_eq_innerSupportFun linearImage)

namespace CentroAffine

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

/-- A support function in the angle of the outer unit normal, with origin symmetry. -/
def Planar (f : Profile) : Prop :=
  ∃ A : Body 1, IsOriginSymmetric A.K ∧ f = A.h ∘ GaussFlow.Circle.u

namespace Geometry

abbrev direction := GaussFlow.Circle.u
abbrev Direction := RadiiFlow.Sphere 1
abbrev Space := RadiiFlow.Space 1
abbrev support (A : Body 1) := A.h ∘ direction

variable (A : Body 1)

theorem radius (x : ℝ) : r (support A) x = A.S (direction x) :=
  GaussFlow.Circle.ode A.density x

theorem h_cont : Continuous A.h := Convex.continuous_innerSupportFun_sphere A.K

theorem S_cont : Continuous A.S := LpStability.continuous_reciprocal le_rfl A.smooth.isC2Plus

def affine (u : Direction) := A.h u * A.S u ^ (1/3 : ℝ)

theorem affine_cont : Continuous (affine A) :=
  (h_cont A).mul ((S_cont A).rpow_const (fun u => Or.inl (A.S_pos u).ne'))

theorem affine_pos (u : Direction) : 0 < affine A u :=
  mul_pos (A.h_pos u) (rpow_pos_of_pos (A.S_pos u) _)

theorem affine_cube (u : Direction) : affine A u ^ 3 = A.h u ^ 3 * A.S u := by
  rw [affine,mul_pow,← Real.rpow_mul_natCast (A.S_pos u).le]
  norm_num

theorem sigma_eq (x : ℝ) : sigma (support A) x = affine A (direction x) := by
  rw [sigma,radius]
  rfl

theorem area_measure :
    ConvexBody.areaMeasure 1 A.K = (RadiiFlow.dω 1).withDensity
      (fun u => ENNReal.ofReal (A.S u)) := by
  have he := CurvatureImageIterations.areaMeasure_eq_withDensity_of_hasCurvatureFn
    (show 2 ≤ 2 from le_rfl) (LpStability.has_curvature le_rfl A.smooth.isC2Plus)
  simpa only [CurvatureImageIterations.sphereMeasure,LpStability.curvatureFn,
    CurvatureImageIterations.PosContSphere.coe_mk,Body.S] using he

theorem area_eq : area (support A) = UnifiedFlow.Image.vol A.K := by
  have he (x : ℝ) : sigma (support A) x * ds (support A) x =
      A.h (direction x) * A.S (direction x) := by
    rw [sigma,ds,radius,mul_assoc,← Real.rpow_add (A.S_pos _)]
    norm_num
  rw [area,affInt,integral,← UnifiedFlow.Image.mix_self,
    UnifiedFlow.Image.mix_integral (g := ⟨A.S,S_cont A⟩) A.K A.S_pos (area_measure A)]
  simp_rw [he]
  simp only [Nat.cast_one,one_add_one_eq_two]
  exact congrArg (· / 2) (GaussFlow.Circle.integral
    (f := fun u => A.h u * A.S u) ((h_cont A).mul (S_cont A)))

theorem symmetric_image (hs : IsOriginSymmetric A.K) (T : Space ≃ₗ[ℝ] Space) :
    IsOriginSymmetric (GaussFlow.Transform.body T A).K := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨-x,hs _ hx,map_neg _ _⟩

theorem symmetric_support (hs : IsOriginSymmetric A.K) (u : Space) :
    A.K.innerSupportFun (-u) = A.K.innerSupportFun u := by
  simpa only [supportFn_eq_innerSupportFun] using supportFn_neg_of_symmetric hs u

theorem sigma_map (T : Space ≃ₗ[ℝ] Space) (hT : LinearMap.det T.toLinearMap = 1)
    (u : Direction) : affine (GaussFlow.Transform.body T A) u =
      affine A (GaussFlow.Transform.direction T u) := by
  apply (Odd.strictMono_pow (by decide : Odd 3)).injective
  dsimp only
  rw [affine_cube,affine_cube]
  exact GaussFlow.Transform.centroaffine T A u hT

end Geometry
open CentroAffine.Geometry

variable {f : Profile}

theorem Planar.oval (h : Planar f) : Oval f := by
  obtain ⟨A,hs,rfl⟩ := h
  refine ⟨GaussFlow.Circle.smooth_of A.smooth.contDiffOn (fun _ => rfl),
    fun x => A.h_pos _,fun x => ?_,fun x => ?_⟩
  · rw [show r (A.h ∘ GaussFlow.Circle.u) x = _ from radius A x]
    exact A.S_pos _
  · change A.K.innerSupportFun (GaussFlow.Circle.u (x + π)).val =
      A.K.innerSupportFun (GaussFlow.Circle.u x).val
    rw [GaussFlow.Circle.antipodal,symmetric_support A hs]

theorem Planar.normalize (h : Planar f) : Planar (CentroAffine.normalize f) := by
  obtain ⟨A,hs,rfl⟩ := h
  let c := Real.sqrt (π / area (support A))
  have hc : 0 < c := by
    unfold c
    rw [area_eq]
    exact sqrt_pos.2 (div_pos pi_pos (UnifiedFlow.Image.vol_pos ⟨0,A.inside⟩))
  let T := LinearEquiv.smulOfNeZero ℝ Space c hc.ne'
  refine ⟨GaussFlow.Transform.body T A,symmetric_image A hs T,funext fun x => ?_⟩
  change c * A.h (direction x) = (GaussFlow.Transform.image T A).innerSupportFun (direction x).val
  rw [GaussFlow.Transform.support,Function.comp_apply]
  have hT : GaussFlow.Transform.transpose T (direction x).val = c • (direction x).val := by
    change LinearMap.adjoint (c • (LinearMap.id : Space →ₗ[ℝ] Space)) _ = _
    simp
  rw [hT,A.K.innerSupportFun_smul_of_nonneg _ hc.le]
  rfl

end CentroAffine
