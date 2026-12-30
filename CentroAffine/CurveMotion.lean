import CentroAffine.GeometryBase
import CentroAffine.EvolutionMixed

/-! # Normal motion and the support equation

In (1.1) the labels of the moving curve are arbitrary. At a fixed time
and normal we freeze the label of the corresponding support point.
The height of the point in the fixed direction touches the support
function from below. Differentiating at contact yields Lemma 2.1.
-/

noncomputable section
open Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open UnifiedFlow.Polar (Body)
open CurvatureImageIterations (IsOriginSymmetric)
open GaussFlow.Circle (u tangent du dtangent)
namespace CentroAffine
open CentroAffine.Geometry (Direction Space support)
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

/-- The factor multiplying the inward unit normal in (1.1). -/
def normalSpeed (p h κ : ℝ) : ℝ :=
  (κ/h^3) ^ (p/(p+2) - 1/3) * κ ^ (1/3 : ℝ)

/-- The regularity assumption is joint smoothness of the inverse Gauss map.
The velocity is prescribed at fixed labels, with the geometric Gauss
curvature of the convex body at the outer unit normal. -/
structure CurveMotion {ι : Type*} (p T : ℝ) (K : ℝ → Body 1)
    (X : ℝ → ι → Space) (ν : ℝ → ι → Direction) : Prop where
  symmetric : ∀ t < T, IsOriginSymmetric (K t).K
  smooth : ∀ t < T, ∀ x : ℝ,
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (K z.1).X (u z.2)) (t,x)
  onto : ∀ t < T, Function.Surjective (ν t)
  outer : ∀ t < T, ∀ i, (K t).K.IsOuterNormal (X t i) (ν t i).val
  velocity : ∀ t < T, ∀ i, HasDerivAt (fun v => X v i)
    ((-normalSpeed p ⟪X t i,(ν t i).val⟫ ((K t).K.gaussCurvature (ν t i))) •
      (ν t i).val) t

variable {ι : Type*} {p T t : ℝ} {K : ℝ → Body 1} {X : ℝ → ι → Space}
    {ν : ℝ → ι → Direction}

/-- The support as a function of time and the normal angle. -/
def angular (K : ℝ → Body 1) (t : ℝ) := support (K t)

theorem normalSpeed_eq (A : Body 1) (p x : ℝ) :
    normalSpeed p (A.h (u x)) (A.K.gaussCurvature (u x)) = speed p (support A) x := by
  have hs := A.h_pos (u x)
  have hk := A.smooth.isC2Plus.gaussCurvature_pos (u x)
  rw [speed, Geometry.radius, normalSpeed, Real.div_rpow hk.le (pow_nonneg hs.le 3),
    ← Real.rpow_natCast_mul hs.le, div_mul_eq_mul_div, ← Real.rpow_add hk, sub_add_cancel,
    div_eq_inv_mul, ← Real.rpow_neg hs.le, Body.S, Real.inv_rpow hk.le,
    Real.rpow_neg hk.le,inv_inv]
  rw [show -(↑(3:ℕ)*(p/(p+2)-(1:ℝ)/3)) = 1-3*p/(p+2) by push_cast; ring]
  rfl

namespace CurveMotion

theorem planar (F : CurveMotion p T K X ν) (ht : t < T) : Planar (angular K t) :=
  ⟨K t,F.symmetric t ht,rfl⟩

theorem smooth_support (F : CurveMotion p T K X ν) (ht : t < T) (x : ℝ) :
    ContDiffAt ℝ ∞ (angular K).uncurry (t,x) := by
  have hu : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (u z.2).val) (t,x) :=
    GaussFlow.Circle.smooth_u.contDiffAt.comp (f := Prod.snd) (t,x) contDiffAt_snd
  have he : (angular K).uncurry =
      fun z : ℝ × ℝ => ⟪(K z.1).X (u z.2),(u z.2).val⟫ :=
    funext fun _ => (Body.X_normal _ _).symm
  rw [he]
  exact (F.smooth t ht x).inner ℝ hu

theorem contact (F : CurveMotion p T K X ν) (ht : t < T) (i : ι) :
    ⟪X t i,(ν t i).val⟫ = (K t).h (ν t i) := by
  rw [show X t i = (K t).X (ν t i) from
    (K t).smooth.isC2Plus.eq_gradient_innerSupportFun_of_isOuterNormal (F.outer t ht i)]
  exact (K t).X_normal (ν t i)

theorem support_deriv (F : CurveMotion p T K X ν) (ht : t < T) (x : ℝ) :
    HasDerivAt (fun v => angular K v x) (-speed p (angular K t) x) t := by
  obtain ⟨i,hi⟩ := F.onto t ht (u x)
  have hs : DifferentiableAt ℝ (fun v => angular K v x) t :=
    ((F.smooth_support ht x).differentiableAt (by simp)).comp t (f := fun v => (v,x))
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have hm : IsLocalMin (fun v => angular K v x - ⟪X v i,(u x).val⟫) t := by
    have hc := F.contact ht i
    rw [hi] at hc
    change ∀ᶠ v in 𝓝 t, angular K t x - ⟪X t i,(u x).val⟫ ≤ angular K v x - ⟪X v i,(u x).val⟫
    filter_upwards [gt_mem_nhds ht] with v hv
    rw [hc,show angular K t x = (K t).h (u x) from rfl,sub_self,sub_nonneg]
    exact ConvexBody.inner_le_innerSupportFun _ (F.outer v hv i).mem
  have h := (F.velocity t ht i).inner ℝ (hasDerivAt_const t (u x).val)
  rw [F.contact ht i,hi,normalSpeed_eq,inner_zero_right,zero_add,real_inner_smul_left,
    real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,mul_one] at h
  exact hs.hasDerivAt.congr_deriv (sub_eq_zero.mp
    (hm.hasDerivAt_eq_zero (hs.hasDerivAt.fun_sub h)))

theorem flow (F : CurveMotion p T K X ν) : Flow p T (angular K) :=
  ⟨fun _ h => F.smooth_support h,fun _ h => (F.planar h).oval,fun _ h => F.support_deriv h⟩

/-- Lemma 2.1, from the velocity of the embedding in (1.1). -/
theorem lemma_2_1 (F : CurveMotion p T K X ν) (ht : t < T) (x : ℝ) :
    HasDerivAt (fun v => angular K v x) (-speed p (angular K t) x) t ∧
    HasDerivAt (fun v => r (angular K v) x) (-r (speed p (angular K t)) x) t :=
  ⟨F.support_deriv ht x, F.flow.radius_deriv ht x⟩

end CurveMotion
end CentroAffine
