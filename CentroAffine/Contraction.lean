import CentroAffine.Ancient
import CentroAffine.AffineMotion
import CentroAffine.GeometryReconstruction

/-! # The contracting family in the theorem on p. 1190

Once the affine support is constant on each slice, (1.1) in Gauss
coordinates is a scalar dilation. The direction-independent factor
can be computed from the value of the support at angle zero.
-/

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CentroAffine
set_option maxHeartbeats 1200000
variable {u f g : Profile} {p T t : ℝ} {s : Family}

open scoped Pointwise
open UnifiedFlow.Polar (Body)
open CentroAffine.Geometry (Direction Space)

namespace Flow

theorem support_strictAnti (F : Flow p T s) (x : ℝ) :
    StrictAntiOn (fun t => s t x) (Iio T) := by
  apply strictAntiOn_of_deriv_neg (convex_Iio T)
  · intro t ht
    exact (F.eqn t ht x).continuousAt.continuousWithinAt
  intro t ht
  have ht' : t < T := interior_subset ht
  rw [(F.eqn t ht' x).deriv,(F.oval _ ht').speed_eq_sigma]
  exact neg_neg_of_pos (mul_pos ((F.oval _ ht').pos x)
    (rpow_pos_of_pos ((F.oval _ ht').sigma_pos x) _))

theorem shape_fixed (F : Flow p T s) (hp : 1 < p) (P : ∀ t < T, Planar (s t))
    {a : ℝ} (ha : a < T) (ht : t < T) (x : ℝ) :
    s t x = (s t 0 / s a 0) * s a x := by
  have hd (v : ℝ) (hv : v < T) : HasDerivAt (fun v => s v x / s v 0) 0 v := by
    have hu := F.oval v hv
    apply ((F.eqn v hv x).fun_div (F.eqn v hv 0) (hu.pos 0).ne').congr_deriv
    rw [hu.speed_eq_sigma,hu.speed_eq_sigma,F.sigma_constant hp P hv x]
    ring
  have h : s t x / s t 0 = s a x / s a 0 :=
    isOpen_Iio.is_const_of_deriv_eq_zero isPreconnected_Iio
      (f := fun v => s v x / s v 0)
      (fun v hv => (hd v hv).differentiableAt.differentiableWithinAt)
      (fun v hv => (hd v hv).deriv) ht ha
  rw [div_eq_div_iff ((F.oval _ ht).pos 0).ne' ((F.oval _ ha).pos 0).ne'] at h
  rw [div_mul_eq_mul_div,eq_div_iff ((F.oval _ ha).pos 0).ne']
  linarith only [h]

end Flow

/-- Each slice is a linear image of the unit disk about the origin.
Relative to any fixed slice the dilation factor is strictly decreasing. -/
def ContractingEllipses (K : ℝ → Body 1) (T : ℝ) : Prop :=
  (∀ t < T, GaussFlow.IsEllipsoid (K t).K) ∧
  ∀ a < T, ∃ c : ℝ → ℝ, c a = 1 ∧ StrictAntiOn c (Iio T) ∧
    ∀ t < T, 0 < c t ∧ (K t).K = c t • (K a).K

/-- The support equation alone also suffices to reconstruct the ellipses. -/
theorem Flow.scalar_classification (F : Flow p T s) (hp : 1 < p) (ht : t < T) :
    ∃ A : Body 1, GaussFlow.IsEllipsoid A.K ∧ s t = A.h ∘ GaussFlow.Circle.u := by
  obtain ⟨A,_,hA⟩ := F.planar t ht
  exact ⟨A,F.ellipse hp F.planar ht A hA,hA⟩

theorem classification {K : ℝ → Body 1} (hp : 1 < p)
    (F : Flow p T (angular K)) (P : ∀ t < T, Planar (angular K t)) :
    ContractingEllipses K T := by
  refine ⟨fun t ht => F.ellipse hp P ht (K t) rfl,fun a ha => ?_⟩
  let c := fun t => angular K t 0 / angular K a 0
  have ha₀ := (F.oval a ha).pos 0
  refine ⟨c,div_self ha₀.ne',?_,fun t ht => ?_⟩
  · intro t ht v hv htv
    exact div_lt_div_of_pos_right (F.support_strictAnti 0 ht hv htv) ha₀
  have hc : 0 < c t := div_pos ((F.oval t ht).pos 0) ha₀
  refine ⟨hc,?_⟩
  apply CurvatureImageIterations.ext_of_supportOnSphere_eq
  intro u
  obtain ⟨x,rfl⟩ := GaussFlow.Circle.surjective u
  change CurvatureImageIterations.supportFn _ _ = CurvatureImageIterations.supportFn _ _
  rw [CurvatureImageIterations.supportFn_smul_body _ hc.le,
    CurvatureImageIterations.supportFn_eq_innerSupportFun,
    CurvatureImageIterations.supportFn_eq_innerSupportFun]
  exact F.shape_fixed hp P ha ht x

/-- Classification in the affine parametrization (3.2). -/
theorem AffineMotion.contracting {K : ℝ → Body 1} {Θ : Family}
    (hp : 1 < p) (F : AffineMotion p T K Θ) : ContractingEllipses K T :=
  classification hp F.flow (fun _ ht => F.planar ht)

/-- The theorem of §1 for the geometric velocity in (1.1). -/
theorem CurveMotion.contracting {ι : Type*} {K : ℝ → Body 1} {X : ℝ → ι → Space}
    {ν : ℝ → ι → Direction} (hp : 1 < p) (F : CurveMotion p T K X ν) :
    ContractingEllipses K T := by
  obtain ⟨_,G,_⟩ := F.affine
  exact G.contracting hp

/-- The main theorem, starting with the smooth embeddings of the paper. -/
theorem main_theorem {K : ℝ → Body 1} {X : ℝ → C(Direction,Space)}
    {ν : ℝ → Direction → Direction} (hp : 1 < p) (F : EmbeddedMotion p T K X ν) :
    ContractingEllipses K T :=
  F.motion.contracting hp

end CentroAffine
