import CentroAffine.CurveGeometry
import CentroAffine.CurveMotion
import CentroAffine.EvolutionAngle

/-! # The change of parametrization on p. 1193

An angular displacement with velocity (σ^(1−3p/(p+2)))_s / (ds/dθ)
adds precisely the tangential component of the affine normal velocity.
-/

noncomputable section
open Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open UnifiedFlow.Polar (Body)
open GaussFlow.Circle (u tangent du dtangent)
namespace CentroAffine.Curve
open CentroAffine.Geometry (Direction Space support)
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {p t T : ℝ} {h : Profile} {s : Family} {θ : ℝ → ℝ}

def factor (p : ℝ) (h : Profile) (x : ℝ) := sigma h x ^ (1-3*p/(p+2))

theorem factor_eq (hh : Oval h) (p x : ℝ) :
    factor p h x = speed p h x * root h x := by
  rw [factor,hh.speed_eq_sigma,show 1-3*p/(p+2)=1+(-(3*p/(p+2))) by ring,
    Real.rpow_add (hh.sigma_pos x),Real.rpow_one]
  rw [show sigma h x = h x * root h x from rfl]
  ring

theorem factor_deriv (hh : Oval h) (p x : ℝ) :
    deriv (factor p h) x = deriv (speed p h) x * root h x +
      speed p h x * deriv (root h) x := by
  rw [show factor p h = _ from funext (factor_eq hh p)]
  exact ((((contDiff_infty_iff_deriv.mp (hh.speed_smooth p)).1 x).hasDerivAt).fun_mul
    (((contDiff_infty_iff_deriv.mp (root_smooth hh)).1 x).hasDerivAt)).deriv

theorem angleRate_eq (hh : Oval h) (p x : ℝ) :
    dAff h (factor p h) x / ds h x * r h x = deriv (speed p h) x +
      speed p h x / root h x * deriv (root h) x := by
  rw [dAff,factor_deriv hh, ← root_cube hh x, ← root_sq hh x]
  field_simp [(root_pos hh x).ne']

theorem affine_velocity (hh : Oval h) (p x : ℝ) :
    factor p h x • normal h x =
      (-speed p h x) • (u x).val +
      (speed p h x / root h x * deriv (root h) x) • (tangent x).val := by
  have he : factor p h x * (ds h x)⁻¹ = speed p h x / root h x := by
    rw [factor_eq hh, ← root_sq hh x]
    field_simp [(root_pos hh x).ne']
  rw [affine_normal hh,smul_smul,he,smul_add,smul_smul,smul_smul,
    div_mul_cancel₀ _ (root_pos hh x).ne',smul_neg,neg_smul]

theorem normal_component (hh : Oval h) (p x : ℝ) :
    ⟪factor p h x • normal h x, (u x).val⟫ = -speed p h x := by
  rw [affine_velocity hh,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_comm (u x).val (tangent x).val,GaussFlow.Circle.orthogonal,
    real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,mul_one,mul_zero,add_zero]

theorem γ_time (F : Flow p T s) (ht : t < T) (x : ℝ) :
    HasDerivAt (fun v => γ (s v) x)
      ((-speed p (s t) x) • (u x).val +
        (-deriv (speed p (s t)) x) • (tangent x).val) t := by
  have h := smooth_deriv s t x (F.smooth t ht x)
  have hd : DifferentiableAt ℝ (fun v => deriv (s v) x) t :=
    (h.differentiableAt (by simp)).comp t (f := fun v => (v,x))
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have hd' := hd.hasDerivAt
  rw [mixed_deriv s t x (F.smooth t ht x),
    show (fun y => deriv (fun v => s v y) t) = -speed p (s t) from
      funext fun y => (F.eqn t ht y).deriv, deriv.neg] at hd'
  exact ((F.eqn t ht x).smul_const _).fun_add (hd'.smul_const _)

theorem γ_drift (F : Flow p T s) (ht : t < T) (x : ℝ) :
    deriv (fun v => γ (s v) x) t +
      (dAff (s t) (factor p (s t)) x / ds (s t) x) • deriv (γ (s t)) x =
      factor p (s t) x • normal (s t) x := by
  have h := F.oval t ht
  rw [(γ_time F ht x).deriv,(γ_deriv h x).deriv,smul_smul,angleRate_eq h,affine_velocity h]
  module

theorem γ_smooth (F : Flow p T s) (ht : t < T) (x : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun v => γ (s v))) (t,x) := by
  have hn : ContDiff ℝ ∞ (fun y => (u y).val) := GaussFlow.Circle.smooth_u
  have hτ : ContDiff ℝ ∞ (fun y => (tangent y).val) := by
    have hc := (contDiff_infty_iff_deriv.mp hn).2
    rw [show deriv (fun y => (u y).val) = fun y => (tangent y).val from
      funext fun y => (du y).deriv] at hc
    exact hc
  exact ((F.smooth t ht x).smul (hn.contDiffAt.comp (f := Prod.snd) (t,x)
    contDiffAt_snd)).add ((smooth_deriv s t x (F.smooth t ht x)).smul
      (hτ.contDiffAt.comp (f := Prod.snd) (t,x) contDiffAt_snd))

/-- The angular change of variables yields precisely (3.2). -/
theorem affine_equation (F : Flow p T s) (ht : t < T)
    (hθ : HasDerivAt θ (angleRate p (s t) (θ t)) t) :
    HasDerivAt (fun v => γ (s v) (θ v))
      (factor p (s t) (θ t) • normal (s t) (θ t)) t :=
  (angle_deriv (G := fun v => γ (s v))
    ((γ_smooth F ht (θ t)).differentiableAt (by simp)) hθ).congr_deriv
      (γ_drift F ht (θ t))

end CentroAffine.Curve
