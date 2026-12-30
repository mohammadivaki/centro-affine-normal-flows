import CentroAffine.Moments
import CentroAffine.Scaling

/-! # Oscillation estimates for the logarithm and powers of the affine support -/

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CentroAffine
set_option maxHeartbeats 1200000
variable {u f g : Profile} {p T t : ℝ} {s : Family}

theorem variation_bound (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f π)
    (x y : ℝ) : |f x - f y| ≤ integral (fun z => |deriv f z|) := by
  obtain ⟨z,hz,h⟩ := (period_two hp).exists_mem_Ico (by positivity) x y
  have hd := contDiff_infty_iff_deriv.mp hf
  have he : Function.Periodic (fun w => |deriv f w|) (2*π) :=
    fun w => congrArg abs (periodic_deriv (period_two hp) w)
  have he' := he.intervalIntegral_add_eq y 0
  rw [zero_add] at he'
  rw [h,← intervalIntegral.integral_deriv_eq_sub
    (fun w _ => hd.1 w) (hd.2.continuous.intervalIntegrable y z)]
  exact (intervalIntegral.abs_integral_le_integral_abs hz.1).trans
    ((intervalIntegral.integral_mono_interval le_rfl hz.1 hz.2.le
      (Eventually.of_forall fun w => abs_nonneg (deriv f w))
      (hd.2.continuous.abs.intervalIntegrable _ _)).trans_eq he')

theorem variation_weighted (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f π)
    (hg : Continuous g) (hg₀ : ∀ x, 0 < g x) (x y : ℝ) :
    (f x - f y)^2 ≤ integral g * integral (fun z => (deriv f z)^2 / g z) := by
  have hd := (contDiff_infty_iff_deriv.mp hf).2.continuous
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (variation_bound hf hp x y) 2).trans
    (int_cs hg hd.abs ((hd.pow 2).div hg fun z => (hg₀ z).ne') hg₀ ?_)
  intro z
  rw [sq_abs,mul_div_cancel₀ _ (hg₀ z).ne']

namespace Oval

theorem power_oscillation (hu : Oval u) (b x y : ℝ) :
    (sigma u x ^ b - sigma u y ^ b)^2 ≤ omega 1 u * energy b u := by
  let f := fun z => sigma u z ^ b
  have hper : Function.Periodic f π := fun z =>
    congrArg (fun w : ℝ => w ^ b) (hu.sigma_periodic z)
  have h := variation_weighted (hu.pow_smooth b) hper hu.ds_smooth.continuous hu.ds_pos x y
  have h₁ : omega 1 u = integral (ds u) := by
    rw [omega_one_eq]
    simp only [moment,affInt,Real.rpow_zero,one_mul]
  have h₂ : energy b u = integral (fun z => deriv f z ^ 2 / ds u z) := by
    unfold energy affInt
    congr 1
    funext z
    change (deriv f z / ds u z)^2 * ds u z = _
    field_simp [(hu.ds_pos z).ne']
  rw [h₁,h₂]
  exact h

theorem log_oscillation (hu : Oval u) (x y : ℝ) :
    (log (sigma u x) - log (sigma u y))^2 ≤
      2 * area u * affInt u (fun z => dAff u (sigma u) z ^ 2 / sigma u z ^ 3) := by
  let f := fun z => log (sigma u z)
  have hf : ContDiff ℝ ∞ f := hu.sigma_smooth.log fun z => (hu.sigma_pos z).ne'
  have hper : Function.Periodic f π := fun z => congrArg log (hu.sigma_periodic z)
  have h := variation_weighted hf hper (hu.sigma_smooth.continuous.mul hu.ds_smooth.continuous)
    (fun z => mul_pos (hu.sigma_pos z) (hu.ds_pos z)) x y
  have h₁ : 2 * area u = integral (fun z => sigma u z * ds u z) := by
    unfold area affInt
    ring
  have h₂ : affInt u (fun z => dAff u (sigma u) z ^ 2 / sigma u z ^ 3) =
      integral (fun z => deriv f z ^ 2 / (sigma u z * ds u z)) := by
    unfold affInt
    congr 1
    funext z
    have H := ((contDiff_infty_iff_deriv.mp hu.sigma_smooth).1 z).hasDerivAt.log
      (hu.sigma_pos z).ne'
    rw [show deriv f z = _ from H.deriv]
    dsimp only [dAff]
    field_simp [(hu.ds_pos z).ne', (hu.sigma_pos z).ne']
  rw [h₁,h₂]
  exact h

end Oval
end CentroAffine
