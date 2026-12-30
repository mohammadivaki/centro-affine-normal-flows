import CentroAffine.Base

/-! # Smoothness, periodicity and positivity of the affine data -/

noncomputable section
open Real Set MeasureTheory
open scoped ContDiff
namespace CentroAffine

variable {u f : Profile}

theorem periodic_deriv {c : ℝ} (hf : Function.Periodic f c) :
    Function.Periodic (deriv f) c := by
  intro x
  rw [← deriv_comp_add_const, show (fun y => f (y + c)) = f from funext hf]

theorem period_two {f : Profile} (hf : Function.Periodic f π) :
    Function.Periodic f (2*π) := by
  simpa [two_mul] using hf.nsmul 2

theorem integral_pos (hf : Continuous f) (hp : ∀ x, 0 < f x) : 0 < integral f :=
  intervalIntegral.integral_pos (by positivity) hf.continuousOn
    (fun x _ => (hp x).le) ⟨0, ⟨le_rfl, by positivity⟩, hp 0⟩

namespace Oval

theorem r_smooth (hu : Oval u) : ContDiff ℝ ∞ (r u) :=
  (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hu.smooth).2).2.add hu.smooth

theorem r_periodic (hu : Oval u) : Function.Periodic (r u) π :=
  (periodic_deriv (periodic_deriv hu.periodic)).add hu.periodic

theorem sigma_smooth (hu : Oval u) : ContDiff ℝ ∞ (sigma u) :=
  hu.smooth.mul (hu.r_smooth.rpow contDiff_const fun x => (hu.radius x).ne')

theorem ds_smooth (hu : Oval u) : ContDiff ℝ ∞ (ds u) :=
  hu.r_smooth.rpow contDiff_const fun x => (hu.radius x).ne'

theorem speed_smooth (hu : Oval u) (p : ℝ) : ContDiff ℝ ∞ (speed p u) :=
  (hu.smooth.rpow contDiff_const fun x => (hu.pos x).ne').mul
    (hu.r_smooth.rpow contDiff_const fun x => (hu.radius x).ne')

theorem sigma_periodic (hu : Oval u) : Function.Periodic (sigma u) π := by
  intro x
  simp only [sigma,hu.periodic x,hu.r_periodic x]

theorem ds_periodic (hu : Oval u) : Function.Periodic (ds u) π := by
  intro x
  simp only [ds,hu.r_periodic x]

theorem speed_periodic (hu : Oval u) (p : ℝ) : Function.Periodic (speed p u) π := by
  intro x
  simp only [speed,hu.periodic x,hu.r_periodic x]

theorem sigma_pos (hu : Oval u) (x : ℝ) : 0 < sigma u x :=
  mul_pos (hu.pos x) (Real.rpow_pos_of_pos (hu.radius x) _)

theorem ds_pos (hu : Oval u) (x : ℝ) : 0 < ds u x := Real.rpow_pos_of_pos (hu.radius x) _

theorem dAff_smooth (hu : Oval u) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dAff u f) :=
  (contDiff_infty_iff_deriv.mp hf).2.div hu.ds_smooth fun x => (hu.ds_pos x).ne'

theorem dAff_periodic (hu : Oval u) (hf : Function.Periodic f π) :
    Function.Periodic (dAff u f) π := by
  intro x
  simp only [dAff,periodic_deriv hf x,hu.ds_periodic x]

theorem pow_smooth (hu : Oval u) (b : ℝ) : ContDiff ℝ ∞ (fun x => sigma u x ^ b) :=
  hu.sigma_smooth.rpow contDiff_const fun x => (hu.sigma_pos x).ne'

theorem affInt_pos (hu : Oval u) (hf : Continuous f) (hp : ∀ x, 0 < f x) :
    0 < affInt u f :=
  integral_pos (hf.mul hu.ds_smooth.continuous) fun x => mul_pos (hp x) (hu.ds_pos x)

theorem area_pos (hu : Oval u) : 0 < area u :=
  half_pos (hu.affInt_pos hu.sigma_smooth.continuous hu.sigma_pos)

theorem omega_pos (hu : Oval u) (l : ℝ) : 0 < omega l u :=
  hu.affInt_pos (hu.pow_smooth _).continuous fun x => Real.rpow_pos_of_pos (hu.sigma_pos x) _

theorem polarArea_pos (hu : Oval u) : 0 < polarArea u :=
  half_pos (integral_pos (continuous_const.div (hu.smooth.continuous.pow 2)
    fun x => pow_ne_zero 2 (hu.pos x).ne') fun x => one_div_pos.mpr (sq_pos_of_pos (hu.pos x)))

theorem sigma_mul_ds (hu : Oval u) (x : ℝ) : sigma u x * ds u x = u x * r u x := by
  rw [sigma,ds,mul_assoc,← Real.rpow_add (hu.radius x),
    show (1/3:ℝ) + 2/3 = 1 by norm_num,Real.rpow_one]

theorem area_eq (hu : Oval u) : area u = integral (fun x => u x * r u x) / 2 := by
  simp only [area,affInt,hu.sigma_mul_ds]

end Oval
end CentroAffine
