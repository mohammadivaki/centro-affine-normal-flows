import CentroAffine.Regular

/-! # Area normalization in §3 -/

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CentroAffine
set_option maxHeartbeats 1200000
variable {u f g : Profile} {p T t : ℝ} {s : Family}

def dilate (c : ℝ) (u : Profile) : Profile := fun x => c * u x

def energy (b : ℝ) (u : Profile) : ℝ :=
  affInt u (fun x => (dAff u (fun y => sigma u y ^ b) x)^2)

def exponent (p : ℝ) := 1/4 - 3*p/(2*(p+2))

def dissipation (p : ℝ) (u : Profile) : ℝ :=
  area u / (omega p u * omega 2 u ^ 5) * energy (exponent p) u

theorem integral_const_mul (c : ℝ) (f : Profile) :
    integral (fun x => c * f x) = c * integral f :=
  intervalIntegral.integral_const_mul c f

theorem r_dilate (c : ℝ) (x : ℝ) : r (dilate c u) x = c * r u x := by
  unfold r dilate
  rw [deriv_const_mul_field',deriv_const_mul_field,mul_add]

namespace Oval
variable {c : ℝ}

theorem dilated (hu : Oval u) (hc : 0 < c) : Oval (dilate c u) where
  smooth := contDiff_const.mul hu.smooth
  pos x := mul_pos hc (hu.pos x)
  radius x := by rw [r_dilate]; exact mul_pos hc (hu.radius x)
  periodic x := by simp only [dilate,hu.periodic x]

theorem ds_dilate (hu : Oval u) (hc : 0 < c) (x : ℝ) :
    ds (dilate c u) x = c ^ (2/3:ℝ) * ds u x := by
  rw [ds, r_dilate, mul_rpow hc.le (hu.radius x).le, ds]

theorem sigma_dilate (hu : Oval u) (hc : 0 < c) (x : ℝ) :
    sigma (dilate c u) x = c ^ (4/3:ℝ) * sigma u x := by
  rw [sigma, r_dilate, mul_rpow hc.le (hu.radius x).le, dilate, sigma,
    show (4/3:ℝ) = 1/3+1 by norm_num,rpow_add_one hc.ne']
  ring

theorem area_dilate (hu : Oval u) (hc : 0 < c) :
    area (dilate c u) = c^2 * area u := by
  rw [(hu.dilated hc).area_eq, hu.area_eq]
  have h : (fun x => dilate c u x * r (dilate c u) x) =
      fun x => c^2 * (u x * r u x) := by
    funext x
    rw [r_dilate,dilate]
    ring
  rw [h,integral_const_mul]
  ring

theorem omega_dilate (hu : Oval u) (hc : 0 < c) (l : ℝ) :
    omega l (dilate c u) = c ^ (2 - 4*l/(l+2)) * omega l u := by
  unfold omega affInt
  rw [← integral_const_mul]
  congr 1
  funext x
  dsimp only
  rw [hu.sigma_dilate hc, hu.ds_dilate hc,
    mul_rpow (rpow_nonneg hc.le _) (hu.sigma_pos x).le, ← rpow_mul hc.le,
    show (2 - 4*l/(l+2)) = 4/3 * (1 - 3*l/(l+2)) + 2/3 by ring, rpow_add hc]
  ring

theorem omega_two_dilate (hu : Oval u) (hc : 0 < c) :
    omega 2 (dilate c u) = omega 2 u := by
  rw [hu.omega_dilate hc]
  norm_num

theorem energy_dilate (hu : Oval u) (hc : 0 < c) (b : ℝ) :
    energy b (dilate c u) = c ^ (8/3*b-2/3) * energy b u := by
  unfold energy affInt dAff
  rw [← integral_const_mul]
  have h : (fun x => sigma (dilate c u) x ^ b) =
      fun x => c ^ (4/3*b) * sigma u x ^ b := by
    funext x
    rw [hu.sigma_dilate hc,mul_rpow (rpow_nonneg hc.le _) (hu.sigma_pos x).le,rpow_mul hc.le]
  congr 1
  funext x
  dsimp only
  rw [h,deriv_const_mul_field,hu.ds_dilate hc,rpow_sub hc,
    show (8/3:ℝ)*b = 4/3*b*(↑(2:ℕ):ℝ) by push_cast; ring, rpow_mul_natCast hc.le]
  have h₁ := hu.ds_pos x
  have h₂ := rpow_pos_of_pos hc (2/3:ℝ)
  field_simp

theorem dissipation_dilate (hu : Oval u) (hc : 0 < c) (p : ℝ) :
    dissipation p (dilate c u) = dissipation p u := by
  unfold dissipation
  rw [hu.area_dilate hc,hu.omega_dilate hc,hu.omega_two_dilate hc,hu.energy_dilate hc,
    show 8/3*exponent p-2/3 = -(4*p/(p+2)) by unfold exponent; rw [div_eq_mul_inv (3*p),mul_inv_rev]; ring,
    rpow_neg hc.le,rpow_sub hc,rpow_two]
  have h := rpow_pos_of_pos hc (4*p/(p+2))
  have ho := hu.omega_pos p
  have h₂ := hu.omega_pos 2
  field_simp

theorem scale_pos (hu : Oval u) : 0 < √(π / area u) :=
  Real.sqrt_pos.mpr (div_pos pi_pos hu.area_pos)

theorem normalized (hu : Oval u) : Oval (normalize u) := hu.dilated hu.scale_pos

theorem area_normalize (hu : Oval u) : area (normalize u) = π := by
  change area (dilate _ u) = π
  rw [hu.area_dilate hu.scale_pos, Real.sq_sqrt (div_pos pi_pos hu.area_pos).le,
    div_mul_cancel₀ _ hu.area_pos.ne']

theorem omega_two_normalize (hu : Oval u) : omega 2 (normalize u) = omega 2 u :=
  hu.omega_two_dilate hu.scale_pos

theorem dissipation_normalize (hu : Oval u) (p : ℝ) :
    dissipation p (normalize u) = dissipation p u := hu.dissipation_dilate hu.scale_pos p

end Oval
end CentroAffine
