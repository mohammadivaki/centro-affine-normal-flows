import CentroAffine.Regular
import CentroAffine.EvolutionMixed

/-! # Lemma 3.2 in the Gauss and affine parametrizations

Write the normal speed as the product of the support function with
a power of the affine support function. In the Gauss parametrization
the variation of the radius is obtained by differentiating this product.
-/

noncomputable section
open Real Set Filter Topology
open scoped ContDiff
namespace CentroAffine

set_option maxHeartbeats 1500000

variable {u g : Profile} {s : Family} {p T t : ℝ}

namespace Oval

theorem speed_eq_sigma (hu : Oval u) (p x : ℝ) :
    speed p u x = u x * sigma u x ^ (-(3*p/(p+2))) := by
  rw [speed,sigma,Real.mul_rpow (hu.pos x).le (Real.rpow_nonneg (hu.radius x).le _),
    ← Real.rpow_mul (hu.radius x).le,← mul_assoc]
  rw [show (1:ℝ)-3*p/(p+2) = 1+(-(3*p/(p+2))) by ring, Real.rpow_add (hu.pos x),
    Real.rpow_one, show (1/3:ℝ)*(-(3*p/(p+2))) = -(p/(p+2)) by ring]

theorem angular_deriv (hu : Oval u) (hg : ContDiff ℝ ∞ g) (x : ℝ) :
    HasDerivAt g (dAff u g x * ds u x) x := by
  rw [dAff,div_mul_cancel₀ _ (hu.ds_pos x).ne']
  exact ((contDiff_infty_iff_deriv.mp hg).1 x).hasDerivAt

theorem dAff_pow_sigma (hu : Oval u) (b x : ℝ) :
    dAff u (fun y => sigma u y ^ b) x =
      b * sigma u x ^ (b-1) * dAff u (sigma u) x := by
  have h := (hu.angular_deriv hu.sigma_smooth x).rpow_const
    (p := b) (Or.inl (hu.sigma_pos x).ne')
  rw [dAff,h.deriv]
  field_simp [(hu.ds_pos x).ne']

private theorem angular_second (hu : Oval u) (hg : ContDiff ℝ ∞ g) (x : ℝ) :
    deriv (deriv g) x = dAff u (dAff u g) x * ds u x ^ 2 +
      dAff u g x * deriv (ds u) x := by
  rw [show deriv g = fun y => dAff u g y * ds u y from
    funext fun y => (hu.angular_deriv hg y).deriv]
  rw [((hu.angular_deriv (hu.dAff_smooth hg) x).fun_mul
    ((contDiff_infty_iff_deriv.mp hu.ds_smooth).1 x).hasDerivAt).deriv]
  ring

private theorem radius_first (hu : Oval u) (x : ℝ) :
    2 * deriv u x * ds u x + u x * deriv (ds u) x =
      2 * r u x * dAff u (sigma u) x := by
  have hr := ((contDiff_infty_iff_deriv.mp hu.r_smooth).1 x).hasDerivAt
  have hx := (hu.radius x).ne'
  have hds := hr.rpow_const (p := 2/3) (Or.inl hx)
  have hz := ((contDiff_infty_iff_deriv.mp hu.smooth).1 x).hasDerivAt.fun_mul
    (hr.rpow_const (p := 1/3) (Or.inl hx))
  have he : ds u x ^ 2 = r u x * r u x ^ (1/3:ℝ) := by
    rw [ds,← Real.rpow_mul_natCast (hu.radius x).le, show (2/3:ℝ)*(↑(2:ℕ)) = 1+1/3 by norm_num,
      Real.rpow_add (hu.radius x),Real.rpow_one]
  rw [dAff,show deriv (sigma u) x = _ from hz.deriv,show deriv (ds u) x = _ from hds.deriv,
    Real.rpow_sub_one hx,Real.rpow_sub_one hx]
  change 2 * deriv u x * ds u x + u x * (deriv (r u) x * (2/3) * (ds u x / r u x)) =
    2 * r u x * ((deriv u x * r u x ^ (1/3:ℝ) +
    u x * (deriv (r u) x * (1/3) * (r u x ^ (1/3:ℝ) / r u x))) / ds u x)
  field_simp [(hu.ds_pos x).ne',hx]
  simp only [he]
  ring

private theorem radius_product (hu : Oval u) (hg : ContDiff ℝ ∞ g) (x : ℝ) :
    r (fun y => u y * g y) x = r u x *
      (g x + 2 * dAff u (sigma u) x * dAff u g x + sigma u x * dAff u (dAff u g) x) := by
  have huv := contDiff_infty_iff_deriv.mp hu.smooth
  have hgv := contDiff_infty_iff_deriv.mp hg
  have hprod : deriv (fun y => u y * g y) = fun y => deriv u y * g y + u y * deriv g y :=
    funext fun y => ((huv.1 y).hasDerivAt.fun_mul (hgv.1 y).hasDerivAt).deriv
  have hdu := ((contDiff_infty_iff_deriv.mp huv.2).1 x).hasDerivAt
  have hdg := ((contDiff_infty_iff_deriv.mp hgv.2).1 x).hasDerivAt
  have hsecond := ((hdu.fun_mul (hgv.1 x).hasDerivAt).fun_add
    ((huv.1 x).hasDerivAt.fun_mul hdg)).deriv
  have he : u x * ds u x ^ 2 = r u x * sigma u x := by
    rw [ds,sigma,← Real.rpow_mul_natCast (hu.radius x).le,
      show (2/3:ℝ)*(↑(2:ℕ)) = 1+1/3 by norm_num,Real.rpow_add (hu.radius x),Real.rpow_one]
    ring
  rw [r,hprod,hsecond,hu.angular_second hg x,(hu.angular_deriv hg x).deriv]
  have hd : deriv (deriv u) x + u x = r u x := rfl
  linear_combination dAff u g x * hu.radius_first x + dAff u (dAff u g) x * he +
    g x * hd

theorem dAff_pow_sigma_second (hu : Oval u) (b x : ℝ) :
    dAff u (dAff u (fun y => sigma u y ^ b)) x =
      b * (b-1) * sigma u x ^ (b-2) * dAff u (sigma u) x ^ 2 +
      b * sigma u x ^ (b-1) * dAff u (dAff u (sigma u)) x := by
  have h := ((hu.angular_deriv (hu.pow_smooth (b-1)) x).const_mul b).fun_mul
    (hu.angular_deriv (hu.dAff_smooth hu.sigma_smooth) x)
  rw [show dAff u (fun y => sigma u y ^ b) = _ from funext (hu.dAff_pow_sigma b),dAff,
      h.deriv,hu.dAff_pow_sigma, show b-1-1=b-2 by ring]
  field_simp [(hu.ds_pos x).ne']

theorem radius_speed (hu : Oval u) (p x : ℝ) :
    let a := p/(p+2)
    let z := sigma u
    r (speed p u) x = r u x * z x ^ (-(3*p/(p+2))) *
      (1 - 3*a*((1-3*a)*(dAff u z x)^2/z x + dAff u (dAff u z) x)) := by
  dsimp only
  have hz := (hu.sigma_pos x).ne'
  rw [show speed p u = _ from funext (hu.speed_eq_sigma p),
    hu.radius_product (hu.pow_smooth _) x,hu.dAff_pow_sigma_second,hu.dAff_pow_sigma,
    show -(3*p/(p+2))-2 = -(3*p/(p+2))-1-1 by ring]
  simp only [Real.rpow_sub_one hz]
  field_simp [hz]
  ring

end Oval
end CentroAffine
