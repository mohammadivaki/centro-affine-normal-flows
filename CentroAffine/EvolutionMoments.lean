import CentroAffine.EvolutionVariation
import CentroAffine.EvolutionIntegral

/-! # Evolution of the moments of the affine support function

The same calculation applies to the area, the polar area, and the
affine perimeters. The boundary term vanishes by periodicity.
-/

noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped ContDiff
namespace CentroAffine

set_option maxHeartbeats 1500000

variable {u : Profile} {s : Family} {p T t : ℝ}

private def primitive (b : ℝ) (u : Profile) (x : ℝ) : ℝ :=
  sigma u x ^ b * dAff u (sigma u) x

private theorem primitive_deriv (hu : Oval u) (b x : ℝ) :
    deriv (primitive b u) x =
      (b * sigma u x ^ (b-1) * dAff u (sigma u) x ^ 2 +
        sigma u x ^ b * dAff u (dAff u (sigma u)) x) * ds u x := by
  have hd := (hu.angular_deriv (hu.pow_smooth b) x).fun_mul
    (hu.angular_deriv (hu.dAff_smooth hu.sigma_smooth) x)
  rw [show deriv (primitive b u) x = _ from hd.deriv,hu.dAff_pow_sigma]
  ring

private theorem primitive_smooth (hu : Oval u) (b : ℝ) : ContDiff ℝ ∞ (primitive b u) :=
  (hu.pow_smooth b).mul (hu.dAff_smooth hu.sigma_smooth)

private theorem primitive_zero (hu : Oval u) (b : ℝ) : integral (deriv (primitive b u)) = 0 := by
  have hd := contDiff_infty_iff_deriv.mp (primitive_smooth hu b)
  have he : Function.Periodic (primitive b u) π := by
    intro x
    simp only [primitive,hu.sigma_periodic x,hu.dAff_periodic hu.sigma_periodic x]
  have hper := period_two he 0
  rw [zero_add] at hper
  unfold integral
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => (hd.1 x).hasDerivAt) (hd.2.continuous.intervalIntegrable _ _),hper,sub_self]

private theorem density_deriv (F : Flow p T s) (ht : t < T) (b x : ℝ) :
    let u := s t
    let a := p/(p+2)
    let k := b-3*p/(p+2)
    HasDerivAt (fun v => sigma (s v) x ^ b * ds (s v) x)
      ((-(4*b+2)/3)*(sigma u x ^ k * ds u x) +
        a*(b+2)*(1-b)*(sigma u x ^ (k-1) * dAff u (sigma u) x ^ 2 * ds u x) +
        a*(b+2)*deriv (primitive k u) x) t := by
  have hu := F.oval t ht
  have hz := hu.sigma_pos x
  dsimp only
  apply (((F.sigma_deriv ht x).rpow_const (p := b) (Or.inl hz.ne')).fun_mul
    (F.ds_deriv ht x)).congr_deriv
  rw [primitive_deriv hu,Real.rpow_sub_one hz.ne',Real.rpow_sub_one hz.ne',
    show (1:ℝ)-3*p/(p+2) = 1+(-(3*p/(p+2))) by ring,
    show b-3*p/(p+2) = b+(-(3*p/(p+2))) by ring,
    Real.rpow_add hz, Real.rpow_add hz, Real.rpow_one]
  field_simp [hz.ne']
  ring

/-- Integrating the variation of the density and canceling the total derivative. -/
theorem Flow.moment_deriv (F : Flow p T s) (ht : t < T) (b : ℝ) :
    let u := s t
    let k := b-3*p/(p+2)
    HasDerivAt (fun v => affInt (s v) (fun x => sigma (s v) x ^ b))
      ((-(4*b+2)/3)*affInt u (fun x => sigma u x ^ k) +
        p/(p+2)*(b+2)*(1-b)*affInt u
          (fun x => sigma u x ^ (k-1) * dAff u (sigma u) x ^ 2)) t := by
  let u := s t
  let k := b-3*p/(p+2)
  let a := p/(p+2)
  let g : Profile := fun x => (-(4*b+2)/3)*(sigma u x ^ k * ds u x)
  let h : Profile := fun x =>
    a*(b+2)*(1-b)*(sigma u x ^ (k-1) * dAff u (sigma u) x ^ 2 * ds u x)
  let j : Profile := fun x => a*(b+2)*deriv (primitive k u) x
  have hu : Oval u := F.oval t ht
  have hg : Continuous g := continuous_const.mul
    ((hu.pow_smooth k).continuous.mul hu.ds_smooth.continuous)
  have hh : Continuous h := continuous_const.mul
    (((hu.pow_smooth (k-1)).continuous.mul
      ((hu.dAff_smooth hu.sigma_smooth).continuous.pow 2)).mul hu.ds_smooth.continuous)
  have hj : Continuous j := continuous_const.mul
    (contDiff_infty_iff_deriv.mp (primitive_smooth hu k)).2.continuous
  have hd : HasDerivAt (fun v => affInt (s v) (fun x => sigma (s v) x ^ b))
      (integral (fun x => g x + h x + j x)) t := by
    apply integral_deriv (f := fun v x => sigma (s v) x ^ b * ds (s v) x) ht
    · intro v hv x
      have hs := F.smooth v hv x
      have hr := smooth_r s v x hs
      have hrp := ((F.oval v hv).radius x).ne'
      have hσ := hs.mul (hr.rpow_const_of_ne (p := 1/3) hrp)
      exact (hσ.rpow_const_of_ne (p := b) ((F.oval v hv).sigma_pos x).ne').mul
        (hr.rpow_const_of_ne (p := 2/3) hrp)
    exact density_deriv F ht b
  apply hd.congr_deriv
  unfold integral
  dsimp only
  rw [intervalIntegral.integral_add (f := fun x => g x + h x) ((hg.add hh).intervalIntegrable _ _)
      (hj.intervalIntegrable _ _),
    intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hh.intervalIntegrable _ _)]
  dsimp only [g,h,j]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,show (∫ x in (0:ℝ)..2*π, deriv (primitive k u) x) = 0
      from primitive_zero hu k,mul_zero,add_zero]
  rfl

end CentroAffine
