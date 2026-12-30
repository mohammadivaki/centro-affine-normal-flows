import CentroAffine.EvolutionGeometry

/-! # Evolution of the affine support function and of the length element -/

noncomputable section
open Real Set Filter Topology
open scoped ContDiff
namespace CentroAffine

set_option maxHeartbeats 1500000

variable {u : Profile} {s : Family} {p T t : ℝ}

/-- The time derivative in (3.2) of a quantity written in Gauss coordinates. -/
def material (p : ℝ) (s Q : Family) (t x : ℝ) : ℝ :=
  deriv (fun v => Q v x) t + dAff (s t) (Q t) x *
    dAff (s t) (fun y => sigma (s t) y ^ (1-3*p/(p+2))) x

namespace Flow

/-- Lemma 3.2(1) at fixed normal angle. -/
theorem sigma_deriv (F : Flow p T s) (ht : t < T) (x : ℝ) :
    let u := s t
    let z := sigma u
    HasDerivAt (fun v => sigma (s v) x)
      (z x ^ (1-3*p/(p+2)) * (-4/3 + p/(p+2)*(1-3*p/(p+2))*(dAff u z x)^2/z x +
        p/(p+2)*dAff u (dAff u z) x)) t := by
  dsimp only
  have hu := F.oval t ht
  have hr := (hu.radius x).ne'
  have hz := (hu.sigma_pos x).ne'
  apply ((F.eqn t ht x).fun_mul ((F.radius_deriv ht x).rpow_const
    (p := 1/3) (Or.inl hr))).congr_deriv
  rw [hu.speed_eq_sigma,hu.radius_speed,Real.rpow_sub_one hr,
    show (1:ℝ)-3*p/(p+2) = 1+(-(3*p/(p+2))) by ring,
    Real.rpow_add (hu.sigma_pos x),Real.rpow_one]
  have hw := (Real.rpow_pos_of_pos (hu.radius x) (1/3:ℝ)).ne'
  rw [show s t x = sigma (s t) x / r (s t) x ^ (1/3:ℝ) from (eq_div_iff hw).2 rfl]
  field_simp [hr,hz,hw]
  ring

/-- Lemma 3.2(1) in the affine parametrization. -/
theorem material_sigma (F : Flow p T s) (ht : t < T) (x : ℝ) :
    let u := s t
    let z := sigma u
    material p s (fun v => sigma (s v)) t x =
      z x ^ (1-3*p/(p+2)) * (-4/3 + (p/(p+2)+1)*(1-3*p/(p+2))*(dAff u z x)^2/z x +
        p/(p+2)*dAff u (dAff u z) x) := by
  have hu := F.oval t ht
  have hz := (hu.sigma_pos x).ne'
  dsimp only [material]
  rw [(F.sigma_deriv ht x).deriv,hu.dAff_pow_sigma,Real.rpow_sub_one hz]
  ring

theorem ds_deriv (F : Flow p T s) (ht : t < T) (x : ℝ) :
    let u := s t
    let z := sigma u
    let a := p/(p+2)
    HasDerivAt (fun v => ds (s v) x)
      (ds u x * z x ^ (-(3*p/(p+2))) *
        (-2/3 + 2*a*((1-3*a)*(dAff u z x)^2/z x + dAff u (dAff u z) x))) t := by
  dsimp only
  have hu := F.oval t ht
  have hr := (hu.radius x).ne'
  apply ((F.radius_deriv ht x).rpow_const (p := 2/3) (Or.inl hr)).congr_deriv
  rw [hu.radius_speed,Real.rpow_sub_one hr,ds]
  field_simp [hr]
  ring

end Flow
end CentroAffine
