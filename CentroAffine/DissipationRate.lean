import CentroAffine.Product
import CentroAffine.Scaling

/-! # The 2-affine perimeter, Lemma 3.7 -/

noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped ContDiff
namespace CentroAffine

set_option maxHeartbeats 1300000
variable {u : Profile} {p T t : ℝ} {s : Family}

theorem exponent_neg (hp : 1 < p) : exponent p < 0 := by
  unfold exponent
  rw [sub_neg,lt_div_iff₀ (by linarith : 0 < 2*(p+2))]
  linarith

theorem Oval.energy_nonneg (hu : Oval u) (b : ℝ) : 0 ≤ energy b u :=
  intervalIntegral.integral_nonneg (by positivity)
    (fun x _ => mul_nonneg (sq_nonneg _) (hu.ds_pos x).le)

theorem Oval.dissipation_nonneg (hu : Oval u) (p : ℝ) : 0 ≤ dissipation p u :=
  mul_nonneg (div_nonneg hu.area_pos.le (mul_nonneg (hu.omega_pos p).le
    (pow_nonneg (hu.omega_pos 2).le _))) (hu.energy_nonneg _)

/-- The square of the derivative of the power of σ in (3.9). -/
theorem Oval.energy_identity (hu : Oval u) (p : ℝ) :
    energy (exponent p) u = (exponent p)^2 *
      affInt u (fun x => sigma u x ^ (-(3*p/(p+2))-3/2) * dAff u (sigma u) x ^ 2) := by
  unfold energy
  rw [← aff_mul]
  congr 1
  funext x
  rw [hu.dAff_pow_sigma,mul_pow,mul_pow,
    ← Real.rpow_mul_natCast (hu.sigma_pos x).le,
    show (exponent p - 1) * (↑(2:ℕ):ℝ) = -(3*p/(p+2))-3/2 by
      unfold exponent
      push_cast
      rw [div_eq_mul_inv (3*p) (2*(p+2)),mul_inv_rev]
      ring]
  ring

namespace Flow

/-- At ℓ = 2 the first term in (3.3) vanishes. -/
theorem omega_two_deriv (F : Flow p T s) (ht : t < T) :
    HasDerivAt (fun v => omega 2 (s v))
      (9*p/(4*(p+2)) * affInt (s t) (fun x =>
        sigma (s t) x ^ (-(3*p/(p+2))-3/2) * dAff (s t) (sigma (s t)) x ^ 2)) t := by
  apply (F.omega_deriv ht 2 (by norm_num)).congr_deriv
  rw [sub_self, mul_zero, zero_div, zero_mul, zero_add,
    show 3*(2:ℝ)/(2+2) = 3/2 by norm_num,
    show 18*p*2/((2+2)^2*(p+2)) = 9*p/(4*(p+2)) by
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring]

end Flow

def rate (p : ℝ) := 9*p/(4*(p+2)) / (exponent p)^2

theorem rate_pos (hp : 1 < p) : 0 < rate p := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  exact div_pos (by positivity) (sq_pos_of_ne_zero (exponent_neg hp).ne)

namespace Flow

theorem omega_two_energy (F : Flow p T s) (hp : 1 < p) (ht : t < T) :
    HasDerivAt (fun v => omega 2 (s v)) (rate p * energy (exponent p) (s t)) t := by
  apply (F.omega_two_deriv ht).congr_deriv
  rw [(F.oval t ht).energy_identity,rate,← mul_assoc,div_mul_cancel₀ _
    (pow_ne_zero 2 (exponent_neg hp).ne)]

theorem omega_two_mono (F : Flow p T s) (hp : 1 < p) :
    MonotoneOn (fun t => omega 2 (s t)) (Iio T) := by
  apply mono_before
  intro t ht
  exact ⟨_,F.omega_two_energy hp ht,mul_nonneg (rate_pos hp).le ((F.oval t ht).energy_nonneg _)⟩

theorem energy_zero (F : Flow p T s) (hp : 1 < p) (ht : t < T)
    (hd : deriv (fun v => omega 2 (s v)) t = 0) : energy (exponent p) (s t) = 0 := by
  rw [(F.omega_two_energy hp ht).deriv] at hd
  exact (mul_eq_zero.mp hd).resolve_left (rate_pos hp).ne'

end Flow
end CentroAffine
