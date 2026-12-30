import CentroAffine.RatioQuadratic
import CentroAffine.Product
import CentroAffine.Scaling

/-! # Lemma 3.4 for the p-affine isoperimetric ratio -/

noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped ContDiff
namespace CentroAffine

set_option maxHeartbeats 1300000
variable {u : Profile} {p T : ℝ} {s : Family}

/-- The ratio on p. 1193. -/
def isoRatio (p : ℝ) (u : Profile) := omega p u ^ (2+p) / area u ^ (2-p)

private def logRatio (p : ℝ) (u : Profile) :=
  (2+p)*log (omega p u) - (2-p)*log (area u)

private theorem cauchy_speed (hu : Oval u) (p : ℝ) :
    omega p u ^ 2 ≤ 2 * area u *
      integral (fun x => speed p u x ^ 2 * r u x / u x) := by
  have hc := (hu.speed_smooth p).continuous
  have h₁ : Continuous (fun x => u x * r u x) :=
    hu.smooth.continuous.mul hu.r_smooth.continuous
  have h₂ : Continuous (fun x => speed p u x * r u x) := hc.mul hu.r_smooth.continuous
  have h₃ : Continuous (fun x => speed p u x ^ 2 * r u x / u x) :=
    ((hc.pow 2).mul hu.r_smooth.continuous).div hu.smooth.continuous fun x => (hu.pos x).ne'
  rw [hu.omega_eq_speed,hu.area_eq,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply int_cs h₁ h₂ h₃ (fun x => mul_pos (hu.pos x) (hu.radius x))
  intro x
  exact le_of_eq (by field_simp [(hu.pos x).ne'])

private theorem variation_sign {A W X Y : ℝ} (hp : 1 < p) (hA : 0 < A) (hW : 0 < W)
    (hx : W^2 ≤ 2*A*X) (hy : 2*A*Y ≤ W^2) :
    0 ≤ (2+p)*(((3*p/(p+2)-1)*X + (p/(p+2)-1)*Y)/W) - (2-p)*(-W/A) := by
  have hd : 0 < p+2 := by linarith
  apply le_of_mul_le_mul_left _ (mul_pos hA hW)
  rw [mul_zero]
  have he : A*W*((2+p)*(((3*p/(p+2)-1)*X + (p/(p+2)-1)*Y)/W) - (2-p)*(-W/A)) =
      (p-1)*(2*A*X-W^2)+(W^2-2*A*Y) := by
    field_simp
    ring
  rw [he]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr hx))
    (sub_nonneg.mpr hy)

private theorem logRatio_mono (F : Flow p T s) (hp : 1 < p) :
    MonotoneOn (fun t => logRatio p (s t)) (Iio T) := by
  apply mono_before
  intro t ht
  have hu := F.oval t ht
  have hW := hu.omega_pos p
  have hA := hu.area_pos
  refine ⟨_,(((F.omega_speed_deriv ht).log hW.ne').const_mul (2+p)).fun_sub
    (((F.area_deriv ht).log hA.ne').const_mul (2-p)),?_⟩
  apply variation_sign hp hA hW (cauchy_speed hu p)
  rw [hu.omega_eq_speed]
  exact hu.mixed_test (hu.speed_smooth p) (hu.speed_periodic p)

private theorem ratio_pos (hu : Oval u) (p : ℝ) : 0 < isoRatio p u :=
  div_pos (rpow_pos_of_pos (hu.omega_pos p) _) (rpow_pos_of_pos hu.area_pos _)

private theorem log_isoRatio (hu : Oval u) (p : ℝ) : log (isoRatio p u) = logRatio p u := by
  rw [isoRatio,log_div (rpow_pos_of_pos (hu.omega_pos p) _).ne'
    (rpow_pos_of_pos hu.area_pos _).ne',log_rpow (hu.omega_pos p),log_rpow hu.area_pos]
  rfl

/-- Lemma 3.4. The p-affine isoperimetric ratio is nondecreasing. -/
theorem Flow.isoRatio_mono (F : Flow p T s) (hp : 1 < p) :
    MonotoneOn (fun t => isoRatio p (s t)) (Iio T) := by
  intro a ha b hb hab
  apply (log_le_log_iff (ratio_pos (F.oval a ha) p) (ratio_pos (F.oval b hb) p)).mp
  rw [log_isoRatio (F.oval a ha),log_isoRatio (F.oval b hb)]
  exact logRatio_mono F hp ha hb hab

private theorem normalized_log (hu : Oval u) (hp : 1 < p) :
    (2+p)*log (omega p (normalize u)) = logRatio p u + (2-p)*log π := by
  have hd : 0 < p+2 := by linarith
  change (2+p)*log (omega p (dilate (√(π / area u)) u)) = _
  rw [hu.omega_dilate hu.scale_pos,
    log_mul (rpow_pos_of_pos hu.scale_pos _).ne' (hu.omega_pos p).ne',
    log_rpow hu.scale_pos,log_sqrt (div_pos pi_pos hu.area_pos).le,
    log_div pi_pos.ne' hu.area_pos.ne',logRatio]
  field_simp
  ring

/-- In area π this is precisely the monotonicity needed in Corollary 3.10. -/
theorem Flow.omega_normal_mono (F : Flow p T s) (hp : 1 < p) :
    MonotoneOn (fun t => omega p (normalize (s t))) (Iio T) := by
  intro a ha b hb hab
  apply (log_le_log_iff ((F.oval a ha).normalized.omega_pos p)
    ((F.oval b hb).normalized.omega_pos p)).mp
  apply le_of_mul_le_mul_left _ (show 0 < 2+p by linarith)
  rw [normalized_log (F.oval a ha) hp,normalized_log (F.oval b hb) hp]
  exact add_le_add_left (logRatio_mono F hp ha hb hab) _

end CentroAffine
