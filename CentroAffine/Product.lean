import CentroAffine.Moments
import CentroAffine.Evolution

/-! # Lemma 3.4 for the area product -/

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CentroAffine
set_option maxHeartbeats 1200000
variable {u f g : Profile} {p T t : ℝ} {s : Family}

theorem mono_before {f : ℝ → ℝ}
    (h : ∀ t < T, ∃ d : ℝ, HasDerivAt f d t ∧ 0 ≤ d) :
    MonotoneOn f (Iio T) := by
  apply monotoneOn_of_deriv_nonneg (convex_Iio T)
  · intro x hx
    exact (h x hx).choose_spec.1.continuousAt.continuousWithinAt
  · intro x hx
    exact (h x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt
  · intro x hx
    obtain ⟨d,hd,h₀⟩ := h x (interior_subset hx)
    rwa [hd.deriv]

private theorem same_order {z d : ℝ} (hz : 0 < z) (hd : 0 < d) (hp : 0 < p) :
    d * z ^ (1-3*p/(p+2)) + d ^ (p/(p+2)) * z ^ (-(2:ℝ)) ≤
      z ^ (-2-3*p/(p+2)) + (d ^ (p/(p+2))*d)*z := by
  let k := p/(p+2)
  have hk : 0 < k := by unfold k; positivity
  have ha := rpow_pos_of_pos hz (-3:ℝ)
  have h : 0 ≤ ((z ^ (-3:ℝ)) ^ k - d ^ k) * (z ^ (-3:ℝ) - d) := by
    rcases le_total d (z ^ (-3:ℝ)) with h|h
    · exact mul_nonneg (sub_nonneg.mpr (rpow_le_rpow hd.le h hk.le)) (sub_nonneg.mpr h)
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (rpow_le_rpow ha.le h hk.le)) (sub_nonpos.mpr h)
  have h₁ : z ^ (1-3*p/(p+2)) = z * (z ^ (-3:ℝ)) ^ k := by
    rw [← rpow_mul hz.le,show 1-3*p/(p+2) = 1 + (-3)*k by unfold k; ring,
      rpow_add hz,rpow_one]
  have h₂ : z ^ (-(2:ℝ)) = z * z ^ (-3:ℝ) := by
    rw [show -(2:ℝ) = 1 + -3 by norm_num,rpow_add hz,rpow_one]
  have h₃ : z ^ (-2-3*p/(p+2)) = z ^ (1-3*p/(p+2)) * z ^ (-3:ℝ) := by
    rw [← rpow_add hz]
    congr 1
    ring
  rw [h₃,h₁,h₂]
  change d * _ + d ^ k * _ ≤ _ + (d ^ k * d) * z
  linarith only [mul_nonneg hz.le h]

theorem Oval.product_estimate (hu : Oval u) (hp : 0 < p) :
    omega p u * polarArea u ≤ area u * moment u (-2-3*p/(p+2)) := by
  let d := polarArea u / area u
  have hd : 0 < d := div_pos hu.polarArea_pos hu.area_pos
  let c := d ^ (p/(p+2))
  have h := hu.aff_mono
    (f := fun x => d * sigma u x ^ (1-3*p/(p+2)) + c * sigma u x ^ (-(2:ℝ)))
    (g := fun x => sigma u x ^ (-2-3*p/(p+2)) + (c*d) * sigma u x)
    ((continuous_const.mul (hu.pow_smooth _).continuous).add
      (continuous_const.mul (hu.pow_smooth _).continuous))
    ((hu.pow_smooth _).continuous.add (continuous_const.mul hu.sigma_smooth.continuous))
    (fun x => same_order (hu.sigma_pos x) hd hp)
  rw [hu.aff_add (f := fun x => d * sigma u x ^ (1-3*p/(p+2)))
      (g := fun x => c * sigma u x ^ (-(2:ℝ)))
      (continuous_const.mul (hu.pow_smooth _).continuous)
      (continuous_const.mul (hu.pow_smooth _).continuous),
    hu.aff_add (f := fun x => sigma u x ^ (-2-3*p/(p+2)))
      (g := fun x => (c*d) * sigma u x)
      (hu.pow_smooth _).continuous (continuous_const.mul hu.sigma_smooth.continuous),
    aff_mul,aff_mul,aff_mul] at h
  change d * omega p u + c * moment u (-2) ≤ moment u (-2-3*p/(p+2)) + c*d * affInt u (sigma u) at h
  rw [hu.moment_neg_two,show affInt u (sigma u) = 2 * area u by unfold area; ring] at h
  have he : d * area u = polarArea u := div_mul_cancel₀ _ hu.area_pos.ne'
  rw [show c*d*(2 * area u) = c*(2*polarArea u) by rw [← he]; ring] at h
  have h' := le_of_add_le_add_right h
  calc
    _ = area u * (d * omega p u) := by rw [← he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h' hu.area_pos.le

theorem Flow.area_product_mono (F : Flow p T s) (hp : 0 < p) :
    MonotoneOn (fun t => area (s t) * polarArea (s t)) (Iio T) := by
  apply mono_before
  intro t ht
  refine ⟨_,(F.area_deriv ht).fun_mul (F.polarArea_deriv ht),?_⟩
  have h := (F.oval t ht).product_estimate hp
  unfold moment at h
  linarith only [h]

end CentroAffine
