import CentroAffine.IsoperimetricMean
import CentroAffine.GeometrySantalo
import CentroAffine.GeometryWeak

/-! # The p-affine isoperimetric inequality (3.1)

In the origin-symmetric class the area product is bounded by the
Blaschke–Santaló inequality. Equality in the weighted mean inequality
forces the affine support function to be constant. The characterization
of ellipses follows from Petty's lemma.
-/

noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped ContDiff
namespace CentroAffine

set_option maxHeartbeats 1300000
variable {u : Profile} {p : ℝ}

private theorem area_power {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hp : 0 < p) :
    (2*A / (A/B) ^ (p/(p+2))) ^ (2+p) / A ^ (2-p) = 2 ^ (2+p) * (A*B)^p := by
  have hd : 0 < p+2 := by positivity
  have hd' := div_pos hA hB
  have he : p/(p+2)*(2+p) = p := by rw [add_comm 2,div_mul_cancel₀ _ hd.ne']
  rw [div_rpow (by positivity) (rpow_nonneg hd'.le _),
    ← rpow_mul hd'.le,he,mul_rpow (by norm_num) hA.le,
    div_rpow hA.le hB.le,mul_rpow hA.le hB.le,
    rpow_add hA 2 p,rpow_sub hA 2 p]
  have h₁ := rpow_pos_of_pos hA p
  have h₂ := rpow_pos_of_pos hB p
  have h₃ := rpow_pos_of_pos hA 2
  field_simp

private theorem area_power_bound (hu : Planar u) (hp : 0 < p) :
    (2*area u / (area u/polarArea u) ^ (p/(p+2))) ^ (2+p) / area u ^ (2-p) ≤
      2 ^ (2+p) * π ^ (2*p) := by
  rw [area_power hu.oval.area_pos hu.oval.polarArea_pos hp,rpow_mul pi_pos.le,rpow_two]
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow (mul_pos hu.oval.area_pos hu.oval.polarArea_pos).le hu.santalo hp.le)
    (by positivity)

/-- Equation (3.1) for the origin-symmetric bodies considered throughout the paper. -/
theorem Planar.isoperimetric (hu : Planar u) (hp : 1 < p) :
    isoRatio p u ≤ 2 ^ (2+p) * π ^ (2*p) := by
  have hp₀ := zero_lt_one.trans hp
  exact le_trans (div_le_div_of_nonneg_right
    (rpow_le_rpow (hu.oval.omega_pos p).le (hu.oval.affine_mean hp₀).1 (by positivity))
    (rpow_pos_of_pos hu.oval.area_pos (2-p)).le) (area_power_bound hu hp₀)

/-- Equality in (3.1) forces the affine support function to be constant. -/
theorem Planar.isoperimetric_constant (hu : Planar u) (hp : 1 < p)
    (he : isoRatio p u = 2 ^ (2+p) * π ^ (2*p)) :
    ∀ x, sigma u x = sigma u 0 := by
  have hp₀ := zero_lt_one.trans hp
  obtain ⟨hl,heq⟩ := hu.oval.affine_mean hp₀
  apply heq
  apply hl.eq_of_not_lt
  intro hlt
  have h := div_lt_div_of_pos_right (rpow_lt_rpow (hu.oval.omega_pos p).le
    hlt (by positivity : 0 < 2+p)) (rpow_pos_of_pos hu.oval.area_pos (2-p))
  exact he.not_lt (h.trans_le (area_power_bound hu hp₀))

/-- The equality case on p. 1193. -/
theorem Planar.isoperimetric_equality (hu : Planar u) (hp : 1 < p)
    (he : isoRatio p u = 2 ^ (2+p) * π ^ (2*p)) :
    ∀ A : UnifiedFlow.Polar.Body 1, u = A.h ∘ GaussFlow.Circle.u →
      GaussFlow.IsEllipsoid A.K :=
  hu.ellipse (hu.isoperimetric_constant hp he)

end CentroAffine
