import CentroAffine.EvolutionMoments

/-! # The variations of area and affine perimeter, Lemmas 3.2 and 3.3 -/

noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped ContDiff
namespace CentroAffine

set_option maxHeartbeats 1500000

variable {u : Profile} {s : Family} {p T t : ℝ}

theorem Oval.sigma_sq (hu : Oval u) (x : ℝ) : sigma u x ^ 2 = u x ^ 2 * ds u x := by
  rw [sigma,mul_pow,← Real.rpow_mul_natCast (hu.radius x).le,ds]
  norm_num

theorem Oval.polarArea_eq (hu : Oval u) :
    polarArea u = affInt u (fun x => sigma u x ^ (-(2:ℝ))) / 2 := by
  unfold polarArea affInt
  suffices (fun x => 1 / u x ^ 2) = (fun x => sigma u x ^ (-(2:ℝ)) * ds u x) by rw [this]
  funext x
  rw [Real.rpow_neg (hu.sigma_pos x).le, Real.rpow_two, hu.sigma_sq]
  field_simp [(hu.ds_pos x).ne',(hu.pos x).ne']

namespace Flow

/-- Lemma 3.2(2), the area decreases at the rate of the affine perimeter. -/
theorem area_deriv (F : Flow p T s) (ht : t < T) :
    HasDerivAt (fun v => area (s v)) (-omega p (s t)) t := by
  have hd := (F.moment_deriv ht 1).div_const 2
  simp only [Real.rpow_one, sub_self, mul_zero, zero_mul, add_zero] at hd
  apply hd.congr_deriv
  unfold omega
  ring

theorem polarArea_deriv (F : Flow p T s) (ht : t < T) :
    HasDerivAt (fun v => polarArea (s v))
      (affInt (s t) (fun x => sigma (s t) x ^ (-2-3*p/(p+2)))) t := by
  have he : (fun v => polarArea (s v)) =ᶠ[𝓝 t]
      fun v => affInt (s v) (fun x => sigma (s v) x ^ (-(2:ℝ))) / 2 := by
    filter_upwards [Iio_mem_nhds ht] with v hv using (F.oval v hv).polarArea_eq
  apply he.hasDerivAt_iff.mpr
  apply ((F.moment_deriv ht (-2)).div_const 2).congr_deriv
  ring

/-- Equation (3.3) of Lemma 3.3. We allow ℓ > −2. -/
theorem omega_deriv (F : Flow p T s) (ht : t < T) (l : ℝ) (hl : 0 < l+2) :
    let u := s t
    let z := sigma u
    HasDerivAt (fun v => omega l (s v))
      (2*(l-2)/(l+2) * affInt u (fun x => z x ^ (1-3*p/(p+2)-3*l/(l+2))) +
        18*p*l/((l+2)^2*(p+2)) * affInt u (fun x =>
          z x ^ (-(3*p/(p+2))-3*l/(l+2)) * dAff u z x ^ 2)) t := by
  dsimp only
  apply (F.moment_deriv ht (1-3*l/(l+2))).congr_deriv
  have h₁ : -(4*(1-3*l/(l+2))+2)/3 = 2*(l-2)/(l+2) := by
    field_simp
    ring
  have h₂ : p/(p+2)*(1-3*l/(l+2)+2)*(1-(1-3*l/(l+2))) =
      18*p*l/((l+2)^2*(p+2)) := by
    have he : (1-3*l/(l+2)+2)*(1-(1-3*l/(l+2))) = 18*l/(l+2)^2 := by
      field_simp
      ring
    rw [mul_assoc, he, div_mul_div_comm]
    ring
  rw [h₁,h₂,show (1-3*l/(l+2)-3*p/(p+2))-1 = -(3*p/(p+2))-3*l/(l+2) by ring,
    show 1-3*l/(l+2)-3*p/(p+2) = 1-3*p/(p+2)-3*l/(l+2) by ring]

end Flow
end CentroAffine
