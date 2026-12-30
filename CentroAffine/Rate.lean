import CentroAffine.Contraction

/-! # The rate of contraction for the classified solutions -/

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CentroAffine
set_option maxHeartbeats 1200000
variable {u f g : Profile} {p T t : ℝ} {s : Family}

namespace Flow

/-- At every normal the same power of the affine support is affine in time. -/
theorem contraction_rate (F : Flow p T s) (hp : 1 < p)
    (ht : t < T) (x : ℝ) :
    HasDerivAt (fun v => sigma (s v) x ^ (3*p/(p+2))) (-(4*p/(p+2))) t := by
  have hu := F.oval t ht
  have hz := hu.sigma_pos x
  have h₀ : dAff (s t) (sigma (s t)) = fun _ => 0 := by
    funext y
    rw [dAff,show sigma (s t) = fun _ => sigma (s t) 0 from funext (F.sigma_constant hp F.planar ht)]
    simp
  have h₁ : dAff (s t) (dAff (s t) (sigma (s t))) x = 0 := by rw [h₀]; simp [dAff]
  have hd := F.sigma_deriv ht x
  dsimp only at hd
  rw [h₁,h₀] at hd
  apply (hd.rpow_const (p := 3*p/(p+2)) (Or.inl hz.ne')).congr_deriv
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,
    zero_div,add_zero]
  have he : sigma (s t) x ^ (1-3*p/(p+2)) * sigma (s t) x ^ (3*p/(p+2)-1) = 1 := by
    rw [← rpow_add hz,show 1-3*p/(p+2)+(3*p/(p+2)-1) = 0 by ring,rpow_zero]
  linear_combination -(4*p/(p+2)) * he

theorem contraction_law (F : Flow p T s) (hp : 1 < p)
    {a : ℝ} (ha : a < T) (ht : t < T) (x : ℝ) :
    sigma (s t) x ^ (3*p/(p+2)) =
      sigma (s a) x ^ (3*p/(p+2)) - 4*p/(p+2) * (t-a) := by
  let f := fun v => sigma (s v) x ^ (3*p/(p+2)) + 4*p/(p+2) * v
  have hd (v : ℝ) (hv : v < T) : HasDerivAt f 0 v := by
    apply ((F.contraction_rate hp hv x).fun_add ((hasDerivAt_id' v).const_mul
      (4*p/(p+2)))).congr_deriv
    ring
  have he : f t = f a := isOpen_Iio.is_const_of_deriv_eq_zero isPreconnected_Iio
    (f := f) (fun v hv => (hd v hv).differentiableAt.differentiableWithinAt)
    (fun v hv => (hd v hv).deriv) ht ha
  dsimp only [f] at he
  linarith only [he]

end Flow
end CentroAffine
