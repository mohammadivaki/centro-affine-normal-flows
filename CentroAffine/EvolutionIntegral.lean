import CentroAffine.EvolutionGeometry

/-! # First variation of integrals in Gauss coordinates -/

noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped ContDiff
namespace CentroAffine

set_option maxHeartbeats 1500000

variable {u : Profile} {s : Family} {p T t : ℝ}

/-- Differentiation of a smooth family of integrals over the full circle. -/
theorem integral_deriv {f : Family} {g : Profile} (ht : t < T)
    (hf : ∀ a < T, ∀ x, ContDiffAt ℝ ∞ f.uncurry (a,x))
    (hg : ∀ x, HasDerivAt (fun v => f v x) (g x) t) :
    HasDerivAt (fun v => integral (f v)) (integral g) t := by
  have hd : ContDiffOn ℝ 1 f.uncurry (Iio T ×ˢ uIcc 0 (2*π)) :=
    fun z hz => ((hf z.1 hz.1 z.2).of_le (by simp)).contDiffWithinAt
  have h := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (f := f) (Iio_mem_nhds ht) hd).hasDerivAt
  have he (x : ℝ) : fderiv ℝ (fun v => f v x) t =
      g x • (ContinuousLinearMap.id ℝ ℝ) := by
    ext
    rw [fderiv_eq_smul_deriv,(hg x).deriv]
    simp [mul_comm]
  simp only [he, intervalIntegral.integral_smul_const] at h
  apply h.congr_deriv
  change integral g * 1 = integral g
  exact mul_one _

theorem Oval.omega_eq_speed (hu : Oval u) (p : ℝ) :
    omega p u = integral (fun x => speed p u x * r u x) := by
  unfold omega affInt
  congr 1
  funext x
  dsimp only
  rw [hu.speed_eq_sigma,show (1:ℝ)-3*p/(p+2) = 1+(-(3*p/(p+2))) by ring,
    Real.rpow_add (hu.sigma_pos x),Real.rpow_one,mul_right_comm,hu.sigma_mul_ds]
  ring

theorem Oval.r_speed_smooth (hu : Oval u) (p : ℝ) : ContDiff ℝ ∞ (r (speed p u)) :=
  (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp
    (hu.speed_smooth p)).2).2.add (hu.speed_smooth p)

theorem Flow.omega_speed_deriv (F : Flow p T s) (ht : t < T) :
    let u := s t
    let v := speed p u
    HasDerivAt (fun a => omega p (s a))
      ((3*p/(p+2)-1) * integral (fun x => v x ^ 2 * r u x / u x) +
        (p/(p+2)-1) * integral (fun x => v x * r v x)) t := by
  let u := s t
  let v := speed p u
  have hu : Oval u := F.oval t ht
  have h₁ : Continuous (fun x => (3*p/(p+2)-1) * (v x ^ 2 * r u x / u x)) :=
    continuous_const.mul ((((hu.speed_smooth p).continuous.pow 2).mul hu.r_smooth.continuous).div
      hu.smooth.continuous fun x => (hu.pos x).ne')
  have h₂ : Continuous (fun x => (p/(p+2)-1) * (v x * r v x)) :=
    continuous_const.mul ((hu.speed_smooth p).continuous.mul (hu.r_speed_smooth p).continuous)
  have he : (fun a => omega p (s a)) =ᶠ[𝓝 t]
      fun a => integral (fun x => speed p (s a) x * r (s a) x) := by
    filter_upwards [Iio_mem_nhds ht] with a ha using (F.oval a ha).omega_eq_speed p
  apply he.hasDerivAt_iff.mpr
  have hd : HasDerivAt (fun a => integral (fun x => speed p (s a) x * r (s a) x))
      (integral (fun x => (3*p/(p+2)-1) * (v x ^ 2 * r u x / u x) +
        (p/(p+2)-1) * (v x * r v x))) t := by
    apply integral_deriv (f := fun a x => speed p (s a) x * r (s a) x) ht
    · intro a ha x
      exact (smooth_speed p s a x (F.smooth a ha x) ((F.oval a ha).pos x)
        ((F.oval a ha).radius x)).mul (smooth_r s a x (F.smooth a ha x))
    intro x
    have hs := (hu.pos x).ne'
    have hr := (hu.radius x).ne'
    have d₁ := (F.eqn t ht x).rpow_const (p := 1-3*p/(p+2)) (Or.inl hs)
    have d₂ := (F.radius_deriv ht x).rpow_const (p := -(p/(p+2))) (Or.inl hr)
    apply ((d₁.fun_mul d₂).fun_mul (F.radius_deriv ht x)).congr_deriv
    dsimp only [v,u,speed] at *
    rw [Real.rpow_sub_one hs, Real.rpow_sub_one hr]
    field_simp [hs,hr]
    ring
  apply hd.congr_deriv
  unfold integral
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

end CentroAffine
