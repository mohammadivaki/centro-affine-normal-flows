import CentroAffine.Moments

/-! # The mixed area inequality for smooth π-periodic functions

In Lemma 3.4 the normal speed need not be a support function. We prove
the quadratic form inequality on arbitrary smooth test functions. After
subtracting a multiple of the support function the test function vanishes
at 0 and π. The interval estimate follows by completing a square.
-/

noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped ContDiff
namespace CentroAffine

set_option maxHeartbeats 1300000
variable {u v g : Profile}

private theorem radius_cont (hg : ContDiff ℝ ∞ g) : Continuous (r g) :=
  ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hg).2).2.add hg).continuous

private theorem radius_period (hg : Function.Periodic g π) : Function.Periodic (r g) π :=
  (periodic_deriv (periodic_deriv hg)).add hg

private def slope (a x : ℝ) :=
  a * cos (a*x + (1-a)*π/2) / sin (a*x + (1-a)*π/2)

private theorem slope_aux (a s c : ℝ) (hs : s ≠ 0) :
    (a * (-s * a) * s - a*c*(c*a)) / s^2 = -a^2 - (a*c/s)^2 := by
  field_simp [hs]

private theorem slope_deriv {a x : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hx : x ∈ uIcc 0 π) :
    HasDerivAt (slope a) (-a^2 - (slope a x)^2) x := by
  rw [uIcc_of_le pi_pos.le] at hx
  have h₀ := mul_pos (sub_pos.mpr ha.2) pi_pos
  have hs : 0 < sin (a*x+(1-a)*π/2) := by
    apply sin_pos_of_pos_of_lt_pi
    · linarith only [mul_nonneg ha.1.le hx.1,h₀]
    · linarith only [mul_le_mul_of_nonneg_left hx.2 ha.1.le,h₀]
  have h : HasDerivAt (fun y => a*y+(1-a)*π/2) a x := by
    simpa using ((hasDerivAt_id' x).const_mul a).add_const ((1-a)*π/2)
  apply ((h.cos.const_mul a).fun_div h.sin hs.ne').congr_deriv
  exact slope_aux a _ _ hs.ne'

private theorem dirichlet_approx (hg : ContDiff ℝ ∞ g) (h₀ : g 0 = 0) (hπ : g π = 0)
    {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    (∫ x in (0:ℝ)..π, g x * r g x) - (1-a^2) * (∫ x in (0:ℝ)..π, g x ^ 2) ≤ 0 := by
  let f : Profile := fun x => g x * (deriv g x - slope a x * g x)
  let h : Profile := fun x => g x * r g x - (1-a^2)*g x ^ 2
  let j : Profile := fun x => h x + (deriv g x - slope a x * g x)^2
  have hg' := contDiff_infty_iff_deriv.mp hg
  have hdg := contDiff_infty_iff_deriv.mp hg'.2
  have hj (x) (hx : x ∈ uIcc 0 π) : HasDerivAt f (j x) x := by
    have d := (hg'.1 x).hasDerivAt
    apply (d.fun_mul ((hdg.1 x).hasDerivAt.fun_sub
      ((slope_deriv ha hx).fun_mul d))).congr_deriv
    dsimp only [j,h,r]
    ring
  have h₁ : Continuous (fun x => g x * r g x) := hg.continuous.mul (radius_cont hg)
  have h₂ : Continuous (fun x => (1-a^2) * g x ^ 2) := continuous_const.mul (hg.continuous.pow 2)
  have hh : Continuous h := h₁.sub h₂
  have hs : ContinuousOn (slope a) (uIcc 0 π) :=
    fun x hx => (slope_deriv ha hx).continuousAt.continuousWithinAt
  have hc : ContinuousOn j (uIcc 0 π) :=
    hh.continuousOn.add ((hg'.2.continuous.continuousOn.sub
      (hs.mul hg.continuous.continuousOn)).pow 2)
  have hle : (∫ x in (0:ℝ)..π, h x) ≤ ∫ x in (0:ℝ)..π, j x :=
    intervalIntegral.integral_mono_on pi_pos.le (hh.intervalIntegrable _ _)
      hc.intervalIntegrable fun x _ => le_add_of_nonneg_right (sq_nonneg _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hj hc.intervalIntegrable] at hle
  simpa only [h,intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,f,h₀,hπ,zero_mul,sub_zero] using hle

private theorem dirichlet (hg : ContDiff ℝ ∞ g) (hp : Function.Periodic g π) (h₀ : g 0 = 0) :
    integral (fun x => g x * r g x) ≤ 0 := by
  have hπ : g π = 0 := by simpa [h₀] using hp 0
  let J := ∫ x in (0:ℝ)..π, g x * r g x
  let I := ∫ x in (0:ℝ)..π, g x ^ 2
  have hc : Continuous (fun a : ℝ => J - (1-a^2)*I) := by fun_prop
  have hd : J - (1-(1:ℝ)^2)*I ≤ 0 := by
    apply le_of_tendsto (hc.continuousAt.continuousWithinAt
      (s := Iio 1) (x := 1))
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with a ha using dirichlet_approx hg h₀ hπ ha
  have he := (hp.mul (radius_period hp)).intervalIntegral_add_eq_add 0 π
    (hg.continuous.mul (radius_cont hg)).intervalIntegrable
  have he' : integral (fun x => g x * r g x) = J + J := by
    unfold integral
    rw [two_mul,← zero_add π]
    simpa only [zero_add,Pi.mul_apply,J] using he
  rw [he']
  linarith

private theorem reciprocity (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (pu : Function.Periodic u π) (pv : Function.Periodic v π) :
    integral (fun x => u x * r v x) = integral (fun x => v x * r u x) := by
  have hu' := contDiff_infty_iff_deriv.mp hu
  have hv' := contDiff_infty_iff_deriv.mp hv
  have h₁ : Continuous (fun x => u x * r v x) := hu.continuous.mul (radius_cont hv)
  have h₂ : Continuous (fun x => v x * r u x) := hv.continuous.mul (radius_cont hu)
  let f := fun x => u x * deriv v x - v x * deriv u x
  have he : Function.Periodic f π := by
    intro x
    simp only [f,pu x,pv x,periodic_deriv pu x,periodic_deriv pv x]
  have hd (x) (_ : x ∈ uIcc 0 (2*π)) : HasDerivAt f (u x * r v x - v x * r u x) x := by
    have d₁ := ((contDiff_infty_iff_deriv.mp hu'.2).1 x).hasDerivAt
    have d₂ := ((contDiff_infty_iff_deriv.mp hv'.2).1 x).hasDerivAt
    apply (((hu'.1 x).hasDerivAt.fun_mul d₂).fun_sub
      ((hv'.1 x).hasDerivAt.fun_mul d₁)).congr_deriv
    unfold r
    ring
  have hp := period_two he 0
  rw [zero_add] at hp
  unfold integral
  apply sub_eq_zero.mp
  rw [← intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((h₁.sub h₂).intervalIntegrable _ _),
    hp,sub_self]

theorem Oval.mixed_test (hu : Oval u) (hv : ContDiff ℝ ∞ v) (hp : Function.Periodic v π) :
    (2 * area u) * integral (fun x => v x * r v x) ≤ integral (fun x => v x * r u x) ^ 2 := by
  let c := v 0 / u 0
  let g : Profile := fun x => v x - c * u x
  have hg : ContDiff ℝ ∞ g := hv.sub (contDiff_const.mul hu.smooth)
  have hgπ : Function.Periodic g π := by intro x; simp only [g,hp x,hu.periodic x]
  have h₀ : g 0 = 0 := by simp [g,c,div_mul_cancel₀ _ (hu.pos 0).ne']
  have hd := dirichlet hg hgπ h₀
  have huv := contDiff_infty_iff_deriv.mp hu.smooth
  have hvv := contDiff_infty_iff_deriv.mp hv
  have h₁ : deriv g = fun x => deriv v x - c * deriv u x :=
    funext fun x => ((hvv.1 x).hasDerivAt.fun_sub ((huv.1 x).hasDerivAt.const_mul c)).deriv
  have h₂ : r g = fun x => r v x - c * r u x := by
    funext x
    have hdu := ((contDiff_infty_iff_deriv.mp huv.2).1 x).hasDerivAt
    have hdv := ((contDiff_infty_iff_deriv.mp hvv.2).1 x).hasDerivAt
    rw [r,h₁,(hdv.fun_sub (hdu.const_mul c)).deriv]
    dsimp only [g,r]
    ring
  have h₃ : (fun x => g x * r g x) = fun x =>
      (v x * r v x + (-c) * (v x * r u x)) +
        ((-c) * (u x * r v x) + c^2 * (u x * r u x)) := by
    funext x
    rw [h₂]
    dsimp only [g]
    ring
  have h₄ : Continuous (fun x => v x * r v x) := hv.continuous.mul (radius_cont hv)
  have h₅ : Continuous (fun x => (-c) * (v x * r u x)) :=
    continuous_const.mul (hv.continuous.mul hu.r_smooth.continuous)
  have h₆ : Continuous (fun x => (-c) * (u x * r v x)) :=
    continuous_const.mul (hu.smooth.continuous.mul (radius_cont hv))
  have h₇ : Continuous (fun x => c^2 * (u x * r u x)) :=
    continuous_const.mul (hu.smooth.continuous.mul hu.r_smooth.continuous)
  have h₈ : Continuous (fun x => v x * r v x + (-c) * (v x * r u x)) := h₄.add h₅
  have h₉ : Continuous (fun x => (-c) * (u x * r v x) + c^2 * (u x * r u x)) := h₆.add h₇
  rw [h₃,int_add h₈ h₉,int_add h₄ h₅,int_add h₆ h₇,int_mul,int_mul,int_mul,
    reciprocity hu.smooth hv hu.periodic hp] at hd
  have he : integral (fun x => u x * r u x) = 2 * area u := by rw [hu.area_eq]; ring
  rw [he] at hd
  linarith only [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    hu.area_pos.le) hd, sq_nonneg (integral (fun x => v x * r u x) - 2*area u*c)]

end CentroAffine
