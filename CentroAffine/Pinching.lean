import CentroAffine.Oscillation
import CentroAffine.Product
import CentroAffine.Harnack
import CentroAffine.Transport

/-! # Proposition 3.1 and Lemmas 3.5–3.6 -/

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CentroAffine
set_option maxHeartbeats 1200000
variable {u f g : Profile} {p T t : ℝ} {s : Family}

theorem proposition_3_1 (hp : 1 ≤ p) (F : Flow p T s) (ht : t < T) (x : ℝ) :
    let u := s t
    deriv (F.along t x) t ≤
      -(3*p/(p+2)-1) * dAff u (sigma u) x ^ 2 * sigma u x ^ (-(3*p/(p+2))) := by
  rw [(F.along_deriv ht x).deriv]
  dsimp only [material]
  rw [(F.oval t ht).dAff_pow_sigma,sub_right_comm,sub_self,zero_sub]
  linarith only [corollary_2_4 hp F ht x]

def dp (p : ℝ) : ℝ := p/(p+2) * (3-3*p/(p+2))

theorem dp_pos (hp : 0 < p) : 0 < dp p := by
  have hd : 0 < p+2 := by linarith
  exact mul_pos (div_pos hp hd) (sub_pos.mpr ((div_lt_iff₀ hd).mpr (by linarith)))

private def flux (u : Profile) (x : ℝ) := dAff u (sigma u) x / sigma u x ^ 2

private theorem flux_smooth (hu : Oval u) : ContDiff ℝ ∞ (flux u) :=
  (hu.dAff_smooth hu.sigma_smooth).div (hu.sigma_smooth.pow 2)
    fun x => pow_ne_zero 2 (hu.sigma_pos x).ne'

private theorem flux_formula (hu : Oval u) (x : ℝ) :
    deriv (flux u) x =
      (dAff u (dAff u (sigma u)) x / sigma u x^2 -
        2 * dAff u (sigma u) x ^ 2 / sigma u x^3) * ds u x := by
  have h := (hu.angular_deriv (hu.dAff_smooth hu.sigma_smooth) x).div
    ((hu.angular_deriv hu.sigma_smooth x).pow 2) (pow_ne_zero 2 (hu.sigma_pos x).ne')
  rw [show deriv (flux u) x = _ from h.deriv]
  norm_num
  field_simp [(hu.sigma_pos x).ne']

private theorem flux_zero (hu : Oval u) : integral (deriv (flux u)) = 0 := by
  have hf := contDiff_infty_iff_deriv.mp (flux_smooth hu)
  have he : Function.Periodic (flux u) π := by
    intro x
    simp only [flux,hu.sigma_periodic x,hu.dAff_periodic hu.sigma_periodic x]
  have h := period_two he 0
  rw [zero_add] at h
  unfold integral
  rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hf.1 x)
    (hf.2.continuous.intervalIntegrable _ _),h,sub_self]

private theorem weighted_inequality {k z v w : ℝ} (hz : 0 < z)
    (h : -4/3 + (k+1)*(1-3*k)*v^2/z + k*w ≤ (1-3*k)*v^2/z) :
    k*(3-3*k)*(v^2/z^3) + k * (w/z^2-2*v^2/z^3) ≤ 4/3*(1/z^2) := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hz)
  have h' := h
  field_simp at h' ⊢
  linarith only [h']

private theorem inequality_34 (hp : 1 ≤ p) (F : Flow p T s) (ht : t < T) (x : ℝ) :
    let u := s t
    dp p * (dAff u (sigma u) x ^ 2 / sigma u x ^ 3 * ds u x)
      + p/(p+2) * deriv (flux u) x ≤ 4/3 * (sigma u x ^ (-(2:ℝ)) * ds u x) := by
  have hu := F.oval t ht
  have hz := hu.sigma_pos x
  have h := proposition_3_1 hp F ht x
  dsimp only at h ⊢
  rw [F.lemma_3_2 ht x] at h
  have he : 3*p/(p+2) = 3*(p/(p+2)) := by ring
  rw [he,show (1:ℝ)-3*(p/(p+2)) = 1+(-(3*(p/(p+2)))) by ring, rpow_add hz,rpow_one] at h
  have hn := rpow_pos_of_pos hz (-(3*(p/(p+2))))
  have h₁ : -4/3 + (p/(p+2)+1)*(1-3*(p/(p+2))) *
      dAff (s t) (sigma (s t)) x ^ 2 / sigma (s t) x +
      p/(p+2)*dAff (s t) (dAff (s t) (sigma (s t))) x ≤
      (1-3*(p/(p+2))) * dAff (s t) (sigma (s t)) x ^ 2 / sigma (s t) x := by
    apply le_of_mul_le_mul_left _ (mul_pos hz hn)
    convert h using 1
    field_simp
    ring
  rw [flux_formula hu,dp,he,rpow_neg hz.le,rpow_two]
  convert mul_le_mul_of_nonneg_right (weighted_inequality hz h₁) (hu.ds_pos x).le using 1 <;> ring

theorem inequality_35 (hp : 1 ≤ p) (F : Flow p T s) (ht : t < T) :
    let u := s t
    dp p * affInt u (fun x => dAff u (sigma u) x ^ 2 / sigma u x ^ 3) ≤
      4/3 * (2 * polarArea u) := by
  let u := s t
  have hu : Oval u := F.oval t ht
  let g := fun x => dAff u (sigma u) x ^ 2 / sigma u x ^ 3 * ds u x
  have hg : Continuous g := ((((hu.dAff_smooth hu.sigma_smooth).continuous.pow 2).div
    (hu.sigma_smooth.continuous.pow 3) fun x => pow_ne_zero 3 (hu.sigma_pos x).ne').mul
      hu.ds_smooth.continuous)
  have hd := (contDiff_infty_iff_deriv.mp (flux_smooth hu)).2.continuous
  have h := int_mono (f := fun x => dp p * g x + p/(p+2) * deriv (flux u) x)
    (g := fun x => 4/3 * (sigma u x ^ (-(2:ℝ)) * ds u x))
    ((continuous_const.mul hg).add (continuous_const.mul hd))
    (continuous_const.mul ((hu.pow_smooth _).continuous.mul hu.ds_smooth.continuous))
    (inequality_34 hp F ht)
  rw [int_add (f := fun x => dp p * g x) (g := fun x => p/(p+2) * deriv (flux u) x)
    (continuous_const.mul hg) (continuous_const.mul hd), int_mul, int_mul, int_mul,
    flux_zero hu, mul_zero, add_zero] at h
  change dp p * integral g ≤ 4/3 * moment u (-2) at h
  rw [hu.moment_neg_two] at h
  exact h

theorem lemma_3_5 (hp : 1 ≤ p) (F : Flow p T s) {a : ℝ} (ha : a < T) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ≤ a, ∀ x y, sigma (s t) x ≤ c * sigma (s t) y := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hd := dp_pos hp₀
  let B := (16/3 * (area (s a) * polarArea (s a))) / dp p
  refine ⟨exp (√B),exp_pos _,?_⟩
  intro t ht x y
  have hT := ht.trans_lt ha
  have hu := F.oval t hT
  have h₁ := mul_le_mul_of_nonneg_left (hu.log_oscillation x y) hd.le
  have h₂ := mul_le_mul_of_nonneg_left (inequality_35 hp F hT) hu.area_pos.le
  have h₃ := F.area_product_mono hp₀ (mem_Iio.mpr hT) (mem_Iio.mpr ha) ht
  have h : (log (sigma (s t) x) - log (sigma (s t) y))^2 ≤ B := by
    apply (le_div_iff₀ hd).mpr
    dsimp only at h₂ h₃
    linarith only [h₁,h₂,h₃]
  have hl := le_trans (le_abs_self _) ((Real.sqrt_sq_eq_abs _).symm.le.trans (sqrt_le_sqrt h))
  rw [← log_div (hu.sigma_pos x).ne' (hu.sigma_pos y).ne'] at hl
  exact (div_le_iff₀ (hu.sigma_pos y)).mp ((log_le_iff_le_exp
    (div_pos (hu.sigma_pos x) (hu.sigma_pos y))).mp hl)

theorem lemma_3_6 (hp : 1 ≤ p) (F : Flow p T s) {a : ℝ} (ha : a < T) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ≤ a, ∀ x y,
      sigma (normalize (s t)) x ≤ c * sigma (normalize (s t)) y := by
  obtain ⟨c,hc,h⟩ := lemma_3_5 hp F ha
  refine ⟨c,hc,fun t ht x y => ?_⟩
  have hu := F.oval t (ht.trans_lt ha)
  change sigma (dilate _ (s t)) x ≤ c * sigma (dilate _ (s t)) y
  rw [hu.sigma_dilate hu.scale_pos,hu.sigma_dilate hu.scale_pos,mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (h t ht x y) (rpow_nonneg hu.scale_pos.le _)

end CentroAffine
