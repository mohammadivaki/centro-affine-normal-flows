import CentroAffine.Regular

/-! # The Hölder inequalities in §§3–4 -/

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CentroAffine
set_option maxHeartbeats 1200000
variable {u f g : Profile} {p T t : ℝ} {s : Family}

theorem int_mono (hf : Continuous f) (hg : Continuous g) (h : ∀ x, f x ≤ g x) :
    integral f ≤ integral g :=
  intervalIntegral.integral_mono_on (by positivity)
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) fun x _ => h x

theorem int_add (hf : Continuous f) (hg : Continuous g) :
    integral (fun x => f x + g x) = integral f + integral g :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

theorem int_mul (a : ℝ) (f : Profile) :
    integral (fun x => a * f x) = a * integral f :=
  intervalIntegral.integral_const_mul a f

/-- Integrated Cauchy–Schwarz inequality with a prescribed pointwise majorant. -/
theorem int_cs {a b c : Profile} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hp : ∀ x, 0 < a x) (h : ∀ x, b x ^ 2 ≤ a x * c x) :
    integral b ^ 2 ≤ integral a * integral c := by
  let A := integral a
  let B := integral b
  have hA : 0 < A := integral_pos ha hp
  have hl : ∀ x, 2 * (A * B) * b x ≤ B^2 * a x + A^2 * c x := by
    intro x
    apply le_of_mul_le_mul_left _ (hp x)
    nlinarith only [sq_nonneg (B * a x - A * b x),
      mul_le_mul_of_nonneg_left (h x) (sq_nonneg A)]
  have he := int_mono (continuous_const.mul hb)
    ((continuous_const.mul ha).add (continuous_const.mul hc)) hl
  change integral (fun x => 2 * (A * B) * b x) ≤
    integral (fun x => B^2 * a x + A^2 * c x) at he
  rw [int_add (f := fun x => B^2 * a x) (g := fun x => A^2 * c x)
    (continuous_const.mul ha) (continuous_const.mul hc),int_mul,int_mul,int_mul] at he
  apply le_of_mul_le_mul_left _ hA
  dsimp [A,B] at *
  linarith only [he]

namespace Oval

theorem aff_mono (hu : Oval u) (hf : Continuous f) (hg : Continuous g) (h : ∀ x, f x ≤ g x) :
    affInt u f ≤ affInt u g :=
  int_mono (hf.mul hu.ds_smooth.continuous) (hg.mul hu.ds_smooth.continuous)
    fun x => mul_le_mul_of_nonneg_right (h x) (hu.ds_pos x).le

theorem aff_add (hu : Oval u) (hf : Continuous f) (hg : Continuous g) :
    affInt u (fun x => f x + g x) = affInt u f + affInt u g := by
  simp only [affInt, add_mul]
  exact int_add (hf.mul hu.ds_smooth.continuous) (hg.mul hu.ds_smooth.continuous)

theorem aff_cs (hu : Oval u) {a b c : Profile} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hp : ∀ x, 0 < a x) (h : ∀ x, b x ^ 2 ≤ a x * c x) :
    affInt u b ^ 2 ≤ affInt u a * affInt u c := by
  have hd := hu.ds_smooth.continuous
  refine int_cs (ha.mul hd) (hb.mul hd) (hc.mul hd) (fun x => mul_pos (hp x) (hu.ds_pos x)) ?_
  intro x
  rw [mul_pow,mul_mul_mul_comm (a x), ← sq]
  exact mul_le_mul_of_nonneg_right (h x) (sq_nonneg _)

end Oval

theorem aff_mul (u : Profile) (a : ℝ) (f : Profile) :
    affInt u (fun x => a * f x) = a * affInt u f := by
  simp only [affInt, mul_assoc]
  exact int_mul _ _

def moment (u : Profile) (a : ℝ) := affInt u (fun x => sigma u x ^ a)

namespace Oval

theorem moment_one (u : Profile) : moment u 1 = 2 * area u := by
  simp only [moment,rpow_one,area]
  ring

theorem moment_neg_two (hu : Oval u) : moment u (-2) = 2 * polarArea u := by
  unfold moment affInt polarArea
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  congr 1
  funext x
  have hs := hu.pos x
  have hr := hu.radius x
  dsimp only
  rw [sigma,ds, rpow_neg (mul_pos hs (rpow_pos_of_pos hr _)).le, rpow_two,
    mul_pow, ← rpow_mul_natCast hr.le, show (1/3:ℝ)*(↑(2:ℕ):ℝ) = 2/3 by norm_num]
  have h := rpow_pos_of_pos hr (2/3:ℝ)
  field_simp

theorem moment_cs (hu : Oval u) (a b c : ℝ) (he : b+b=a+c) :
    moment u b ^ 2 ≤ moment u a * moment u c := by
  refine hu.aff_cs (hu.pow_smooth _).continuous (hu.pow_smooth _).continuous
    (hu.pow_smooth _).continuous (fun x => rpow_pos_of_pos (hu.sigma_pos x) _) ?_
  intro x
  rw [sq,← rpow_add (hu.sigma_pos x),← rpow_add (hu.sigma_pos x),he]

theorem omega_two_eq (u : Profile) : omega 2 u = moment u (-1/2) := by
  unfold omega moment
  norm_num

theorem omega_one_eq (u : Profile) : omega 1 u = moment u 0 := by
  unfold omega moment
  norm_num

/-- Equation (3.1) for the value used in §4. -/
theorem omega_two_le (hu : Oval u) (hs : area u * polarArea u ≤ π^2) :
    omega 2 u ≤ 2*π := by
  have h := hu.moment_cs 1 (-1/2) (-2) (by norm_num)
  rw [moment_one, hu.moment_neg_two, ← omega_two_eq] at h
  nlinarith [pi_pos]

/-- The factor 2 is due to the convention for area on p. 1193. -/
theorem omega_one_le (hu : Oval u) :
    omega 1 u ^ 3 ≤ 2 * area u * omega 2 u ^ 2 := by
  have h := hu.moment_cs (-1/2) 0 (1/2) (by norm_num)
  have k := hu.moment_cs 0 (1/2) 1 (by norm_num)
  rw [← omega_two_eq, ← omega_one_eq] at h
  rw [← omega_one_eq, moment_one] at k
  apply le_of_mul_le_mul_left _ (hu.omega_pos 1)
  have H := pow_le_pow_left₀ (sq_nonneg _) h 2
  rw [mul_pow] at H
  linarith only [H,mul_le_mul_of_nonneg_left k (sq_nonneg (omega 2 u))]

end Oval
end CentroAffine
