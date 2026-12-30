import CentroAffine.Ratio

/-! # The weighted mean inequality without central symmetry

For the centroid version of (3.1) only the full period 2π is available.
-/

noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped ContDiff
namespace CentroAffine.Centroid

set_option maxHeartbeats 1500000
variable {u f g : Profile} {p : ℝ}

structure Data (u : Profile) : Prop where
  smooth : ContDiff ℝ ∞ u
  pos : ∀ x, 0 < u x
  radius : ∀ x, 0 < r u x
  periodic : Function.Periodic u (2*π)
  santalo : area u * polarArea u ≤ π^2

namespace Data

theorem r_smooth (hu : Data u) : ContDiff ℝ ∞ (r u) :=
  (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hu.smooth).2).2.add hu.smooth

theorem r_periodic (hu : Data u) : Function.Periodic (r u) (2*π) :=
  (periodic_deriv (periodic_deriv hu.periodic)).add hu.periodic

theorem sigma_smooth (hu : Data u) : ContDiff ℝ ∞ (sigma u) :=
  hu.smooth.mul (hu.r_smooth.rpow contDiff_const fun x => (hu.radius x).ne')

theorem ds_smooth (hu : Data u) : ContDiff ℝ ∞ (ds u) :=
  hu.r_smooth.rpow contDiff_const fun x => (hu.radius x).ne'

theorem sigma_periodic (hu : Data u) : Function.Periodic (sigma u) (2*π) := by
  intro x
  simp only [sigma,hu.periodic x,hu.r_periodic x]

theorem sigma_pos (hu : Data u) (x : ℝ) : 0 < sigma u x :=
  mul_pos (hu.pos x) (Real.rpow_pos_of_pos (hu.radius x) _)

theorem ds_pos (hu : Data u) (x : ℝ) : 0 < ds u x := Real.rpow_pos_of_pos (hu.radius x) _

theorem pow_smooth (hu : Data u) (b : ℝ) : ContDiff ℝ ∞ (fun x => sigma u x ^ b) :=
  hu.sigma_smooth.rpow contDiff_const fun x => (hu.sigma_pos x).ne'

theorem affInt_pos (hu : Data u) (hf : Continuous f) (hp : ∀ x, 0 < f x) :
    0 < affInt u f :=
  integral_pos (hf.mul hu.ds_smooth.continuous) fun x => mul_pos (hp x) (hu.ds_pos x)

theorem area_pos (hu : Data u) : 0 < area u :=
  half_pos (hu.affInt_pos hu.sigma_smooth.continuous hu.sigma_pos)

theorem omega_pos (hu : Data u) (l : ℝ) : 0 < omega l u :=
  hu.affInt_pos (hu.pow_smooth _).continuous fun x => Real.rpow_pos_of_pos (hu.sigma_pos x) _

theorem polarArea_pos (hu : Data u) : 0 < polarArea u :=
  half_pos (integral_pos (continuous_const.div (hu.smooth.continuous.pow 2)
    fun x => pow_ne_zero 2 (hu.pos x).ne') fun x => one_div_pos.mpr (sq_pos_of_pos (hu.pos x)))

theorem aff_mono (hu : Data u) (hf : Continuous f) (hg : Continuous g) (h : ∀ x, f x ≤ g x) :
    affInt u f ≤ affInt u g :=
  int_mono (hf.mul hu.ds_smooth.continuous) (hg.mul hu.ds_smooth.continuous)
    fun x => mul_le_mul_of_nonneg_right (h x) (hu.ds_pos x).le

theorem aff_add (hu : Data u) (hf : Continuous f) (hg : Continuous g) :
    affInt u (fun x => f x + g x) = affInt u f + affInt u g := by
  simp only [affInt, add_mul]
  exact int_add (hf.mul hu.ds_smooth.continuous) (hg.mul hu.ds_smooth.continuous)

theorem moment_neg_two (hu : Data u) : moment u (-2) = 2 * polarArea u := by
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

end Data

private theorem weighted_means {z k : ℝ} (hz : 0 < z) (hk : 0 < k) (hp : 0 < p) :
    k ^ (p/(p+2)) * z ^ (1-3*p/(p+2)) ≤
      2/(p+2)*z + (p/(p+2)*k)*z ^ (-(2:ℝ)) ∧
    (k ^ (p/(p+2)) * z ^ (1-3*p/(p+2)) =
      2/(p+2)*z + (p/(p+2)*k)*z ^ (-(2:ℝ)) → z^3 = k) := by
  have ha : 0 < 2/(p+2) := by positivity
  have hb : 0 < p/(p+2) := by positivity
  have hs : 2/(p+2) + p/(p+2) = 1 := by field_simp; ring
  have hq := mul_pos hk (rpow_pos_of_pos hz (-(2:ℝ)))
  have he : z ^ (2/(p+2)) * (k * z ^ (-(2:ℝ))) ^ (p/(p+2)) =
      k ^ (p/(p+2)) * z ^ (1-3*p/(p+2)) := by
    rw [mul_rpow hk.le (rpow_pos_of_pos hz _).le,← rpow_mul hz.le,mul_left_comm,
      ← rpow_add hz,show 2/(p+2) + -2*(p/(p+2)) = 1-3*p/(p+2) by field_simp; ring]
  rw [← he,mul_assoc (p/(p+2))]
  refine ⟨geom_mean_le_arith_mean2_weighted ha.le hb.le hz.le hq.le hs,fun h => ?_⟩
  have h' := (geom_mean_eq_arith_mean2_weighted_iff_of_pos ha hb hz.le hq.le hs).mp h
  rw [rpow_neg hz.le,rpow_two,← div_eq_mul_inv,eq_div_iff (pow_ne_zero 2 hz.ne')] at h'
  rw [← h']
  ring

private theorem eq_of_affInt_eq {f g : Profile} (hu : Data u)
    (hf : Continuous f) (hg : Continuous g) (hle : ∀ x, f x ≤ g x)
    (he : affInt u f = affInt u g) (x : ℝ) (hx : x ∈ Icc 0 (2*π)) :
    f x = g x := by
  by_contra hn
  have h₁ : Continuous (fun x => f x * ds u x) := hf.mul hu.ds_smooth.continuous
  have h₂ : Continuous (fun x => g x * ds u x) := hg.mul hu.ds_smooth.continuous
  exact he.not_lt (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by positivity) h₁.continuousOn h₂.continuousOn
    (fun y _ => mul_le_mul_of_nonneg_right (hle y) (hu.ds_pos y).le)
    ⟨x,hx,mul_lt_mul_of_pos_right (lt_of_le_of_ne (hle x) hn) (hu.ds_pos x)⟩)

theorem Data.affine_mean (hu : Data u) (hp : 0 < p) :
    let k := area u / polarArea u
    omega p u ≤ 2*area u / k ^ (p/(p+2)) ∧
      (omega p u = 2*area u / k ^ (p/(p+2)) → ∀ x, sigma u x = sigma u 0) := by
  let k := area u / polarArea u
  let c := k ^ (p/(p+2))
  let f := fun x => c * sigma u x ^ (1-3*p/(p+2))
  let g := fun x => 2/(p+2)*sigma u x + (p/(p+2)*k)*sigma u x ^ (-(2:ℝ))
  have hk : 0 < k := div_pos hu.area_pos hu.polarArea_pos
  have hc : 0 < c := rpow_pos_of_pos hk _
  have hf : Continuous f := continuous_const.mul (hu.pow_smooth _).continuous
  have hg : Continuous g := (continuous_const.mul hu.sigma_smooth.continuous).add
    (continuous_const.mul (hu.pow_smooth _).continuous)
  have hl (x) : f x ≤ g x := (weighted_means (hu.sigma_pos x) hk hp).1
  have h₁ : affInt u f = c * omega p u := aff_mul u c _
  have h₂ : affInt u g = 2 * area u := by
    unfold g
    rw [hu.aff_add (f := fun x => 2/(p+2)*sigma u x)
      (g := fun x => (p/(p+2)*k)*sigma u x ^ (-(2:ℝ)))
      (continuous_const.mul hu.sigma_smooth.continuous)
      (continuous_const.mul (hu.pow_smooth _).continuous),aff_mul,aff_mul,
      show affInt u (sigma u) = 2*area u by unfold area; ring,
      show affInt u (fun x => sigma u x ^ (-(2:ℝ))) = 2*polarArea u from hu.moment_neg_two]
    have hB := hu.polarArea_pos
    unfold k
    field_simp
    ring
  change omega p u ≤ 2*area u / c ∧ (omega p u = 2*area u / c → _)
  constructor
  · rw [le_div_iff₀' hc,← h₁,← h₂]
    exact hu.aff_mono hf hg hl
  intro he
  have hab : affInt u f = affInt u g := by rw [h₁,h₂,mul_comm]; exact (eq_div_iff hc.ne').mp he
  have hz (x : ℝ) : sigma u x ^ 3 = k := by
    obtain ⟨y,hy,hy'⟩ := hu.sigma_periodic.exists_mem_Ico (by positivity) x 0
    rw [zero_add] at hy
    rw [hy']
    exact (weighted_means (hu.sigma_pos y) hk hp).2
      (eq_of_affInt_eq hu hf hg hl hab y ⟨hy.1,hy.2.le⟩)
  intro x
  exact (Odd.strictMono_pow (by decide : Odd 3)).injective ((hz x).trans (hz 0).symm)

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

private theorem area_power_bound (hu : Data u) (hp : 0 < p) :
    (2*area u / (area u/polarArea u) ^ (p/(p+2))) ^ (2+p) / area u ^ (2-p) ≤
      2 ^ (2+p) * π ^ (2*p) := by
  rw [area_power hu.area_pos hu.polarArea_pos hp,rpow_mul pi_pos.le,rpow_two]
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow (mul_pos hu.area_pos hu.polarArea_pos).le hu.santalo hp.le)
    (by positivity)

/-- Equation (3.1) for the full period. -/
theorem Data.isoperimetric (hu : Data u) (hp : 1 < p) :
    isoRatio p u ≤ 2 ^ (2+p) * π ^ (2*p) := by
  have hp₀ := zero_lt_one.trans hp
  exact le_trans (div_le_div_of_nonneg_right
    (rpow_le_rpow (hu.omega_pos p).le (hu.affine_mean hp₀).1 (by positivity))
    (rpow_pos_of_pos hu.area_pos (2-p)).le) (area_power_bound hu hp₀)

/-- Equality in (3.1) forces the affine support function to be constant. -/
theorem Data.isoperimetric_constant (hu : Data u) (hp : 1 < p)
    (he : isoRatio p u = 2 ^ (2+p) * π ^ (2*p)) :
    ∀ x, sigma u x = sigma u 0 := by
  have hp₀ := zero_lt_one.trans hp
  obtain ⟨hl,heq⟩ := hu.affine_mean hp₀
  apply heq
  apply hl.eq_of_not_lt
  intro hlt
  have h := div_lt_div_of_pos_right (rpow_lt_rpow (hu.omega_pos p).le
    hlt (by positivity : 0 < 2+p)) (rpow_pos_of_pos hu.area_pos (2-p))
  exact he.not_lt (h.trans_le (area_power_bound hu hp₀))

end CentroAffine.Centroid
