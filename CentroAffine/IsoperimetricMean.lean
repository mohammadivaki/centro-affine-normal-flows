import CentroAffine.Ratio

/-! # The affine perimeter and the area product

We apply the weighted arithmetic-geometric mean inequality to σ and
(A/A*)σ⁻². The two functions have the same integral with respect to
affine length. Equality forces σ to be constant.
-/

noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped ContDiff
namespace CentroAffine

set_option maxHeartbeats 1500000
variable {u : Profile} {p : ℝ}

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

private theorem eq_of_affInt_eq {f g : Profile} (hu : Oval u)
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

theorem Oval.affine_mean (hu : Oval u) (hp : 0 < p) :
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
    obtain ⟨y,hy,hy'⟩ := (period_two hu.sigma_periodic).exists_mem_Ico (by positivity) x 0
    rw [zero_add] at hy
    rw [hy']
    exact (weighted_means (hu.sigma_pos y) hk hp).2
      (eq_of_affInt_eq hu hf hg hl hab y ⟨hy.1,hy.2.le⟩)
  intro x
  exact (Odd.strictMono_pow (by decide : Odd 3)).injective ((hz x).trans (hz 0).symm)

end CentroAffine
