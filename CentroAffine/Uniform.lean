import CentroAffine.Dissipation
import CentroAffine.GeometryExtrema
import CentroAffine.Ratio
import CentroAffine.Oscillation

/-! # The uniform convergence in Corollary 3.10 -/

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CentroAffine
set_option maxHeartbeats 1200000
variable {u f g : Profile} {p T t : ℝ} {s : Family}

theorem Oval.power_pinch (hu : Oval u) {b : ℝ} (hb : b < 0)
    (hs : (∃ x, sigma u x ≤ 1) ∧ (∃ y, 1 ≤ sigma u y)) (x : ℝ) :
    (sigma u x ^ b - 1)^2 ≤ omega 1 u * energy b u := by
  obtain ⟨⟨z,hz⟩,⟨y,hy⟩⟩ := hs
  have hz' := rpow_le_rpow_of_nonpos (hu.sigma_pos z) hz hb.le
  have hy' := rpow_le_rpow_of_nonpos zero_lt_one hy hb.le
  rw [one_rpow] at hz' hy'
  rcases le_total (sigma u x ^ b) 1 with h|h
  · have h' := pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub_right hz' _) 2
    exact (by nlinarith only [h',hu.power_oscillation b z x])
  · exact (pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub_left hy' _) 2).trans
      (hu.power_oscillation b x y)

private theorem omega_one_bound (hu : Oval u) (ha : area u = π) {B : ℝ}
    (hB : omega 2 u ≤ B) : omega 1 u ≤ 1 + 2*π*B^2 := by
  have h := hu.omega_one_le
  rw [ha] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hu.omega_pos 2).le hB 2) (by positivity))
  rcases le_total (omega 1 u) 1 with hl|hl
  · exact hl.trans (le_add_of_nonneg_right (by positivity))
  · have h₁ := pow_le_pow_right₀ hl (by decide : 1 ≤ 3)
    rw [pow_one] at h₁
    linarith

private theorem oscillation_control (hp : 1 < p) (h : Planar u) (ha : area u = π)
    {B C : ℝ} (hB : omega 2 u ≤ B) (hC : omega p u ≤ C) (x : ℝ) :
    (sigma u x ^ exponent p - 1)^2 ≤
      ((1 + 2*π*B^2) * (C*B^5/π)) * dissipation p u := by
  have hu := h.oval
  have ho := hu.omega_pos p
  have ho' := hu.omega_pos 2
  have h₀ := hu.energy_nonneg (exponent p)
  have he : energy (exponent p) u = omega p u * omega 2 u ^ 5 / π * dissipation p u := by
    unfold dissipation
    rw [ha]
    field_simp [Real.pi_ne_zero]
  have hle : omega p u * omega 2 u ^ 5 / π ≤ C*B^5/π :=
    div_le_div_of_nonneg_right (mul_le_mul hC (pow_le_pow_left₀ ho'.le hB 5)
      (by positivity) (ho.le.trans hC)) pi_pos.le
  have he' := hu.power_pinch (exponent_neg hp) (h.straddle ha) x
  rw [mul_assoc]
  exact he'.trans (mul_le_mul (omega_one_bound hu ha hB)
    (he.le.trans (mul_le_mul_of_nonneg_right hle (hu.dissipation_nonneg p))) h₀ (by positivity))

theorem uniform_of_dissipation (F : Flow p T s) (hp : 1 < p)
    (P : ∀ t < T, Planar (s t)) {a : ℝ} (ha : a < T)
    {τ : ℕ → ℝ} (hτ : ∀ i, τ i ≤ a)
    (hd : Tendsto (fun i => dissipation p (s (τ i))) atTop (𝓝 0)) :
    TendstoUniformly (fun i => sigma (normalize (s (τ i)))) (fun _ => 1) atTop := by
  let B := omega 2 (s a)
  let C := omega p (normalize (s a))
  let M := (1 + 2*π*B^2) * (C*B^5/π)
  have hM : Tendsto (fun i => M * dissipation p (s (τ i))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hd.const_mul M
  have hc : ContinuousAt (fun z : ℝ => z ^ (exponent p)⁻¹) 1 :=
    continuousAt_id.rpow_const (Or.inl one_ne_zero)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := Metric.continuousAt_iff.mp hc ε hε
  filter_upwards [hM.eventually (gt_mem_nhds (sq_pos_of_pos hδ))] with i hi
  intro x
  have ht := (hτ i).trans_lt ha
  have hu := F.oval (τ i) ht
  have hB : omega 2 (normalize (s (τ i))) ≤ B := by
    rw [hu.omega_two_normalize]
    exact F.omega_two_mono hp ht ha (hτ i)
  have hC : omega p (normalize (s (τ i))) ≤ C := F.omega_normal_mono hp ht ha (hτ i)
  have h := oscillation_control hp (P _ ht).normalize hu.area_normalize hB hC x
  rw [hu.dissipation_normalize] at h
  have hl := h.trans_lt hi
  have hv : dist (sigma (normalize (s (τ i))) x ^ exponent p) 1 < δ := by
    rw [Real.dist_eq]
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le (by rw [sq_abs]; exact hl)
  have hv' := he hv
  rw [rpow_rpow_inv (hu.normalized.sigma_pos x).le (exponent_neg hp).ne, one_rpow] at hv'
  exact (dist_comm _ _).trans_lt hv'

end CentroAffine
