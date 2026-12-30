import CentroAffine.DissipationRate
import CentroAffine.Pinching

/-! # The estimates on affine perimeters in Corollary 3.8 -/

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CentroAffine
set_option maxHeartbeats 1200000
variable {u f g : Profile} {p T t : ℝ} {s : Family}

theorem Oval.area_omega_two (hu : Oval u) {M : ℝ} (hb : ∀ x, sigma u x ≤ M) :
    2 * area u ≤ M ^ (3/2:ℝ) * omega 2 u := by
  rw [← Oval.moment_one, Oval.omega_two_eq, moment, moment, ← aff_mul]
  refine hu.aff_mono (hu.pow_smooth _).continuous
    (continuous_const.mul (hu.pow_smooth _).continuous) fun x => ?_
  calc sigma u x ^ (1:ℝ)
    _ = sigma u x ^ (3/2:ℝ) * sigma u x ^ (-1/2:ℝ) := by
      rw [← rpow_add (hu.sigma_pos x)]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (rpow_le_rpow (hu.sigma_pos x).le (hb x) (by norm_num)) (rpow_pos_of_pos (hu.sigma_pos x) _).le

theorem Flow.normalized_lower (F : Flow p T s) (hp : 1 < p) {a : ℝ} (ha : a < T) :
    ∃ L : ℝ, 0 < L ∧ ∀ t ≤ a, ∀ y, L ≤ sigma (normalize (s t)) y := by
  obtain ⟨c,hc,h⟩ := lemma_3_6 hp.le F ha
  have hw := (F.oval a ha).omega_pos 2
  have hm : 0 < 2*π / omega 2 (s a) := by positivity
  refine ⟨(2*π / omega 2 (s a)) ^ (2/3:ℝ) / c, by positivity, fun t ht y => ?_⟩
  have hT := ht.trans_lt ha
  have hu := F.oval t hT
  have hM := mul_pos hc (hu.normalized.sigma_pos y)
  have he := hu.normalized.area_omega_two (fun x => h t ht x y)
  rw [hu.area_normalize,hu.omega_two_normalize] at he
  have h' := (div_le_iff₀ hw).mpr (he.trans (mul_le_mul_of_nonneg_left
    (F.omega_two_mono hp hT ha ht) (rpow_pos_of_pos hM _).le))
  have h'' := rpow_le_rpow hm.le h' (by norm_num : (0:ℝ) ≤ 2/3)
  rw [← rpow_mul hM.le,show (3/2:ℝ)*(2/3)=1 by norm_num,rpow_one] at h''
  rwa [div_le_iff₀ hc,mul_comm (sigma _ _)]

theorem Oval.perimeter_lower (hu : Oval u) {D L : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hs : ∀ x, u x ≤ D) (hz : ∀ x, L ≤ sigma u x) :
    2 * π * (L/D)^2 ≤ omega 1 u := by
  have hds (x : ℝ) : (L/D)^2 ≤ ds u x := by
    have H : L/D ≤ sigma u x / u x :=
      (div_le_div_of_nonneg_right (hz x) hD.le).trans
        (div_le_div_of_nonneg_left (hu.sigma_pos x).le (hu.pos x) (hs x))
    have h := pow_le_pow_left₀ (div_pos hL hD).le H 2
    rwa [div_pow (sigma u x) (u x),hu.sigma_sq,mul_div_cancel_left₀ _ (pow_ne_zero 2 (hu.pos x).ne')] at h
  have h := int_mono (f := fun _ => (L/D)^2) continuous_const hu.ds_smooth.continuous hds
  rw [Oval.omega_one_eq]
  simpa only [integral,intervalIntegral.integral_const, sub_zero,smul_eq_mul,moment,
    affInt,rpow_zero,one_mul] using h

/-- After minimizing the length, a uniform support bound suffices for (3.8). -/
theorem inverse_of_position (F : Flow p T s) (hp : 1 < p)
    {a : ℝ} (ha : a < T) {D : ℝ} (hD : 0 < D)
    (pos : ∀ t ≤ a, ∃ g, Oval g ∧ area g = π ∧ (∀ l, omega l g = omega l (normalize (s t))) ∧
        (∀ x, g x ≤ D) ∧ (∀ x, ∃ y, sigma g x = sigma (normalize (s t)) y)) :
    ∃ b : ℝ, 0 < b ∧ ∀ t ≤ a, 1 / omega 2 (s t) ^ 4 < b := by
  obtain ⟨L,hL,h⟩ := F.normalized_lower hp ha
  let m := 2 * π * (L/D)^2
  have hm : 0 < m := by unfold m; positivity
  let b := m^3 / (2*π)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨1 / b^2 + 1,by positivity,fun t ht => ?_⟩
  obtain ⟨g,hg,hA,ho,hs,hσ⟩ := pos t ht
  have hl : m ≤ omega 1 g := hg.perimeter_lower hD hL hs fun x => by
    obtain ⟨y,hy⟩ := hσ x
    exact (h t ht y).trans_eq hy.symm
  have ht' := (pow_le_pow_left₀ hm.le hl 3).trans hg.omega_one_le
  rw [hA,ho 2,(F.oval t (ht.trans_lt ha)).omega_two_normalize] at ht'
  have h' : b ≤ omega 2 (s t)^2 := (div_le_iff₀' (by positivity)).mpr ht'
  have h'' := pow_le_pow_left₀ hb.le h' 2
  rw [← pow_mul] at h''
  exact lt_of_le_of_lt (one_div_le_one_div_of_le (sq_pos_of_pos hb) h'')
    (lt_add_one _)

end CentroAffine
