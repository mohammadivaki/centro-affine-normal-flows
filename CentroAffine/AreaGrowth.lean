import CentroAffine.Pinching
import CentroAffine.GeometryExtrema

/-! # Backward growth of the area used in Corollary 3.9 -/

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace CentroAffine
set_option maxHeartbeats 1200000
variable {u f g : Profile} {p T t : ℝ} {s : Family}

theorem Oval.omega_lower (hu : Oval u) (hp : 0 < p) {C : ℝ} (hb : ∀ x, sigma u x ≤ C) :
    C ^ (-(3*p/(p+2))) * (2 * area u) ≤ omega p u := by
  rw [← Oval.moment_one, moment]
  simp only [rpow_one]
  rw [← aff_mul]
  refine hu.aff_mono (continuous_const.mul hu.sigma_smooth.continuous)
    (hu.pow_smooth _).continuous fun x => ?_
  rw [sub_eq_add_neg, rpow_add (hu.sigma_pos x),rpow_one,mul_comm]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (hu.sigma_pos x) (hb x)
    (neg_nonpos.mpr (by positivity))) (hu.sigma_pos x).le

theorem Flow.area_antitone (F : Flow p T s) : AntitoneOn (fun t => area (s t)) (Iio T) := by
  have h : MonotoneOn (fun t => -area (s t)) (Iio T) := by
    apply mono_before
    intro t ht
    exact ⟨_,(F.area_deriv ht).neg,by simpa using ((F.oval t ht).omega_pos p).le⟩
  exact fun _ hx _ hy hxy => neg_le_neg_iff.mp (h hx hy hxy)

private theorem bounded_sigma (hp : 1 < p) (F : Flow p T s)
    (P : ∀ t < T, Planar (s t)) {a B : ℝ} (ha : a < T) (hB : ∀ t ≤ a, area (s t) ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ≤ a, ∀ x, sigma (s t) x ≤ C := by
  obtain ⟨c,hc,h⟩ := lemma_3_6 hp.le F ha
  have hb := (F.oval a ha).area_pos.trans_le (hB a le_rfl)
  let d := √(π/B) ^ (4/3:ℝ)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨c/d, div_pos hc hd,fun t ht x => ?_⟩
  have hT := ht.trans_lt ha
  have hu := F.oval t hT
  obtain ⟨y,hy⟩ := ((P t hT).normalize.straddle hu.area_normalize).1
  have h₁ := (h t ht x y).trans (mul_le_of_le_one_right hc.le hy)
  change sigma (dilate (√(π / area (s t))) (s t)) x ≤ c at h₁
  rw [hu.sigma_dilate hu.scale_pos] at h₁
  have he : d ≤ √(π/area (s t)) ^ (4/3:ℝ) :=
    rpow_le_rpow (sqrt_nonneg _) (sqrt_le_sqrt (div_le_div_of_nonneg_left
      pi_pos.le hu.area_pos (hB t ht))) (by norm_num)
  rw [le_div_iff₀ hd,mul_comm]
  exact (mul_le_mul_of_nonneg_right he (hu.sigma_pos x).le).trans h₁

theorem Flow.area_unbounded (F : Flow p T s) (hp : 1 < p) (P : ∀ t < T, Planar (s t)) :
    Tendsto (fun t => area (s t)) atBot atTop := by
  apply tendsto_atTop.2
  intro B
  let a := T-1
  have ha : a < T := by unfold a; linarith
  suffices ∃ t ≤ a, B ≤ area (s t) by
    obtain ⟨t,ht,hB⟩ := this
    filter_upwards [eventually_le_atBot t] with v hv
    exact hB.trans (F.area_antitone (hv.trans_lt (ht.trans_lt ha)) (ht.trans_lt ha) hv)
  by_contra! h
  obtain ⟨C,hC,hσ⟩ := bounded_sigma hp F P ha (B := B) (fun t ht => (h t ht).le)
  let m := C ^ (-(3*p/(p+2))) * (2*area (s a))
  have hm : 0 < m := mul_pos (rpow_pos_of_pos hC _) (by have := (F.oval a ha).area_pos; positivity)
  have he (t : ℝ) (ht : t ≤ a) : m ≤ omega p (s t) := by
    refine le_trans ?_ ((F.oval t (ht.trans_lt ha)).omega_lower (by linarith : 0 < p) (hσ t ht))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (F.area_antitone (ht.trans_lt ha) ha ht) (by norm_num)) (rpow_pos_of_pos hC _).le
  have hd (t : ℝ) (ht : t ≤ a) :
      HasDerivAt (fun v => area (s v) + m*v) (-omega p (s t)+m) t := by
    simpa using (F.area_deriv (ht.trans_lt ha)).fun_add ((hasDerivAt_id' t).const_mul m)
  have H : AntitoneOn (fun v => area (s v) + m*v) (Iic a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic _) (fun x hx =>
      (hd x hx).continuousAt.continuousWithinAt) (fun x hx =>
      (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hd x (interior_subset hx)).deriv]
    linarith only [he x (interior_subset hx)]
  have hb := (F.oval a ha).area_pos.trans (h a le_rfl)
  have ht : a-B/m ≤ a := sub_le_self _ (div_pos hb hm).le
  have hh := H ht (mem_Iic.mpr le_rfl) ht
  dsimp only at hh
  rw [mul_sub m a (B/m),mul_div_cancel₀ _ hm.ne'] at hh
  linarith only [hh,h _ ht,(F.oval a ha).area_pos]

theorem Flow.log_area_unbounded (F : Flow p T s) (hp : 1 < p) (P : ∀ t < T, Planar (s t)) :
    Tendsto (fun t => log (area (s t))) atBot atTop :=
  Real.tendsto_log_atTop.comp (F.area_unbounded hp P)

end CentroAffine
