import CentroAffine.HarnackStrip

/-! # The Harnack estimate and the limit as the initial time tends to minus infinity -/

noncomputable section
open Real Set Filter Topology
open scoped ContDiff
namespace CentroAffine
open Harnack

set_option maxHeartbeats 1000000
variable {p start t T : ℝ} {s : Family}

/-- Formula (2.3) with the initial time translated to start. -/
theorem harnack_shift (hp : 1 ≤ p) (ht : start < t)
    (F : ∀ v ∈ Icc start t, Slice p s v) (x : ℝ) :
    0 ≤ deriv (fun v => speed p (s v) x) t +
      p / (2*(t-start)*(p+1)) * speed p (s t) x := by
  have hh := R_nonpos hp ht.le F x
  have h := F t (right_mem_Icc.mpr ht.le)
  rw [(h.speed_time x).deriv, add_comm, ← sub_eq_add_neg, sub_nonneg]
  rw [R, sub_nonpos, exponent hp] at hh
  have hpos := sub_pos.mpr ht
  apply le_of_mul_le_mul_left _ hpos
  refine hh.trans_eq ?_
  have hp₁ : 0 < p+1 := by linarith
  have hp₂ : 0 < 2*p+2 := by linarith
  field_simp

/-- Move the initial time down to zero. This uses no two-sided derivative at zero. -/
theorem harnack_initial (hp : 1 ≤ p) (ht : 0 < t)
    (F : ∀ v ∈ Ioc 0 t, Slice p s v) (x : ℝ) : R p 0 s t x ≤ 0 := by
  have hc : Continuous (fun a => R p a s t x) :=
    ((continuous_const.sub continuous_id).mul continuous_const).sub continuous_const
  apply le_of_tendsto ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)]
    with a ha hat
  exact R_nonpos hp (le_of_lt hat) (fun v hv => F v ⟨lt_of_lt_of_le ha hv.1,hv.2⟩) x

/-- The proposition on p. 1190. -/
theorem harnack (hp : 1 ≤ p) (ht : 0 < t)
    (F : ∀ v ∈ Ioc 0 t, Slice p s v) (x : ℝ) :
    0 ≤ deriv (fun v => speed p (s v) x * v ^ (p/(2*p+2))) t := by
  have h := F t ⟨ht,le_rfl⟩
  have he := (h.speed_time x).fun_mul
    ((hasDerivAt_id' t).rpow_const (p := p/(2*p+2)) (Or.inl ht.ne'))
  rw [he.deriv, Real.rpow_sub_one ht.ne']
  have hh := harnack_initial hp ht F x
  rw [R, sub_nonpos, exponent hp, sub_zero] at hh
  have h0 := mul_nonneg (sub_nonneg.mpr hh)
    (div_nonneg (Real.rpow_pos_of_pos ht (p/(2*p+2))).le ht.le)
  refine h0.trans_eq ?_
  field_simp
  ring

theorem Flow.harnack_slice (F : Flow p T s) (ht : t < T) : Slice p s t :=
  ⟨F.smooth t ht,F.oval t ht,F.eqn t ht⟩

/-- Proposition 2.3. We start the flow at t-u and let u tend to infinity. -/
theorem proposition_2_3 (hp : 1 ≤ p) (F : Flow p T s) (ht : t < T) (x : ℝ) :
    0 ≤ deriv (fun v => speed p (s v) x) t := by
  rw [((F.harnack_slice ht).speed_time x).deriv, neg_nonneg]
  have hlim : Tendsto (fun u : ℝ => k (α p) * speed p (s t) x / u)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  have hh := R_nonpos (s := s) hp (show t-u ≤ t by linarith)
    (fun _ hv => F.harnack_slice (lt_of_le_of_lt hv.2 ht)) x
  rw [R, sub_nonpos, sub_sub_cancel] at hh
  exact (le_div_iff₀ hu).mpr (by rw [mul_comm]; exact hh)

private theorem sigma_sign {a f s ρ q : ℝ}
    (ha : a < 0) (hf : 0 < f) (hs : 0 < s) (hr : 0 < ρ)
    (h : b a*f^2/s + a*f*q/ρ ≤ 0) :
    -f * ρ ^ (1/3 : ℝ) + s * (-q * (1/3 : ℝ) * ρ ^ ((1/3 : ℝ)-1)) ≤ 0 := by
  have he : b a*f^2/s + a*f*q/ρ = f^2/s + 3*a*f*(f/s+q/(3*ρ)) := by
    unfold b
    field_simp
    ring
  rw [he] at h
  have h' : 0 ≤ f/s + q/(3*ρ) := by
    by_contra! hneg
    have ha' : 3*a*f < 0 := mul_neg_of_neg_of_pos (by linarith) hf
    exact h.not_gt (add_pos (by positivity) (mul_pos_of_neg_of_neg ha' hneg))
  have hz := mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_pos hs (Real.rpow_pos_of_pos hr (1/3:ℝ))).le) h'
  refine le_trans (le_of_eq ?_) hz
  rw [Real.rpow_sub_one hr.ne']
  field_simp
  ring

/-- Corollary 2.4 in Gauss coordinates. -/
theorem corollary_2_4 (hp : 1 ≤ p) (F : Flow p T s) {t : ℝ} (ht : t < T) (x : ℝ) :
    deriv (fun v => sigma (s v) x) t ≤ 0 := by
  have h := F.harnack_slice ht
  have hr := h.oval.radius x
  have hz := (h.eqn x).fun_mul ((h.radius x).rpow_const (p := (1/3:ℝ)) (Or.inl hr.ne'))
  have hh := proposition_2_3 hp F ht x
  rw [(h.speed_time x).deriv, neg_nonneg] at hh
  unfold sigma
  rw [hz.deriv]
  exact sigma_sign (alpha_neg hp) (speed_pos h.oval p x) (h.oval.pos x) hr hh

end CentroAffine
