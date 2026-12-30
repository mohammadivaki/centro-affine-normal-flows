import CentroAffine.DissipationRate

/-! # Corollary 3.9

Differentiating the reciprocal fourth power from Corollary 3.8 yields
the fifth power in the denominator of (3.9). A positive lower bound
in (3.9) on a past interval contradicts the growth of the area.
-/

noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped ContDiff
namespace CentroAffine.Flow

set_option maxHeartbeats 1300000
variable {p T t a : ℝ} {s : Family}

theorem inverse_four_deriv (F : Flow p T s) (hp : 1 < p) (ht : t < T) :
    HasDerivAt (fun v => 1 / omega 2 (s v)^4)
      (4 * rate p * dissipation p (s t) * (-omega p (s t) / area (s t))) t := by
  have hu := F.oval t ht
  have hA := hu.area_pos
  have hP := hu.omega_pos p
  have hW := hu.omega_pos 2
  apply ((hasDerivAt_const t (1:ℝ)).fun_div ((F.omega_two_energy hp ht).fun_pow 4)
    (pow_ne_zero 4 hW.ne')).congr_deriv
  unfold dissipation
  norm_num
  field_simp

private theorem past_comparison (F : Flow p T s) (hp : 1 < p) {ε : ℝ} (ha : a < T)
    (hε : ∀ t ≤ a, ε ≤ dissipation p (s t)) :
    MonotoneOn (fun t => 4 * rate p * ε * log (area (s t)) - 1 / omega 2 (s t)^4)
      (Iic a) := by
  let G := fun t => 4 * rate p * ε * log (area (s t)) - 1 / omega 2 (s t)^4
  have h (t) (ht : t ≤ a) : ∃ d : ℝ, HasDerivAt G d t ∧ 0 ≤ d := by
    have hu := F.oval t (ht.trans_lt ha)
    have hlog := (F.area_deriv (ht.trans_lt ha)).log hu.area_pos.ne'
    refine ⟨_,(hlog.const_mul (4 * rate p * ε)).fun_sub
      (F.inverse_four_deriv hp (ht.trans_lt ha)),?_⟩
    apply sub_nonneg.mpr
    exact mul_le_mul_of_nonpos_right
      (mul_le_mul_of_nonneg_left (hε t ht) (mul_nonneg (by norm_num) (rate_pos hp).le))
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hu.omega_pos p).le) hu.area_pos.le)
  apply monotoneOn_of_deriv_nonneg (convex_Iic a)
  · intro x hx
    exact (h x hx).choose_spec.1.continuousAt.continuousWithinAt
  · intro x hx
    exact (h x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt
  · intro x hx
    obtain ⟨d,hd,h₀⟩ := h x (interior_subset hx)
    exact hd.deriv.symm ▸ h₀

theorem dissipation_small (F : Flow p T s) (hp : 1 < p) (ha : a < T)
    (hb : ∃ b : ℝ, 0 < b ∧ ∀ t ≤ a, 1 / omega 2 (s t) ^ 4 < b)
    (hA : Tendsto (fun t => log (area (s t))) atBot atTop)
    {ε : ℝ} (hε : 0 < ε) : ∃ t ≤ a, dissipation p (s t) < ε := by
  by_contra! h
  obtain ⟨b,_,hB⟩ := hb
  have hm := F.past_comparison hp ha h
  have hc : 0 < 4 * rate p * ε := mul_pos (mul_pos (by norm_num) (rate_pos hp)) hε
  obtain ⟨t,ht,hl⟩ := ((eventually_le_atBot a).and
    ((hA.const_mul_atTop hc).eventually
      (eventually_gt_atTop (b + 4 * rate p * ε * log (area (s a)))))).exists
  have hta := hm (mem_Iic.mpr ht) (mem_Iic.mpr le_rfl) ht
  have hpos : 0 < 1 / omega 2 (s a)^4 :=
    one_div_pos.mpr (pow_pos ((F.oval a ha).omega_pos 2) 4)
  dsimp only at hta hl
  linarith only [hpos,hta,hB t ht,hl]

/-- Sequence realizing the limit inferior in (3.9). -/
theorem dissipation_seq (F : Flow p T s) (hp : 1 < p) (ha : a < T)
    (hb : ∃ b : ℝ, 0 < b ∧ ∀ t ≤ a, 1 / omega 2 (s t) ^ 4 < b)
    (hA : Tendsto (fun t => log (area (s t))) atBot atTop) :
    ∃ t : ℕ → ℝ, (∀ i, t i ≤ a) ∧ Tendsto t atTop atBot ∧
      Tendsto (fun i => dissipation p (s (t i))) atTop (𝓝 0) := by
  have h (i : ℕ) : ∃ t ≤ min a (-(i:ℝ)), dissipation p (s t) < 1 / ((i:ℝ)+1) := by
    obtain ⟨b,hb₀,hB⟩ := hb
    exact F.dissipation_small hp ((min_le_left _ _).trans_lt ha)
      ⟨b,hb₀,fun t ht => hB t (ht.trans (min_le_left _ _))⟩ hA (by positivity)
  choose t ht hsmall using h
  have hta (i) := (ht i).trans (min_le_left _ _)
  refine ⟨t,hta, tendsto_atBot_mono (fun i => (ht i).trans (min_le_right _ _))
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop),?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat
    (fun i => (F.oval _ ((hta i).trans_lt ha)).dissipation_nonneg p)
    (fun i => (hsmall i).le)

/-- Corollary 3.9, with the time origin translated to any a < T. -/
theorem corollary_3_9 (F : Flow p T s) (hp : 1 < p) (ha : a < T)
    (hb : ∃ b : ℝ, 0 < b ∧ ∀ t ≤ a, 1 / omega 2 (s t) ^ 4 < b)
    (hA : Tendsto (fun t => log (area (s t))) atBot atTop) :
    liminf (fun t => dissipation p (s t)) atBot = 0 := by
  obtain ⟨t,_,ht,hD⟩ := F.dissipation_seq hp ha hb hA
  rw [liminf_eq]
  apply IsGreatest.csSup_eq
  constructor
  · change ∀ᶠ t in atBot, 0 ≤ dissipation p (s t)
    filter_upwards [eventually_lt_atBot T] with t ht using (F.oval t ht).dissipation_nonneg p
  · intro b hb'
    change ∀ᶠ t in atBot, b ≤ dissipation p (s t) at hb'
    exact ge_of_tendsto hD (ht.eventually hb')

end CentroAffine.Flow
