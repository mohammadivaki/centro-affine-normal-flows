import CentroAffine.Base

/-! # The parabolic maximum principle on a periodic strip

For the auxiliary function in (2.1) only the evolution inequality at
a spatial maximum is needed. The time derivative is taken from the left
if the maximum occurs at the upper end of the strip.
-/

noncomputable section
open Real Set Filter Topology
namespace CentroAffine.Harnack
set_option maxHeartbeats 1000000

private theorem second_nonpos {f : Profile} {x : ℝ} (h : IsLocalMax f x)
    (hc : ContinuousAt f x) : deriv (deriv f) x ≤ 0 := by
  by_contra! hpos
  have hm := isLocalMin_of_deriv_deriv_pos hpos h.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [show ∀ᶠ y in 𝓝 x, f y ≤ f x from h,
      show ∀ᶠ y in 𝓝 x, f x ≤ f y from hm] with y hy hy'
    exact le_antisymm hy hy'
  have hz := he.deriv.deriv.eq_of_nhds
  simp at hz
  exact hpos.ne' hz

private theorem left_nonneg {a t d : ℝ} {f : Profile} (hat : a < t)
    (h : HasDerivAt f d t) (hm : ∀ u ∈ Icc a t, f u ≤ f t) : 0 ≤ d := by
  have hl : Tendsto (slope f t) (𝓝[<] t) (𝓝 d) :=
    h.tendsto_slope.mono_left (nhdsWithin_mono _ (fun _ hu => ne_of_lt hu))
  apply ge_of_tendsto hl
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hat), self_mem_nhdsWithin]
    with u hu hut
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm u ⟨le_of_lt hu, le_of_lt hut⟩))
    (sub_nonpos.mpr (le_of_lt hut))

/-- The maximum principle used on p. 1192. -/
theorem periodic_maximum {a b : ℝ} (hab : a ≤ b) {R c : Family}
    (hR : ContinuousOn R.uncurry (Icc a b ×ˢ univ))
    (hc : ContinuousOn c.uncurry (Icc a b ×ˢ univ))
    (hp : ∀ t ∈ Icc a b, Function.Periodic (R t) π)
    (h₀ : ∀ x, R a x ≤ 0)
    (hd : ∀ t ∈ Ioc a b, ∀ x, deriv (deriv (R t)) x ≤ 0 →
      ∃ d : ℝ, HasDerivAt (fun u => R u x) d t ∧ d ≤ c t x * R t x) :
    ∀ x, R b x ≤ 0 := by
  let S := Icc a b ×ˢ Icc (0:ℝ) π
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hsub : S ⊆ Icc a b ×ˢ (univ : Set ℝ) :=
    prod_mono (Subset.rfl) (subset_univ _)
  have hne : S.Nonempty := ⟨(b,0), right_mem_Icc.mpr hab, left_mem_Icc.mpr pi_pos.le⟩
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn (hc.mono hsub)
  let m := -(C+1)
  let w (u : ℝ) := exp (m*u)
  have hw (u : ℝ) : 0 < w u := exp_pos _
  let f (z : ℝ × ℝ) := w z.1 * R z.1 z.2
  have hf : ContinuousOn f S := by
    exact (show Continuous (fun z : ℝ × ℝ => w z.1) by unfold w; fun_prop).continuousOn.mul
      (hR.mono hsub)
  obtain ⟨⟨t,x⟩,htx,hm⟩ := hS.exists_isMaxOn hne hf
  have ht : t ∈ Icc a b := htx.1
  have hmx (u : ℝ) (hu : u ∈ Icc a b) (y : ℝ) : w u * R u y ≤ w t * R t x := by
    obtain ⟨z,hz,he⟩ := (hp u hu).exists_mem_Ico pi_pos y 0
    rw [zero_add] at hz
    rw [he]
    have hmax : ∀ ⦃q⦄, q ∈ S → f q ≤ f (t,x) := hm
    exact hmax (q := (u,z)) ⟨hu,hz.1,hz.2.le⟩
  suffices hh : R t x ≤ 0 from fun y =>
    nonpos_of_mul_nonpos_right
      ((hmx b (right_mem_Icc.mpr hab) y).trans (mul_nonpos_of_nonneg_of_nonpos (hw t).le hh))
      (hw b)
  by_contra! hpos
  have hat : a < t := ht.1.lt_of_ne (by rintro rfl; exact (h₀ x).not_gt hpos)
  have hlocal : IsLocalMax (R t) x :=
    Filter.Eventually.of_forall fun y => le_of_mul_le_mul_left (hmx t ht y) (hw t)
  have hcont : ContinuousAt (R t) x :=
    (hR.comp_continuous (f := fun y : ℝ => (t,y)) (by fun_prop)
      (fun _ => ⟨ht,mem_univ _⟩)).continuousAt
  obtain ⟨d,hder,hdle⟩ := hd t ⟨hat,ht.2⟩ x (second_nonpos hlocal hcont)
  have hw' : HasDerivAt w (w t * m) t := by
    simpa [w] using ((hasDerivAt_id' t).const_mul m).exp
  have hdt := left_nonneg hat (hw'.mul hder) (fun u hu => hmx u ⟨hu.1,hu.2.trans ht.2⟩ x)
  have hbound : c t x ≤ C := (le_norm_self (c t x)).trans (hC (t,x) htx)
  have hneg : m * R t x + d < 0 := by
    dsimp [m]
    nlinarith only [hdle,mul_le_mul_of_nonneg_right hbound hpos.le,hpos]
  exact (mul_neg_of_pos_of_neg (hw t) hneg).not_ge (by
    rw [mul_add, ← mul_assoc]
    exact hdt)

end CentroAffine.Harnack
