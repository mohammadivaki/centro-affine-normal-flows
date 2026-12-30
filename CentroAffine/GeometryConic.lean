import LpStability.Curvature
import GaussFlow.CircleIntegral

/-!
# The comparison with ellipses for Corollary 3.10

Adapted from Ivaki's Lean proofs in LpStability (PlanarComparison,
PlanarGeometry, PlanarEllipse, SharpEllipse) and Plane (EllipseAxes,
EllipseCorollary). Only the conic comparison and the resulting area
bounds are needed here.
-/

noncomputable section
open CurvatureImageIterations LpStability MeasureTheory Metric Set
open scoped RealInnerProductSpace ContDiff Pointwise Gradient Topology

namespace CentroAffine.Conic
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000
variable {K : ConvexBody (E 2)} {m M : ℝ}

private theorem zero_min {F G : ℝ → ℝ} (hd : ∀ t, HasDerivAt F (G t) t)
    (hs : ∀ t, 0 ≤ t * G t) (t : ℝ) : F 0 ≤ F t := by
  have hh : Differentiable ℝ F := fun s ↦ (hd s).differentiableAt
  rcases le_total t 0 with h|h
  · have hm : AntitoneOn F (Iic 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic _) hh.continuous.continuousOn
        hh.differentiableOn fun x hx ↦ ?_
      rw [(hd x).deriv]
      rw [interior_Iic] at hx
      exact nonpos_of_mul_nonneg_right (hs x) hx
    exact hm h (mem_Iic.mpr le_rfl) h
  · have hm : MonotoneOn F (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici _) hh.continuous.continuousOn
        hh.differentiableOn fun x hx ↦ ?_
      rw [(hd x).deriv]
      rw [interior_Ici] at hx
      exact nonneg_of_mul_nonneg_right (hs x) hx
    exact hm (mem_Ici.mpr le_rfl) h h

private theorem sign_of_increasing {F G : ℝ → ℝ} (hd : ∀ t, HasDerivAt F (G t) t)
    (hz : F 0 = 0) (hs : ∀ t, 0 ≤ G t) (t : ℝ) : 0 ≤ t * F t := by
  have hm := monotone_of_deriv_nonneg (f := F) (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv.symm ▸ hs s)
  rcases le_total t 0 with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos h ((hm h).trans_eq hz)
  · exact mul_nonneg h (hz.symm.le.trans (hm h))

/-- The comparison with a conic in a support chart. The derivative of
Y′² + c/Y² has the sign of Y′ (Y³Y″ − c). -/
theorem conic_comparison {Y V W : ℝ → ℝ} (hy : ∀ t, HasDerivAt Y (V t) t)
    (hv : ∀ t, HasDerivAt V (W t) t) (hp : ∀ t, 0 < Y t) (hz : V 0 = 0)
    (hw : ∀ t, 0 ≤ W t) (c s : ℝ) (hc : ∀ t, 0 ≤ s * (Y t ^ 3 * W t - c)) (t : ℝ) :
    0 ≤ s * (Y t ^ 2 - (Y 0 ^ 2 + c / (Y 0)^2 * t ^ 2)) := by
  have henergy (x : ℝ) : HasDerivAt (fun z ↦ s * (V z ^ 2 + c / Y z ^ 2))
      (2 * V x * (s * (Y x ^ 3 * W x - c)) / Y x ^ 3) x := by
    have hh := hp x
    convert (((hv x).pow 2).add ((hasDerivAt_const x c).div ((hy x).pow 2)
      (pow_ne_zero _ hh.ne'))).const_mul s using 1
    dsimp
    field_simp
    ring
  have hbound (x : ℝ) : 0 ≤ s * (V x ^ 2 + Y x * W x - c / Y 0 ^ 2) := by
    have h := zero_min henergy (fun z ↦ by
      rw [← mul_div_assoc,show z * (2 * V z * _) =
        2 * (z * V z) * (s * (Y z ^ 3 * W z - c)) by ring]
      exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two
        (sign_of_increasing hv hz hw z)) (hc z)) (pow_nonneg (hp z).le _)) x
    simp only [hz,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add] at h
    have he : s * (Y x * W x - c / Y x ^ 2) = s * (Y x ^ 3 * W x - c) / Y x ^ 2 := by
      have hh := hp x
      field_simp
    have hl := he.ge.trans' (div_nonneg (hc x) (pow_nonneg (hp x).le 2))
    linarith only [h,hl]
  have hfirst (x : ℝ) : HasDerivAt (fun z ↦ s * (Y z * V z - c / Y 0 ^ 2 * z))
      (s * (V x ^ 2 + Y x * W x - c / Y 0 ^ 2)) x := by
    convert (((hy x).mul (hv x)).sub
      ((hasDerivAt_id' x).const_mul (c / Y 0 ^ 2))).const_mul s using 1
    ring
  have hsecond (x : ℝ) : HasDerivAt (fun z ↦ s * (Y z ^ 2 - c / Y 0 ^ 2 * z ^ 2))
      (2 * (s * (Y x * V x - c / Y 0 ^ 2 * x))) x := by
    convert (((hy x).pow 2).sub
      (((hasDerivAt_id' x).pow 2).const_mul (c / Y 0 ^ 2))).const_mul s using 1
    dsimp
    ring
  have hend := zero_min hsecond (fun z ↦ by
    rw [mul_left_comm]
    exact mul_nonneg zero_le_two (sign_of_increasing hfirst (by simp [hz]) hbound z)) t
  linarith only [hend]

section
open ConvexBody

def gram (x v : E 2) := ⟪x,x⟫ * ⟪v,v⟫ - ⟪x,v⟫ ^ 2

theorem gram_add (x v : E 2) (t : ℝ) : gram (x + t • v) v = gram x v := by
  simp only [gram,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm v x]
  ring

theorem gram_smul (x v : E 2) (t : ℝ) : gram (t • x) v = t ^ 2 * gram x v := by
  simp only [gram,real_inner_smul_left,real_inner_smul_right]
  ring

theorem gram_ne {x v : E 2} (hg : 0 < gram x v) : x ≠ 0 := by
  rintro rfl
  simp [gram] at hg

theorem unit_ne (x : Sphere 2) : x.val ≠ 0 :=
  norm_ne_zero_iff.mp ((norm_eq_of_mem_sphere x).trans_ne one_ne_zero)

theorem normalize_dir (x : E 2) (hx : x ≠ 0) : ∃ w : Sphere 2, x = ‖x‖ • w.val := by
  have hh := norm_pos_iff.mpr hx
  refine ⟨⟨‖x‖⁻¹ • x,mem_sphere_zero_iff_norm.mpr ?_⟩,(smul_inv_smul₀ hh.ne' x).symm⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh),inv_mul_cancel₀ hh.ne']

theorem supp_pos (h0 : HasOriginInInterior K) {x : E 2} (hx : x ≠ 0) :
    0 < K.innerSupportFun x := by
  obtain ⟨w,hw⟩ := normalize_dir x hx
  have hh := norm_pos_iff.mpr hx
  rw [hw,K.innerSupportFun_smul_of_nonneg _ hh.le,← supportFn_eq_innerSupportFun]
  exact mul_pos hh (supportOnSphere_pos_of_hasOriginInInterior h0 w)

theorem tangential_one (K : ConvexBody (E 2)) (w : Sphere 2) :
    tangentialHessian K.innerSupportFun w.val = (K.gaussCurvature w)⁻¹ • LinearMap.id := by
  have hdim : Module.finrank ℝ (ℝ ∙ w.val)ᗮ = 1 := finrank_orth_span_sphere (by decide : 1 ≤ 2) w
  obtain ⟨c,hc,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hdim
    (tangentialHessian K.innerSupportFun w.val)
  rw [gaussCurvature_def,hc,inv_inv,LinearMap.det_smul,hdim,pow_one,LinearMap.det_id,mul_one]

theorem hessian_unit (hK : K.IsSmoothStrictlyConvex) (w : Sphere 2) (v : E 2) :
    fderiv ℝ (gradient K.innerSupportFun) w.val v =
      (K.gaussCurvature w)⁻¹ • (v - ⟪v,w.val⟫ • w.val) := by
  let z : (ℝ ∙ w.val)ᗮ := ⟨v - ⟪v,w.val⟫ • w.val,
    Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      (by rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere w,one_pow,mul_one,sub_self])⟩
  have hd := (isC2Plus_iff.mp hK.isC2Plus).1
  have hh : ∀ (x : E 2) (c : ℝ), 0 ≤ c → K.innerSupportFun (c • x) = c * K.innerSupportFun x :=
    fun x _ h ↦ K.innerSupportFun_smul_of_nonneg x h
  have he := coe_tangentialHessian_eq hd hh (unit_ne w) z
  rw [tangential_one,LinearMap.smul_apply,LinearMap.id_apply] at he
  dsimp only [z] at he
  rw [map_sub,map_smul,fderiv_gradient_self hd hh (unit_ne w),smul_zero,sub_zero] at he
  exact he.symm

theorem hessian_identity (hK : K.IsSmoothStrictlyConvex) (x v : E 2) (hx : x ≠ 0) :
    ∃ w : Sphere 2, K.innerSupportFun x ^ 3 * ⟪fderiv ℝ (gradient K.innerSupportFun) x v,v⟫ =
      density (-2) K w * gram x v := by
  obtain ⟨w,hw⟩ := normalize_dir x hx
  have hh := norm_pos_iff.mpr hx
  have hd := (isC2Plus_iff.mp hK.isC2Plus).1
  have he := fderiv_gradient_smul_of_pos hd
    (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc) (unit_ne w) hh
  refine ⟨w,?_⟩
  rw [hw,K.innerSupportFun_smul_of_nonneg _ hh.le,he,smul_apply,hessian_unit hK,
    real_inner_smul_left,real_inner_smul_left,inner_sub_left,real_inner_smul_left,
    gram_smul,gram,real_inner_comm w.val v,real_inner_self_eq_norm_sq w.val,
    norm_eq_of_mem_sphere w,density,show (1:ℝ) - -2 = ((3:ℕ) : ℝ) by norm_num,
    Real.rpow_natCast,supportOnSphere,supportFn_eq_innerSupportFun]
  field_simp

theorem line_derivative (x v : E 2) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x

theorem supp_derivative (hK : K.IsSmoothStrictlyConvex)
    {x : E 2} (hx : x ≠ 0) : DifferentiableAt ℝ K.innerSupportFun x :=
  (hK.contDiffOn.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)).differentiableAt
    (by simp)

theorem grad_derivative (hK : K.IsSmoothStrictlyConvex)
    {x : E 2} (hx : x ≠ 0) : DifferentiableAt ℝ (gradient K.innerSupportFun) x := by
  have hh := hK.contDiffOn.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)
  exact (InnerProductSpace.toDual ℝ (E 2)).symm.toContinuousLinearEquiv.differentiableAt.comp _
    ((hh.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero)

theorem chart_bounds (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K)
    (hm : 0 < m) (hR : ∀ u, m ≤ density (-2) K u ∧ density (-2) K u ≤ M)
    {x v : E 2} (hg : 0 < gram x v) (hv : ⟪gradient K.innerSupportFun x,v⟫ = 0)
    (t : ℝ) :
    K.innerSupportFun x ^ 2 + m * gram x v / K.innerSupportFun x ^ 2 * t ^ 2 ≤
        K.innerSupportFun (x + t • v) ^ 2 ∧
      K.innerSupportFun (x + t • v) ^ 2 ≤
        K.innerSupportFun x ^ 2 + M * gram x v / K.innerSupportFun x ^ 2 * t ^ 2 := by
  let Y (s : ℝ) := K.innerSupportFun (x + s • v)
  let V (s : ℝ) := ⟪gradient K.innerSupportFun (x + s • v),v⟫
  let W (s : ℝ) := ⟪fderiv ℝ (gradient K.innerSupportFun) (x + s • v) v,v⟫
  have hn (s : ℝ) : x + s • v ≠ 0 := gram_ne (v := v) (by rwa [gram_add])
  have hy (s : ℝ) : HasDerivAt Y (V s) s := by
    unfold V
    rw [inner_gradient_left]
    exact (supp_derivative hK (hn s)).hasFDerivAt.comp_hasDerivAt s (line_derivative x v s)
  have hd (s : ℝ) : HasDerivAt V (W s) s := by
    have hh := (grad_derivative hK (hn s)).hasFDerivAt.comp_hasDerivAt s
      (line_derivative x v s)
    simpa only [inner_zero_right,zero_add] using! hh.inner ℝ (hasDerivAt_const s v)
  have hp (s : ℝ) : 0 < Y s := supp_pos h0 (hn s)
  have hz : V 0 = 0 := by simpa [V] using hv
  have hb (s : ℝ) : m * gram x v ≤ Y s ^ 3 * W s ∧ Y s ^ 3 * W s ≤ M * gram x v := by
    obtain ⟨w,he⟩ := hessian_identity hK _ v (hn s)
    rw [gram_add] at he
    unfold Y W
    rw [he]
    exact ⟨mul_le_mul_of_nonneg_right (hR w).1 hg.le,mul_le_mul_of_nonneg_right (hR w).2 hg.le⟩
  have hw (s : ℝ) : 0 ≤ W s :=
    nonneg_of_mul_nonneg_right ((mul_pos hm hg).le.trans (hb s).1) (pow_pos (hp s) _)
  have h := conic_comparison hy hd hp hz hw
  have hlo := h (m * gram x v) 1 (fun s ↦ by rw [one_mul]; exact sub_nonneg.mpr (hb s).1) t
  have hhi := h (M * gram x v) (-1) (fun s ↦ by
    rw [neg_one_mul,neg_sub]
    exact sub_nonneg.mpr (hb s).2) t
  rw [one_mul] at hlo
  rw [neg_one_mul,neg_sub] at hhi
  simpa [Y] using And.intro (sub_nonneg.mp hlo) (sub_nonneg.mp hhi)

theorem half_ellipse (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K)
    (hm : 0 < m) (hR : ∀ u, m ≤ density (-2) K u ∧ density (-2) K u ≤ M)
    {x v : E 2} (hg : 0 < gram x v) (hv : ⟪gradient K.innerSupportFun x,v⟫ = 0)
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    K.innerSupportFun x ^ 2 * a ^ 2 + m * gram x v / K.innerSupportFun x ^ 2 * b ^ 2 ≤
        K.innerSupportFun (a • x + b • v) ^ 2 ∧
      K.innerSupportFun (a • x + b • v) ^ 2 ≤
        K.innerSupportFun x ^ 2 * a ^ 2 + M * gram x v / K.innerSupportFun x ^ 2 * b ^ 2 := by
  let f (z : ℝ) := K.innerSupportFun (z • x + b • v) ^ 2
  let g (c z : ℝ) := K.innerSupportFun x ^ 2 * z ^ 2 + c * gram x v / K.innerSupportFun x ^ 2 * b ^ 2
  have hf : Continuous f := by
    have hc : Continuous K.innerSupportFun := by
      simpa only [← funext (supportFn_eq_innerSupportFun K)] using continuous_supportFn K
    unfold f
    fun_prop
  have hc : IsClosed {z | g m z ≤ f z ∧ f z ≤ g M z} := by
    exact (isClosed_le (by unfold g; fun_prop) hf).inter (isClosed_le hf (by unfold g; fun_prop))
  apply closure_minimal (s := Ioi 0) _ hc
  · rw [closure_Ioi]
    exact ha
  intro z hz
  change 0 < z at hz
  have he : z • x + b • v = z • (x + (b/z) • v) := by
    rw [smul_add,smul_smul,mul_div_cancel₀ _ hz.ne']
  have hh := chart_bounds hK h0 hm hR hg hv (b/z)
  have heq (c : ℝ) : g c z = z^2 *
      (K.innerSupportFun x ^ 2 + c * gram x v / K.innerSupportFun x ^ 2 * (b/z)^2) := by
    unfold g
    rw [div_pow,mul_add,← mul_assoc, mul_comm (z^2) (_ / _),mul_assoc,
      mul_div_cancel₀ _ (pow_ne_zero _ hz.ne'),mul_comm]
  change g m z ≤ f z ∧ f z ≤ g M z
  unfold f
  rw [he,K.innerSupportFun_smul_of_nonneg _ hz.le,mul_pow,heq,heq]
  exact ⟨mul_le_mul_of_nonneg_left hh.1 (sq_nonneg _),
    mul_le_mul_of_nonneg_left hh.2 (sq_nonneg _)⟩

private theorem tangent_exists (hK : K.IsSmoothStrictlyConvex)
    (h0 : HasOriginInInterior K) (u : Sphere 2) :
    ∃ v, 0 < gram u.val v ∧ ⟪gradient K.innerSupportFun u.val,v⟫ = 0 := by
  have hd : Module.finrank ℝ (ℝ ∙ u.val)ᗮ = 1 := finrank_orth_span_sphere (by decide : 1 ≤ 2) u
  have : Nontrivial (ℝ ∙ u.val)ᗮ := (Module.finrank_pos_iff (R := ℝ)).mp (by rw [hd]; decide)
  obtain ⟨z,hz⟩ := exists_ne (0 : (ℝ ∙ u.val)ᗮ)
  let a := ⟪gradient K.innerSupportFun u.val,z.val⟫ / K.innerSupportFun u.val
  refine ⟨z.val - a • u.val,?_,?_⟩
  · have hh := Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.property
    have hg : gram u.val (z.val - a • u.val) = ‖z.val‖ ^ 2 := by
      simp only [gram,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
        real_inner_comm z.val u.val,hh,real_inner_self_eq_norm_sq u.val,real_inner_self_eq_norm_sq z.val,norm_eq_of_mem_sphere u]
      ring
    rw [hg]
    exact pow_pos (norm_pos_iff.mpr (fun h ↦ hz (Subtype.ext h))) _
  · rw [inner_sub_right,real_inner_smul_right,
      inner_gradient_self_eq (isC2Plus_iff.mp hK.isC2Plus).1
        (fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc) (unit_ne u)]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (supp_pos h0 (unit_ne u)).ne').symm

/-- At a maximum of h(u)/h(−u), the two supporting points are collinear. -/
theorem antipodal_pair (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K) :
    ∃ x v : E 2, 0 < gram x v ∧ K.innerSupportFun (-x) ≤ K.innerSupportFun x ∧
      ⟪gradient K.innerSupportFun x,v⟫ = 0 ∧ ⟪gradient K.innerSupportFun (-x),v⟫ = 0 := by
  let R (u : Sphere 2) := K.innerSupportFun u.val / K.innerSupportFun (-u.val)
  have hc : Continuous K.innerSupportFun := by
    simpa only [← funext (supportFn_eq_innerSupportFun K)] using continuous_supportFn K
  have hr : Continuous R := (hc.comp continuous_subtypeVal).div
    (hc.comp continuous_subtypeVal.neg) (fun u ↦ (supp_pos h0 (neg_ne_zero.mpr (unit_ne u))).ne')
  have := sphere_nonempty (n := 2) le_rfl
  obtain ⟨u,hu⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hr.continuousOn
  have ha := supp_pos h0 (unit_ne u)
  have hb := supp_pos h0 (neg_ne_zero.mpr (unit_ne u))
  have hm (x : E 2) : K.innerSupportFun x ≤ R u * K.innerSupportFun (-x) := by
    by_cases hx : x = 0
    · simp [hx]
    obtain ⟨y,hy⟩ := normalize_dir x hx
    have hh := (div_le_iff₀ (supp_pos h0 (neg_ne_zero.mpr (unit_ne y)))).mp (hu.2 (mem_univ y))
    rw [hy,← smul_neg,K.innerSupportFun_smul_of_nonneg _ (norm_nonneg _),
      K.innerSupportFun_smul_of_nonneg _ (norm_nonneg _),mul_left_comm]
    exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)
  obtain ⟨v,hg,hv⟩ := tangent_exists hK h0 u
  refine ⟨u.val,v,hg,?_,hv,?_⟩
  · have hh := hm (-u.val)
    unfold R at hh
    rw [neg_neg,div_mul_eq_mul_div,le_div_iff₀ hb] at hh
    nlinarith
  · have ha' : HasDerivAt (fun t : ℝ ↦ K.innerSupportFun (u.val + t • v)) 0 0 := by
      rw [inner_gradient_left] at hv
      have hd := line_derivative u.val v 0
      have hh : HasFDerivAt K.innerSupportFun (fderiv ℝ K.innerSupportFun u.val)
          (u.val + (0:ℝ) • v) := by
        simpa using (supp_derivative hK (unit_ne u)).hasFDerivAt
      have h := hh.comp_hasDerivAt (f := fun t : ℝ ↦ u.val + t • v) 0 hd
      rw [hv] at h
      exact h
    have hb' : HasDerivAt (fun t : ℝ ↦ K.innerSupportFun (-(u.val + t • v)))
        (-⟪gradient K.innerSupportFun (-u.val),v⟫) 0 := by
      have hh : HasFDerivAt K.innerSupportFun (fderiv ℝ K.innerSupportFun (-u.val))
          (-(u.val + (0:ℝ) • v)) := by
        simpa using (supp_derivative hK (neg_ne_zero.mpr (unit_ne u))).hasFDerivAt
      rw [inner_gradient_left,← map_neg]
      exact hh.comp_hasDerivAt (f := fun t : ℝ ↦ -(u.val + t • v)) 0 (line_derivative u.val v 0).neg
    have hs : IsLocalMax (fun t : ℝ ↦ K.innerSupportFun (u.val + t • v) -
        R u * K.innerSupportFun (-(u.val + t • v))) 0 := by
      refine Filter.Eventually.of_forall fun t ↦ ?_
      dsimp only
      rw [zero_smul,add_zero,show R u * _ = K.innerSupportFun u.val from div_mul_cancel₀ _ hb.ne',
        sub_self]
      exact sub_nonpos.mpr (hm _)
    have h := hs.hasDerivAt_eq_zero (ha'.sub (hb'.const_mul (R u)))
    rw [zero_sub,neg_eq_zero,mul_neg,neg_eq_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (div_pos ha hb).ne'


private theorem compare_scales {A B C a b D : ℝ} (_hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hD : 0 < D) (hm : 0 < m) (hM : 0 < M) (hBC : B ≤ C) (hCA : C ≤ A) :
    B ^ 2 * a ^ 2 + m * D / A ^ 2 * b ^ 2 ≤ C ^ 2 * a ^ 2 + m * D / C ^ 2 * b ^ 2 ∧
    C ^ 2 * a ^ 2 + M * D / C ^ 2 * b ^ 2 ≤ A ^ 2 * a ^ 2 + M * D / B ^ 2 * b ^ 2 := by
  constructor <;> gcongr

/-- The two half-ellipses share the transverse directions ±v. -/
theorem ellipse_pair (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K)
    (hm : 0 < m) (hmM : m ≤ M) (hR : ∀ u, m ≤ density (-2) K u ∧ density (-2) K u ≤ M)
    {x v : E 2} (hg : 0 < gram x v) (hle : K.innerSupportFun (-x) ≤ K.innerSupportFun x)
    (hv : ⟪gradient K.innerSupportFun x,v⟫ = 0)
    (hw : ⟪gradient K.innerSupportFun (-x),v⟫ = 0) :
    let A := K.innerSupportFun x
    let B := K.innerSupportFun (-x)
    let D := gram x v
    A ^ 2 / B ^ 2 ≤ M / m ∧
    ∀ a b : ℝ, B ^ 2 * a ^ 2 + m * D / A ^ 2 * b ^ 2 ≤ K.innerSupportFun (a • x + b • v) ^ 2 ∧
      K.innerSupportFun (a • x + b • v) ^ 2 ≤ A ^ 2 * a ^ 2 + M * D / B ^ 2 * b ^ 2 := by
  dsimp only
  have he : gram (-x) v = gram x v := by simp [gram]
  have hA := supp_pos h0 (gram_ne hg)
  have hB := supp_pos h0 (neg_ne_zero.mpr (gram_ne hg))
  have hl {a : ℝ} := half_ellipse hK h0 hm hR hg hv (a := a)
  have hr {a : ℝ} := half_ellipse hK h0 hm hR (he.symm ▸ hg : 0 < gram (-x) v) hw (a := a)
  simp_rw [he] at hr
  constructor
  · have h := (hr (a := 0) le_rfl 1).1.trans (by
      simpa only [zero_smul] using (hl (a := 0) le_rfl 1).2)
    norm_num at h
    rw [div_le_div_iff₀ (pow_pos hB _) (pow_pos hA _)] at h
    rw [div_le_div_iff₀ (pow_pos hB _) hm]
    apply le_of_mul_le_mul_left _ hg
    linarith only [h]
  · intro a b
    have hc {C : ℝ} := compare_scales (C := C) (m := m) (M := M) (a := a) (b := b) hA hB (D := gram x v)
    rcases le_total 0 a with ha|ha
    · have h := hc hA hg hm (hm.trans_le hmM) hle le_rfl
      exact ⟨h.1.trans (hl ha b).1,(hl ha b).2.trans h.2⟩
    · have h := hc hB hg hm (hm.trans_le hmM) le_rfl hle
      have hh := hr (neg_nonneg.mpr ha) b
      rw [neg_smul,smul_neg,neg_neg,neg_sq] at hh
      exact ⟨h.1.trans hh.1,hh.2.trans h.2⟩


end

namespace Sharp

def diagonal (a b : ℝ) : E 2 →ₗ[ℝ] E 2 := Matrix.toEuclideanLin !![a,0;0,b]

theorem det_diag (a b : ℝ) : LinearMap.det (diagonal a b) = a*b := by
  simp [diagonal,Matrix.toEuclideanLin,LinearMap.det_toLpLin,Matrix.det_fin_two]

theorem diag₀ (a b : ℝ) (x : E 2) : diagonal a b x 0 = a * x 0 := by
  simp [diagonal,Matrix.toEuclideanLin,Matrix.toLpLin_apply,
    dotProduct,Fin.sum_univ_two]

theorem diag₁ (a b : ℝ) (x : E 2) : diagonal a b x 1 = b * x 1 := by
  simp [diagonal,Matrix.toEuclideanLin,Matrix.toLpLin_apply,
    dotProduct,Fin.sum_univ_two]

theorem norm_sq (x : E 2) : ‖x‖^2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]

end Sharp

theorem disk_area : vol (unitBall 2) = Real.pi := GaussFlow.disk_area

def axes (a b : ℝ) : ConvexBody (E 2) :=
  linearImage (LinearMap.adjoint (Sharp.diagonal a b)) (unitBall 2)

theorem support_adjoint (A : E 2 →ₗ[ℝ] E 2) (u : E 2) :
    supportFn (linearImage (LinearMap.adjoint A) K) u = supportFn K (A u) := by
  apply le_antisymm
  · rw [supportFn_le_iff]
    rintro _ ⟨y,hy,rfl⟩
    rw [LinearMap.adjoint_inner_left]
    exact inner_le_supportFn hy _
  · obtain ⟨y,hy,he⟩ := exists_mem_supportFn_eq K (A u)
    have h := inner_le_supportFn
      (K := linearImage (LinearMap.adjoint A) K)
      (x := LinearMap.adjoint A y) ⟨y,hy,rfl⟩ u
    rwa [LinearMap.adjoint_inner_left,he] at h

theorem support_axes (a b : ℝ) (u : Sphere 2) :
    supportOnSphere (axes a b) u = ‖Sharp.diagonal a b u.val‖ := by
  rw [axes,supportOnSphere,support_adjoint,supportFn_unitBall]

theorem support_axes_sq (a b : ℝ) (u : Sphere 2) :
    supportOnSphere (axes a b) u ^ 2 = a^2 * u.val 0 ^ 2 + b^2 * u.val 1 ^ 2 := by
  rw [support_axes,Sharp.norm_sq,Sharp.diag₀,Sharp.diag₁,mul_pow,mul_pow]

theorem area_axes {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : vol (axes a b) = a*b*Real.pi := by
  rw [axes,vol_linearImage,LinearMap.det_adjoint,star_trivial,Sharp.det_diag,
    abs_of_pos (mul_pos ha hb),disk_area]

private def wedge (x v : E 2) := x 0 * v 1 - x 1 * v 0

private theorem gram_wedge (x v : E 2) : gram x v = wedge x v ^ 2 := by
  simp [gram,wedge,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,
    Fin.sum_univ_two]
  rw [Sharp.norm_sq,Sharp.norm_sq]
  ring

private def chart (x v : E 2) (c d : ℝ) : E 2 →ₗ[ℝ] E 2 :=
  Matrix.toEuclideanLin !![c * x 0,d * v 0;c * x 1,d * v 1]

private theorem chart_apply (x v : E 2) (c d : ℝ) (u : E 2) :
    chart x v c d u = (c * u 0) • x + (d * u 1) • v := by
  ext i
  fin_cases i <;>
    simp [chart,Matrix.toEuclideanLin,Matrix.toLpLin_apply,dotProduct,Fin.sum_univ_two] <;> ring

private theorem det_chart (x v : E 2) (c d : ℝ) :
    LinearMap.det (chart x v c d) = c * d * wedge x v := by
  simp [chart,wedge,Matrix.toEuclideanLin,LinearMap.det_toLpLin,Matrix.det_fin_two]
  ring

private theorem change_axes {R A D : ℝ} (ha : 0 < A) (hr : 0 < R) (hd : D ≠ 0)
    {t : ℝ} (ht : 0 < t) (u w : ℝ) :
    A ^ 2 * (R / A * u) ^ 2 + t ^ 3 * D ^ 2 / A ^ 2 * (A / (D * R) * w) ^ 2 =
      R ^ 2 * u ^ 2 + (t ^ (3/2 : ℝ) / R) ^ 2 * w ^ 2 := by
  have he : (t ^ (3/2 : ℝ)) ^ 2 = t ^ 3 := by
    rw [← Real.rpow_mul_natCast ht.le]
    norm_num
  rw [div_pow,he]
  field_simp

private theorem scale_outer {M : ℝ} (hM : 0 < M) :
    M ^ (3/2 : ℝ) / M ^ (3/4 : ℝ) = M ^ (3/4 : ℝ) := by
  rw [← Real.rpow_sub hM]
  norm_num

theorem ellipse_chart (hK : K.IsSmoothStrictlyConvex) (h0 : HasOriginInInterior K)
    (hs : IsOriginSymmetric K) (hm : 0 < m) (hM : 0 < M)
    (hd : ∀ u, m^3 ≤ density (-2) K u ∧ density (-2) K u ≤ M^3) :
    let R := M ^ (3/4 : ℝ)
    let r := m ^ (3/2 : ℝ) / R
    ∃ T : E 2 ≃ₗ[ℝ] E 2, LinearMap.det T.toLinearMap = 1 ∧
      axes R r ≤ linearImage T.toLinearMap K ∧ linearImage T.toLinearMap K ≤ axes R R := by
  intro R r
  obtain ⟨x,v,hg,hle,hv,hw⟩ := antipodal_pair hK h0
  have he := supportFn_neg_of_symmetric hs x
  rw [supportFn_eq_innerSupportFun,supportFn_eq_innerSupportFun] at he
  let A := K.innerSupportFun x
  let D := wedge x v
  have ha : 0 < A := supp_pos h0 (gram_ne hg)
  have hr : 0 < R := Real.rpow_pos_of_pos hM _
  have hn : D ≠ 0 := by
    rw [gram_wedge] at hg
    exact (sq_pos_iff.mp hg)
  let F := chart x v (R/A) (A/(D*R))
  have hdet : LinearMap.det (LinearMap.adjoint F) = 1 := by
    rw [LinearMap.det_adjoint,star_trivial,det_chart]
    change R/A * (A/(D*R)) * D = 1
    field_simp
  let T := LinearMap.equivOfDetNeZero _ (hdet.trans_ne one_ne_zero)
  have ht := hasOriginInInterior_linearImage (A := T) h0
  have hbound (u : Sphere 2) :
      supportOnSphere (axes R r) u ≤ supportOnSphere (linearImage T.toLinearMap K) u ∧
      supportOnSphere (linearImage T.toLinearMap K) u ≤ supportOnSphere (axes R R) u := by
    have hh := (ellipse_pair hK h0 (pow_pos hm 3) ((hd u).1.trans (hd u).2) hd hg hle hv hw).2
      (R/A * u.val 0) (A/(D*R) * u.val 1)
    have hF : K.innerSupportFun ((R/A * u.val 0) • x + (A/(D*R) * u.val 1) • v) =
        supportOnSphere (linearImage T.toLinearMap K) u := by
      change _ = supportFn (linearImage (LinearMap.adjoint F) K) u.val
      rw [support_adjoint,supportFn_eq_innerSupportFun,chart_apply]
    rw [he,hF,gram_wedge,change_axes ha hr hn hm,change_axes ha hr hn hM,scale_outer hM,
      ← support_axes_sq,← support_axes_sq] at hh
    have hp := supportOnSphere_pos_of_hasOriginInInterior ht u
    have hp' : 0 ≤ supportOnSphere (axes R R) u := by rw [support_axes]; positivity
    exact ⟨le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hp.le hh.1,
      le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hp' hh.2⟩
  exact ⟨T,hdet,le_iff_supportOnSphere_le.mpr fun u ↦ (hbound u).1,
    le_iff_supportOnSphere_le.mpr fun u ↦ (hbound u).2⟩

end CentroAffine.Conic
