import CentroAffine.CurveGeometry

/-! # Reconstruction from angular coordinates

A smooth positive π-periodic profile for which h″ + h is positive is
precisely the support function of an origin-symmetric smooth body of
positive curvature. In particular no condition on the time slices
beyond those in the scalar flow is required to recover a body.
-/

noncomputable section
open Real Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise Gradient
open GaussFlow.Circle (u tangent du)
open CentroAffine.Curve (γ γ_deriv decompose)
namespace CentroAffine.Geometry
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000

variable {f : Profile}

private theorem peak {g : ℝ → ℝ} (hc : Continuous g) (hp : Function.Periodic g (2*π)) :
    ∃ x, ∀ t, g t ≤ g x := by
  obtain ⟨x,_,hx⟩ := (isCompact_Icc (a := 0) (b := 2*π)).exists_isMaxOn
    ⟨0,le_rfl,by positivity⟩ hc.continuousOn
  refine ⟨x,fun t => ?_⟩
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2*π) t 0
  rw [zero_add] at hn
  rw [← hp.sub_zsmul_eq (x := t) n]
  exact hx (Ico_subset_Icc_self hn)

private theorem tangent_pair (t x : ℝ) :
    ⟪(tangent t).val,(u x).val⟫ = sin (x-t) := by
  simp [PiLp.inner_apply,Fin.sum_univ_two,sin_sub]
  ring

private theorem contact (t : ℝ) : ⟪γ f t,(u t).val⟫ = f t := by
  rw [γ,inner_add_left,real_inner_smul_left,real_inner_smul_left,tangent_pair,
    sub_self,sin_zero,mul_zero,add_zero,real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp (u t).property,one_pow,mul_one]

private theorem contact_le (h : Oval f) (t x : ℝ) : ⟪γ f t,(u x).val⟫ ≤ f x := by
  let g (s : ℝ) := ⟪γ f s,(u x).val⟫
  have hd (s : ℝ) : HasDerivAt g (r f s * sin (x-s)) s := by
    simpa only [real_inner_smul_left,tangent_pair,inner_zero_right,zero_add] using
      (γ_deriv h s).inner ℝ (hasDerivAt_const s (u x).val)
  have hp : Function.Periodic g (2*π) := by
    intro s
    have ht : (tangent (s+2*π)).val = (tangent s).val := by
      ext i
      fin_cases i <;> simp
    simp only [g,γ,ht,GaussFlow.Circle.periodic s,period_two h.periodic s,
      period_two (periodic_deriv h.periodic) s]
  obtain ⟨z,hz⟩ := peak (continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt) hp
  have hm : IsLocalMax g z := Eventually.of_forall hz
  have he := (mul_eq_zero.mp (hm.hasDerivAt_eq_zero (hd z))).resolve_left (h.radius z).ne'
  obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp he
  have hf : f z = f x := by
    rw [← h.periodic.sub_zsmul_eq (x := x) n,zsmul_eq_mul,hn,sub_sub_cancel]
  refine (hz t).trans ?_
  change ⟪γ f z,(u x).val⟫ ≤ f x
  rw [γ,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    tangent_pair,he,mul_zero,add_zero,hf]
  exact mul_le_of_le_one_right (h.pos x).le
    ((real_inner_le_norm _ _).trans (by simp))

private theorem radial {y : Space} (hy : y ≠ 0) : ∃ t, y = ‖y‖ • (u t).val := by
  let v : Direction := ⟨‖y‖⁻¹ • y,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hy)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)])⟩
  obtain ⟨t,ht⟩ := GaussFlow.Circle.surjective v
  exact ⟨t,by rw [ht]; exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr hy) y).symm⟩

private def halfspaces (h : Oval f) : ConvexBody Space where
  carrier := {y | ∀ t, ⟪y,(u t).val⟫ ≤ f t}
  convex' := by
    intro y hy z hz a b ha hb he t
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hy t) ha)
      (mul_le_mul_of_nonneg_left (hz t) hb)).trans_eq (by rw [← add_mul,he,one_mul])
  isCompact' := by
    obtain ⟨x,hx⟩ := peak h.smooth.continuous (period_two h.periodic)
    refine (isCompact_closedBall (0 : Space) (f x)).of_isClosed_subset ?_ ?_
    · rw [ofPred_forall]
      exact isClosed_iInter fun t => isClosed_le (continuous_id.inner continuous_const)
        continuous_const
    · intro y hy
      rw [mem_closedBall_zero_iff]
      by_cases hz : y = 0
      · simpa only [hz,norm_zero] using (h.pos x).le
      obtain ⟨t,ht⟩ := radial hz
      have hh := hy t
      conv_lhs at hh => rw [ht]
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq,
        mem_sphere_zero_iff_norm.mp (u t).property,one_pow,mul_one] at hh
      exact hh.trans (hx t)
  nonempty' := ⟨γ f 0,contact_le h 0⟩

private theorem height_eq (h : Oval f) (x : ℝ) :
    (halfspaces h).innerSupportFun (u x).val = f x :=
  le_antisymm (ConvexBody.innerSupportFun_le_iff.mpr fun _ hy => hy x)
    ((contact (f := f) x).ge.trans
      (ConvexBody.inner_le_innerSupportFun _ (show γ f x ∈ halfspaces h from contact_le h x)))

private theorem chart (t : ℝ) (y : Space) (hy : 0 < ⟪y,(u t).val⟫) :
    let a := ⟪y,(u t).val⟫
    let b := ⟪y,(tangent t).val⟫
    let z := arctan (b/a)
    y = (a/cos z) • (u (t+z)).val := by
  intro a b z
  have hc : 0 < cos z := Real.cos_arctan_pos _
  have hs : a/cos z * sin z = b := by
    rw [div_mul_eq_mul_div, mul_div_assoc,← Real.tan_eq_sin_div_cos]
    exact (congrArg (a * ·) (Real.tan_arctan (b/a))).trans
      (mul_div_cancel₀ _ hy.ne')
  have hu : (u (t+z)).val = cos z • (u t).val + sin z • (tangent t).val := by
    ext i
    fin_cases i <;> simp [Real.sin_add,Real.cos_add] <;> ring
  rw [hu,smul_add,smul_smul,smul_smul,div_mul_cancel₀ _ hc.ne',hs]
  exact (decompose t y).symm

private theorem regular (h : Oval f) :
    ContDiffOn ℝ ∞ (halfspaces h).innerSupportFun {0}ᶜ := by
  intro x hx
  obtain ⟨t,ht⟩ := radial (show x ≠ 0 from hx)
  let a (y : Space) := ⟪y,(u t).val⟫
  let b (y : Space) := ⟪y,(tangent t).val⟫
  let z (y : Space) := arctan (b y / a y)
  have hp : 0 < a x := by
    change 0 < ⟪x,(u t).val⟫
    rw [ht,real_inner_smul_left,real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp (u t).property,one_pow,mul_one]
    exact norm_pos_iff.mpr hx
  have ha : ContDiffAt ℝ ∞ a x := contDiffAt_id.inner ℝ contDiffAt_const
  have hb : ContDiffAt ℝ ∞ b x := contDiffAt_id.inner ℝ contDiffAt_const
  have hz : ContDiffAt ℝ ∞ z x := (hb.div ha hp.ne').arctan
  have hs : ContDiffAt ℝ ∞ (fun y => (a y / cos (z y)) * f (t + z y)) x :=
    (ha.div hz.cos (Real.cos_arctan_pos _).ne').mul
      (h.smooth.contDiffAt.comp x (contDiffAt_const.add hz))
  apply ContDiffAt.contDiffWithinAt
  apply hs.congr_of_eventuallyEq
  filter_upwards [ha.continuousAt.eventually (lt_mem_nhds hp)] with y hy
  exact (congrArg (halfspaces h).innerSupportFun (chart t y hy)).trans
    (((halfspaces h).innerSupportFun_smul_of_nonneg _ (div_pos hy (Real.cos_arctan_pos _)).le).trans
      (congrArg (fun w => a y / cos (z y) * w) (height_eq h (t + z y))))

private theorem grad_eq (h : Oval f) (t : ℝ) :
    gradient (halfspaces h).innerSupportFun (u t).val = γ f t := by
  let H := (halfspaces h).innerSupportFun
  let L : Space →L[ℝ] ℝ := InnerProductSpace.toDual ℝ Space (γ f t)
  have hd : DifferentiableAt ℝ H (u t).val :=
    ((regular h).contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
      (show (u t).val ≠ 0 from norm_ne_zero_iff.mp (by simp)))).differentiableAt (by simp)
  have hm : IsLocalMin (fun y => H y - L y) (u t).val := by
    refine Eventually.of_forall fun y => ?_
    change (halfspaces h).innerSupportFun (u t).val - ⟪γ f t,(u t).val⟫ ≤ _
    rw [height_eq,contact,sub_self,sub_nonneg]
    exact ConvexBody.inner_le_innerSupportFun _ (show γ f t ∈ halfspaces h from contact_le h t)
  exact (InnerProductSpace.toDual ℝ Space).injective
    (sub_eq_zero.mp (hm.hasFDerivAt_eq_zero (hd.hasGradientAt.hasFDerivAt.sub L.hasFDerivAt)))

private theorem strictly_convex (h : Oval f) : (halfspaces h).IsC2Plus := by
  refine ⟨(regular h).of_le (by simp),?_⟩
  intro w
  obtain ⟨t,rfl⟩ := GaussFlow.Circle.surjective w
  have hh := (regular h).contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
    (show (u t).val ≠ 0 from norm_ne_zero_iff.mp (by simp)))
  have hd : DifferentiableAt ℝ (gradient (halfspaces h).innerSupportFun) (u t).val :=
    (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.differentiableAt.comp _
      ((hh.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero)
  have hder := hd.hasFDerivAt.comp_hasDerivAt t (GaussFlow.Circle.du t)
  rw [show (gradient (halfspaces h).innerSupportFun ∘ fun x => (u x).val) = γ f
      from funext (grad_eq h)] at hder
  have hr := hder.unique (γ_deriv h t)
  intro v hv
  have he := decompose t v.val
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.property,zero_smul,zero_add] at he
  have heq : fderiv ℝ (gradient (halfspaces h).innerSupportFun) (u t).val v.val =
      r f t • v.val := by
    conv_lhs => rw [← he,map_smul,hr,smul_comm]
    rw [he]
  rw [heq,real_inner_smul_left,real_inner_self_eq_norm_sq]
  exact mul_pos (h.radius t) (sq_pos_of_pos (norm_pos_iff.mpr (fun hz => hv (Subtype.ext hz))))

theorem reconstruct (h : Oval f) : Planar f := by
  have hi : (0 : Space) ∈ interior (halfspaces h : Set Space) := by
    apply (halfspaces h).zero_mem_interior_iff_forall_sphere_pos.mpr
    intro w
    obtain ⟨t,rfl⟩ := GaussFlow.Circle.surjective w
    rw [height_eq]
    exact h.pos t
  let A : UnifiedFlow.Polar.Body 1 := ⟨halfspaces h,one_pos,hi,regular h,strictly_convex h⟩
  refine ⟨A,?_,funext fun t => (height_eq h t).symm⟩
  intro x hx t
  have he := hx (t+π)
  rw [GaussFlow.Circle.antipodal,inner_neg_right,h.periodic t] at he
  rw [inner_neg_left]
  exact he

end CentroAffine.Geometry

namespace CentroAffine

theorem Oval.planar {f : Profile} (h : Oval f) : Planar f := Geometry.reconstruct h

theorem Flow.planar {s : Family} {p T : ℝ} (F : Flow p T s) : ∀ t < T, Planar (s t) :=
  fun t ht => (F.oval t ht).planar

end CentroAffine
