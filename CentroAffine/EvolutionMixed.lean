import CentroAffine.Base

/-! # The angular derivatives in Lemma 2.1

Time and angle are independent variables in the Gauss parametrization.
We commute their derivatives by symmetry of the second Fréchet derivative.
-/

noncomputable section
open Real Set Filter Topology
open scoped ContDiff
namespace CentroAffine
set_option maxHeartbeats 1500000

private theorem angular_eq (f : Family) (t x : ℝ)
    (hf : DifferentiableAt ℝ f.uncurry (t,x)) :
    deriv (f t) x = fderiv ℝ f.uncurry (t,x) (0,1) :=
  (hf.hasFDerivAt.comp_hasDerivAt x (f := fun y => (t,y))
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))).deriv

private theorem temporal_eq (f : Family) (t x : ℝ)
    (hf : DifferentiableAt ℝ f.uncurry (t,x)) :
    deriv (fun v => f v x) t = fderiv ℝ f.uncurry (t,x) (1,0) :=
  (hf.hasFDerivAt.comp_hasDerivAt t (f := fun v => (v,x))
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))).deriv

theorem smooth_deriv (f : Family) (t x : ℝ) (hf : ContDiffAt ℝ ∞ f.uncurry (t,x)) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun u => deriv (f u))) (t,x) := by
  apply ((hf.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := ((0,1) : ℝ × ℝ)))).congr_of_eventuallyEq
  filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp)] with z hz
  exact angular_eq f z.1 z.2 hz.differentiableAt_one

theorem smooth_dt (f : Family) (t x : ℝ) (hf : ContDiffAt ℝ ∞ f.uncurry (t,x)) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun u y => deriv (fun v => f v y) u)) (t,x) := by
  apply ((hf.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := ((1,0) : ℝ × ℝ)))).congr_of_eventuallyEq
  filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp)] with z hz
  exact temporal_eq f z.1 z.2 hz.differentiableAt_one

theorem smooth_r (f : Family) (t x : ℝ) (hf : ContDiffAt ℝ ∞ f.uncurry (t,x)) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun u => r (f u))) (t,x) :=
  (smooth_deriv (fun u => deriv (f u)) t x (smooth_deriv f t x hf)).add hf

theorem smooth_speed (p : ℝ) (f : Family) (t x : ℝ) (hf : ContDiffAt ℝ ∞ f.uncurry (t,x))
    (h : 0 < f t x) (hr : 0 < r (f t) x) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun u => speed p (f u))) (t,x) :=
  (hf.rpow_const_of_ne (p := 1-3*p/(p+2)) h.ne').mul
    ((smooth_r f t x hf).rpow_const_of_ne (p := -(p/(p+2))) hr.ne')

private theorem mixed_deriv_finite (f : Family) (t x : ℝ)
    (hf : ContDiffAt ℝ 2 f.uncurry (t,x)) :
    deriv (fun v => deriv (f v) x) t = deriv (fun y => deriv (fun v => f v y) t) x := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have hev := (hf.of_le (m := 1) (by norm_num)).eventually (by simp)
  have he₁ : (fun v => deriv (f v) x) =ᶠ[𝓝 t]
      fun v => fderiv ℝ f.uncurry (v,x) (0,1) := by
    have hc : ContinuousAt (fun v : ℝ => (v,x)) t := by fun_prop
    filter_upwards [hc.eventually hev] with v hv
    exact angular_eq f v x hv.differentiableAt_one
  have he₂ : (fun y => deriv (fun v => f v y) t) =ᶠ[𝓝 x]
      fun y => fderiv ℝ f.uncurry (t,y) (1,0) := by
    have hc : ContinuousAt (fun y : ℝ => (t,y)) x := by fun_prop
    filter_upwards [hc.eventually hev] with y hy
    exact temporal_eq f t y hy.differentiableAt_one
  have h₁ := (hd.comp_hasDerivAt t (f := fun v => (v,x)) ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))).clm_apply
    (hasDerivAt_const t ((0,1) : ℝ × ℝ))
  have h₂ := (hd.comp_hasDerivAt x (f := fun y => (t,y)) ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))).clm_apply
    (hasDerivAt_const x ((1,0) : ℝ × ℝ))
  rw [he₁.deriv_eq, he₂.deriv_eq]
  exact h₁.deriv.trans (by
    simp only [map_zero, add_zero]
    exact (hf.isSymmSndFDerivAt (by simp) (1,0) (0,1)).trans
      (by simpa only [map_zero,add_zero,Function.comp_apply] using h₂.deriv.symm))

theorem mixed_deriv (f : Family) (t x : ℝ) (hf : ContDiffAt ℝ ∞ f.uncurry (t,x)) :
    deriv (fun v => deriv (f v) x) t = deriv (fun y => deriv (fun v => f v y) t) x :=
  mixed_deriv_finite f t x (hf.of_le (by simp))

theorem mixed_deriv_two (f : Family) (t x : ℝ) (hf : ContDiffAt ℝ ∞ f.uncurry (t,x)) :
    deriv (fun v => deriv (deriv (f v)) x) t =
      deriv (deriv (fun y => deriv (fun v => f v y) t)) x := by
  rw [mixed_deriv (fun v => deriv (f v)) t x (smooth_deriv f t x hf)]
  apply Filter.EventuallyEq.deriv_eq
  have hc : ContinuousAt (fun y : ℝ => (t,y)) x := by fun_prop
  filter_upwards [hc.eventually ((hf.of_le (m := 2) (by simp)).eventually (by simp))] with y hy
  exact mixed_deriv_finite f t y hy

/-- Lemma 2.1 for a general velocity in Gauss coordinates. -/
theorem radius_variation (f : Family) (t : ℝ) (v : Profile)
    (hf : ∀ x, ContDiffAt ℝ ∞ f.uncurry (t,x))
    (he : ∀ y, HasDerivAt (fun u => f u y) (-v y) t) (x : ℝ) :
    HasDerivAt (fun u => r (f u) x) (-r v x) t := by
  have h := smooth_deriv (fun a => deriv (f a)) t x (smooth_deriv f t x (hf x))
  have ht : DifferentiableAt ℝ (fun a => deriv (deriv (f a)) x) t :=
    (h.differentiableAt (by simp)).comp t (f := fun a => (a,x))
      (differentiableAt_id.prodMk (differentiableAt_const _))
  apply (ht.hasDerivAt.fun_add (he x)).congr_deriv
  rw [mixed_deriv_two _ _ _ (hf x), show (fun y => deriv (fun v => f v y) t) = -v from
    funext fun y => (he y).deriv]
  rw [show deriv (-v) = -deriv v from funext (fun _ => deriv.neg), deriv.neg, r]
  ring

theorem Flow.radius_deriv {p T t : ℝ} {s : Family} (F : Flow p T s) (ht : t < T) (x : ℝ) :
    HasDerivAt (fun v => r (s v) x) (-r (speed p (s t)) x) t :=
  radius_variation s t _ (F.smooth t ht) (F.eqn t ht) x

end CentroAffine
