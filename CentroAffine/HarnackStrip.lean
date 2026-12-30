import CentroAffine.HarnackEvolution
import CentroAffine.HarnackMaximum

/-! # The maximum principle for (2.1) -/

noncomputable section
open Real Set
open scoped ContDiff
namespace CentroAffine.Harnack
set_option maxHeartbeats 1500000

variable {p t : ℝ} {s : Family}

theorem Slice.smooth_P (h : Slice p s t) (x : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun u => P p (s u))) (t,x) := by
  have hs := h.smooth x
  have hr := smooth_r s t x hs
  have hf := smooth_speed p s t x hs (h.oval.pos x) (h.oval.radius x)
  have hq := smooth_r (fun v => speed p (s v)) t x hf
  exact (((contDiffAt_const (c := b (α p))).mul (hf.pow 2)).div hs
    (h.oval.pos x).ne').add ((((contDiffAt_const (c := α p)).mul hf).mul hq).div hr
      (h.oval.radius x).ne')

theorem Slice.smooth_R (h : Slice p s t) (start x : ℝ) :
    ContDiffAt ℝ ∞ (R p start s).uncurry (t,x) := by
  have hf := smooth_speed p s t x (h.smooth x) (h.oval.pos x) (h.oval.radius x)
  exact ((contDiffAt_fst.sub (contDiffAt_const (c := start))).mul (h.smooth_P x)).sub
    ((contDiffAt_const (c := k (α p))).mul hf)

theorem Slice.periodic_R (h : Slice p s t) (start : ℝ) :
    Function.Periodic (R p start s t) π := by
  have hf := h.oval.speed_periodic p
  have hq : Function.Periodic (r (speed p (s t))) π :=
    (periodic_deriv (periodic_deriv hf)).add hf
  intro x
  simp only [R,P,h.oval.periodic x,hf x,h.oval.r_periodic x,hq x]

def reaction (p : ℝ) (s : Family) (t x : ℝ) : ℝ :=
  coeff (α p) (speed p (s t) x) (s t x) (r (s t) x) (P p (s t) x)

theorem Slice.reaction_cont (h : Slice p s t) (x : ℝ) :
    ContinuousAt (reaction p s).uncurry (t,x) := by
  have hs := (h.smooth x).continuousAt
  have hr := (smooth_r s t x (h.smooth x)).continuousAt
  have hf := (smooth_speed p s t x (h.smooth x) (h.oval.pos x) (h.oval.radius x)).continuousAt
  have hP := (h.smooth_P x).continuousAt
  exact ((((continuousAt_const (y := -α p)).mul hf).div hr (h.oval.radius x).ne').sub
    (((continuousAt_const (y := (α p - 1)/α p)).mul hP).div hf
      (speed_pos h.oval p x).ne')).add
    (((continuousAt_const (y := D (α p))).mul hf).div hs (h.oval.pos x).ne')

private theorem dd_linear {f g : Profile} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (a b x : ℝ) :
    deriv (deriv (fun y => a*f y-b*g y)) x = a*(r f x-f x)-b*(r g x-g x) := by
  obtain ⟨hf',hf''⟩ := contDiff_infty_iff_deriv.mp hf
  obtain ⟨hg',hg''⟩ := contDiff_infty_iff_deriv.mp hg
  have he : deriv (fun y => a*f y-b*g y) = fun y => a*deriv f y - b*deriv g y :=
    funext fun y => (((hf' y).hasDerivAt.const_mul a).fun_sub
      ((hg' y).hasDerivAt.const_mul b)).deriv
  rw [he, (((hf''.differentiable (by simp) x).hasDerivAt.const_mul a).fun_sub
    ((hg''.differentiable (by simp) x).hasDerivAt.const_mul b)).deriv, r,r]
  ring

theorem Slice.at_max (h : Slice p s t) (hp : 1 ≤ p) {start : ℝ} (ht : start ≤ t)
    (x : ℝ) (hx : deriv (deriv (R p start s t)) x ≤ 0) :
    ∃ d : ℝ, HasDerivAt (fun v => R p start s v x) d t ∧
      d ≤ reaction p s t x * R p start s t x := by
  have hP : ContDiff ℝ ∞ (P p (s t)) := by
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    exact (h.smooth_P y).comp y (f := fun z => (t,z))
      (contDiffAt_const.prodMk contDiffAt_id)
  unfold R at hx
  rw [dd_linear hP (h.oval.speed_smooth p)] at hx
  have hd := (((hasDerivAt_id' t).sub_const start).fun_mul (lemma_2_2 hp h x)).fun_sub
    ((h.speed_time x).const_mul (k (α p)))
  refine ⟨_,hd,?_⟩
  simp only [one_mul, mul_neg, sub_neg_eq_add]
  exact at_maximum (alpha_bound hp) (speed_pos h.oval p x) (h.oval.pos x)
    (h.oval.radius x) (sub_nonneg.mpr ht) rfl hx



/-- Estimate for R on an arbitrary time slab in the existence interval. -/
theorem R_nonpos (hp : 1 ≤ p) {start : ℝ} (ht : start ≤ t)
    (F : ∀ v ∈ Icc start t, Slice p s v) (x : ℝ) : R p start s t x ≤ 0 := by
  refine periodic_maximum ht (R := R p start s) (c := reaction p s)
    (fun z hz => ((F z.1 hz.1).smooth_R start z.2).continuousAt.continuousWithinAt)
    (fun z hz => ((F z.1 hz.1).reaction_cont z.2).continuousWithinAt)
    (fun v hv => (F v hv).periodic_R start) ?_ ?_ x
  · intro y
    rw [R, sub_self, zero_mul, zero_sub]
    exact neg_nonpos.mpr (mul_pos (k_pos (alpha_neg hp))
      (speed_pos (F start (left_mem_Icc.mpr ht)).oval p y)).le
  · intro v hv
    exact (F v ⟨hv.1.le,hv.2⟩).at_max hp hv.1.le

end CentroAffine.Harnack
