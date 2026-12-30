import CentroAffine.HarnackAlgebra
import CentroAffine.EvolutionMixed
import CentroAffine.Regular

/-! # Evolution at fixed normal angle, pp. 1190–1192 -/

noncomputable section
open Real Set
open scoped ContDiff
namespace CentroAffine.Harnack
set_option maxHeartbeats 1500000

variable {p t x : ℝ} {s : Family} {u : Profile}

/-- The assumptions of Lemma 2.1 at one time. -/
structure Slice (p : ℝ) (s : Family) (t : ℝ) : Prop where
  smooth : ∀ y, ContDiffAt ℝ ∞ s.uncurry (t,y)
  oval : Oval (s t)
  eqn : ∀ y, HasDerivAt (fun v => s v y) (-speed p (s t) y) t

theorem speed_pos (hu : Oval u) (p x : ℝ) : 0 < speed p u x :=
  mul_pos (rpow_pos_of_pos (hu.pos x) _) (rpow_pos_of_pos (hu.radius x) _)

theorem Slice.radius (h : Slice p s t) (x : ℝ) :
    HasDerivAt (fun v => r (s v) x) (-r (speed p (s t)) x) t :=
  radius_variation _ _ _ h.smooth h.eqn x

/-- Formula (2.2), with Q written as r applied to the speed. -/
theorem Slice.speed_time (h : Slice p s t) (x : ℝ) :
    HasDerivAt (fun v => speed p (s v) x) (-P p (s t) x) t := by
  have hs := h.oval.pos x
  have hr := h.oval.radius x
  have hu := (h.eqn x).rpow_const (p := 1-3*p/(p+2)) (Or.inl hs.ne')
  have hv := (h.radius x).rpow_const (p := -(p/(p+2))) (Or.inl hr.ne')
  apply (hu.mul hv).congr_deriv
  rw [Real.rpow_sub_one hs.ne', Real.rpow_sub_one hr.ne', P,
    show b (α p) = 1-3*p/(p+2) by unfold b α; ring]
  unfold speed α
  ring

theorem Slice.Q_time (h : Slice p s t) (x : ℝ) :
    HasDerivAt (fun v => r (speed p (s v)) x) (-r (P p (s t)) x) t :=
  radius_variation (fun v => speed p (s v)) t _
    (fun y => smooth_speed p s t y (h.smooth y) (h.oval.pos y) (h.oval.radius y))
    h.speed_time x

private theorem first_evolution {a f s ρ z q w : ℝ} (hs : 0 < s) (hr : 0 < ρ)
    (hz : z = b a*f^2/s + a*f*q/ρ) :
    (b a*(2*f*(-z))*s-b a*f^2*(-f))/s^2 +
      ((a*(-z)*q+a*f*(-w))*ρ-a*f*q*(-q))/ρ^2 =
    -(1+3*a)*(1+6*a)*f^3/s^2 - 3*a*(1+3*a)*f^2*q/(s*ρ)
      - a*(a-1)*f*q^2/ρ^2 - a*f*w/ρ := by
  rw [hz]
  unfold b
  field_simp
  ring

/-- Lemma 2.2, with P and its second angular derivative grouped as r P. -/
theorem lemma_2_2 (hp : 1 ≤ p) (h : Slice p s t) (x : ℝ) :
    HasDerivAt (fun v => P p (s v) x)
      (evolution (α p) (speed p (s t) x) (s t x) (r (s t) x)
        (P p (s t) x) (r (P p (s t)) x)) t := by
  have hs := h.oval.pos x
  have hr := h.oval.radius x
  have hf := speed_pos h.oval p x
  have H := h.speed_time x
  have H₁ := ((H.fun_pow 2).const_mul (b (α p))).fun_div (h.eqn x) hs.ne'
  have H₂ := ((H.const_mul (α p)).fun_mul (h.Q_time x)).fun_div (h.radius x) hr.ne'
  apply (H₁.fun_add H₂).congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  refine Eq.trans ?_ (eliminate (q := r (speed p (s t)) x) (alpha_neg hp) hf hs hr rfl)
  exact first_evolution (z := P p (s t) x) hs hr rfl

end CentroAffine.Harnack
