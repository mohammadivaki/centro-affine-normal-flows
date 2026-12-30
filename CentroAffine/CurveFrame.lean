import CentroAffine.CurveGeometry

/-! # The affine curvature and the support identity on p. 1193 -/

noncomputable section
open Real
open scoped RealInnerProductSpace ContDiff
namespace CentroAffine.Curve
open CentroAffine.Geometry (Space)
open GaussFlow.Circle (u tangent du dtangent)
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {h : Profile} {v w : ℝ → Space}

def μ (h : Profile) (x : ℝ) := det (normal h x) (affD h (normal h) x)

theorem γ_smooth_space (hh : Oval h) : ContDiff ℝ ∞ (γ h) := by
  have hn := (contDiff_infty_iff_deriv.mp GaussFlow.Circle.smooth_u).2
  rw [show deriv (fun y => (u y).val) = fun y => (tangent y).val from
    funext fun y => (du y).deriv] at hn
  exact (hh.smooth.smul GaussFlow.Circle.smooth_u).add
    ((contDiff_infty_iff_deriv.mp hh.smooth).2.smul hn)

theorem affD_smooth (hh : Oval h) (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (affD h v) :=
  (hh.ds_smooth.inv fun x => (hh.ds_pos x).ne').smul (contDiff_infty_iff_deriv.mp hv).2

private theorem component {y : ℝ} (hv : ContDiff ℝ ∞ v) (i : Fin 2) :
    HasDerivAt (fun x => v x i) (deriv v y i) y :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt y
    (((contDiff_infty_iff_deriv.mp hv).1 y).hasDerivAt)

theorem det_deriv (h : Profile) (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (x : ℝ) :
    dAff h (fun y => det (v y) (w y)) x =
      det (affD h v x) (w x) + det (v x) (affD h w x) := by
  have hD := ((component (y := x) hv 0).fun_mul (component hw 1)).fun_sub
    ((component hv 1).fun_mul (component hw 0))
  rw [dAff, show deriv (fun y => det (v y) (w y)) x = _ from hD.deriv]
  simp [affD,det]
  ring

private theorem plucker (a b c d : Space) :
    det a d * det b c = det a c * det b d - det a b * det c d := by
  unfold det
  ring

theorem affine_curvature (hh : Oval h) (x : ℝ) :
    dAff h (dAff h (sigma h)) x + sigma h x * μ h x = 1 := by
  have hg := γ_smooth_space hh
  have ht := affD_smooth hh hg
  have hn : ContDiff ℝ ∞ (normal h) := affD_smooth hh ht
  have h₁ : dAff h (sigma h) = fun y => det (γ h y) (normal h y) := by
    funext y
    rw [show sigma h = _ from (funext (affine_support hh)).symm,
      det_deriv h hg ht, show det (affD h (γ h) y) (affD h (γ h) y) = 0 by
        unfold det; ring,zero_add]
    rfl
  have h₂ : det (affD h (γ h) x) (affD h (normal h) x) = 0 := by
    have hc := det_deriv h ht hn x
    change dAff h (fun y => det (affD h (γ h) y) (normal h y)) x =
      det (normal h x) (normal h x) + det (affD h (γ h) x) (affD h (normal h) x) at hc
    rw [funext (affine_frame hh),show det (normal h x) (normal h x) = 0 by unfold det; ring,
      zero_add] at hc
    rw [← hc]
    simp [dAff]
  have h₃ := plucker (γ h x) (affD h (γ h) x) (normal h x) (affD h (normal h) x)
  rw [affine_frame hh,affine_support hh,h₂] at h₃
  rw [h₁,det_deriv h hg hn]
  change det (affD h (γ h) x) (normal h x) + det (γ h x) (affD h (normal h) x) +
    sigma h x * μ h x = 1
  rw [affine_frame hh,μ]
  linarith only [h₃]

end CentroAffine.Curve
