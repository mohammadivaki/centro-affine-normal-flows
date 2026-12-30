import CentroAffine.GeometryBase
import CentroAffine.EvolutionGeometry

/-! # The affine frame in the angle of the outer unit normal

We compute the affine length element, tangent and normal from the angular
parametrization. The determinant convention is the one on p. 1193.
-/

noncomputable section
open Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open UnifiedFlow.Polar (Body)
open GaussFlow.Circle (u tangent du dtangent)
namespace CentroAffine.Curve
open CentroAffine.Geometry (Direction Space support)
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {h : Profile}

def det (v w : Space) := v 0 * w 1 - v 1 * w 0

def γ (h : Profile) (x : ℝ) : Space :=
  h x • (u x).val + deriv h x • (tangent x).val

def root (h : Profile) (x : ℝ) : ℝ := r h x ^ (1/3 : ℝ)

def affD (h : Profile) (v : ℝ → Space) (x : ℝ) := (ds h x)⁻¹ • deriv v x

def normal (h : Profile) := affD h (affD h (γ h))

theorem root_pos (hh : Oval h) (x : ℝ) : 0 < root h x :=
  Real.rpow_pos_of_pos (hh.radius x) _

theorem root_smooth (hh : Oval h) : ContDiff ℝ ∞ (root h) :=
  hh.r_smooth.rpow contDiff_const fun x => (hh.radius x).ne'

theorem root_sq (hh : Oval h) (x : ℝ) : root h x ^ 2 = ds h x := by
  rw [root, ← Real.rpow_mul_natCast (hh.radius x).le,ds]
  norm_num

theorem root_cube (hh : Oval h) (x : ℝ) : root h x ^ 3 = r h x := by
  rw [root, ← Real.rpow_mul_natCast (hh.radius x).le]
  norm_num

theorem det_frame (x : ℝ) : det (u x).val (tangent x).val = 1 := by
  simp only [det,GaussFlow.Circle.u₀,GaussFlow.Circle.u₁,GaussFlow.Circle.tangent₀,
    GaussFlow.Circle.tangent₁]
  nlinarith [Real.sin_sq_add_cos_sq x]

theorem decompose (x : ℝ) (v : Space) :
    ⟪v,(u x).val⟫ • (u x).val + ⟪v,(tangent x).val⟫ • (tangent x).val = v := by
  ext i
  fin_cases i <;> simp [PiLp.inner_apply,Fin.sum_univ_two]
  · linear_combination v 0 * Real.sin_sq_add_cos_sq x
  · linear_combination v 1 * Real.sin_sq_add_cos_sq x

theorem γ_deriv (hh : Oval h) (x : ℝ) :
    HasDerivAt (γ h) (r h x • (tangent x).val) x := by
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp hh.smooth
  have he := ((hd x).hasDerivAt.smul (du x)).add
    (((contDiff_infty_iff_deriv.mp hc).1 x).hasDerivAt.smul (dtangent x))
  apply he.congr_deriv
  unfold r
  module

theorem γ_deriv_eq (hh : Oval h) : deriv (γ h) = fun x => r h x • (tangent x).val :=
  funext fun x => (γ_deriv hh x).deriv

theorem γ_second (hh : Oval h) (x : ℝ) :
    HasDerivAt (deriv (γ h)) (r h x • (-(u x).val) + deriv (r h) x • (tangent x).val) x := by
  rw [γ_deriv_eq hh]
  exact ((contDiff_infty_iff_deriv.mp hh.r_smooth).1 x).hasDerivAt.smul (dtangent x)

theorem γ_det (hh : Oval h) (x : ℝ) :
    det (deriv (γ h) x) (deriv (deriv (γ h)) x) = r h x ^ 2 := by
  rw [(γ_second hh x).deriv,(γ_deriv hh x).deriv]
  simp [det]
  linear_combination (r h x ^ 2) * Real.sin_sq_add_cos_sq x

theorem length_element (hh : Oval h) (x : ℝ) :
    det (deriv (γ h) x) (deriv (deriv (γ h)) x) ^ (1/3:ℝ) = ds h x := by
  rw [γ_det hh, ← Real.rpow_natCast_mul (hh.radius x).le, ds]
  norm_num

theorem affine_tangent (hh : Oval h) :
    affD h (γ h) = fun x => root h x • (tangent x).val := by
  funext x
  rw [affD, (γ_deriv hh x).deriv,smul_smul]
  congr 1
  rw [← root_cube hh x, ← root_sq hh x]
  field_simp [(root_pos hh x).ne']

theorem affine_normal (hh : Oval h) (x : ℝ) :
    normal h x = (ds h x)⁻¹ •
      (root h x • (-(u x).val) + deriv (root h) x • (tangent x).val) := by
  rw [normal,affine_tangent hh,affD]
  exact congrArg ((ds h x)⁻¹ • ·)
    ((((contDiff_infty_iff_deriv.mp (root_smooth hh)).1 x).hasDerivAt.smul
      (dtangent x)).deriv)

theorem γ_X (A : Body 1) (x : ℝ) : γ (support A) x = A.X (u x) := by
  have hh : ContDiff ℝ ∞ (support A) :=
    GaussFlow.Circle.smooth_of A.smooth.contDiffOn (fun _ => rfl)
  have he : support A x = ⟪A.X (u x),(u x).val⟫ := (A.X_normal (u x)).symm
  have hx : A.X (u x) ∈ A.K :=
    (A.smooth.isC2Plus.isOuterNormal_gradient_sphere (u x)).mem
  have hm : IsLocalMin (fun y => support A y - ⟪A.X (u x),(u y).val⟫) x := by
    refine Filter.Eventually.of_forall fun y => ?_
    change support A x - _ ≤ _
    rw [he, sub_self, sub_nonneg]
    exact ConvexBody.inner_le_innerSupportFun _ hx
  have hv := (hasDerivAt_const x (A.X (u x))).inner ℝ (du x)
  rw [inner_zero_left,add_zero] at hv
  have hd := sub_eq_zero.mp (hm.hasDerivAt_eq_zero
    (((contDiff_infty_iff_deriv.mp hh).1 x).hasDerivAt.fun_sub hv))
  rw [γ,he,hd,decompose]

theorem affine_support (hh : Oval h) (x : ℝ) :
    det (γ h x) (affD h (γ h) x) = sigma h x := by
  rw [affine_tangent hh,γ, show sigma h x = h x * root h x from rfl]
  simp [det]
  linear_combination (h x * root h x) * Real.sin_sq_add_cos_sq x

theorem affine_frame (hh : Oval h) (x : ℝ) :
    det (affD h (γ h) x) (normal h x) = 1 := by
  rw [affine_normal hh,affine_tangent hh]
  simp [det]
  rw [← root_sq hh x]
  field_simp [(root_pos hh x).ne']
  linear_combination root h x * Real.sin_sq_add_cos_sq x

end CentroAffine.Curve
