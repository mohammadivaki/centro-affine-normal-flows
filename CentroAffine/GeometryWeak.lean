import CentroAffine.GeometryBase
import UnifiedFlow.WeakMeasureIdentify
import GaussFlow.CriticalPosition

/-! # The weak equation in Section 4

The support functions converge in the Hausdorff metric. Since their
affine support functions converge uniformly to 1, the curvature
densities converge against every continuous test function to h⁻³.
-/

noncomputable section
open Real Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open UnifiedFlow.Polar (Body)
open ConvexBody (areaMeasure)
open RadiiFlow (dω)

namespace CentroAffine.Geometry
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 170000

variable {B : ℕ → Body 1} {K : ConvexBody Space}

def height (K : ConvexBody Space) (u : Direction) := K.innerSupportFun u.val

theorem height_pos (hi : (0 : Space) ∈ interior (K : Set Space)) (u : Direction) :
    0 < height K u :=
  (K.zero_mem_interior_iff_forall_sphere_pos.mp hi) u

theorem height_cont (K : ConvexBody Space) : Continuous (height K) :=
  Convex.continuous_innerSupportFun_sphere K

/-- The area measure and the 2-affine perimeter will use k = 3 and k = 2,
respectively. -/
theorem integral_limit (hB : Tendsto (fun i => (B i).K) atTop (𝓝 K))
    (hi : (0 : Space) ∈ interior (K : Set Space))
    (hl : ∀ i u, 1 / Real.sqrt 2 ≤ (B i).h u)
    (hc : TendstoUniformly (fun i => affine (B i)) (fun _ => 1) atTop)
    (k : ℕ) (f : C(Direction,ℝ)) {g : ℝ → ℝ} (hg : Continuous g) (hg₁ : g 1 = 1) :
    Tendsto (fun i => ∫ u, f u * g (affine (B i) u) / (B i).h u ^ k ∂dω 1)
      atTop (𝓝 (∫ u, f u / height K u ^ k ∂dω 1)) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := 0) (b := 2)).exists_bound_of_continuousOn hg.continuousOn
  have hp : (0:ℝ) < 1 / Real.sqrt 2 := by positivity
  apply tendsto_integral_filter_of_dominated_convergence
    (fun _ => ‖f‖ * M / (1 / Real.sqrt 2)^k)
  · refine Eventually.of_forall fun i => ?_
    exact ((f.continuous.mul (hg.comp (affine_cont _))).div ((h_cont _).pow _)
      (fun u => pow_ne_zero k ((B i).h_pos u).ne')).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformly_iff.mp hc 1 one_pos] with i ti
    refine Eventually.of_forall fun u => ?_
    have ht := ti u
    rw [Real.dist_eq,abs_lt] at ht
    have hu := hM (affine (B i) u) ⟨(affine_pos (B i) u).le,by linarith⟩
    rw [norm_div,norm_mul,Real.norm_eq_abs ((B i).h u ^ k),abs_of_pos (pow_pos ((B i).h_pos u) _)]
    exact div_le_div₀ (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans hu))
      (mul_le_mul (f.norm_coe_le_norm u) hu (norm_nonneg _) (norm_nonneg _))
      (pow_pos hp _) (pow_le_pow_left₀ hp.le (hl i u) k)
  · exact integrable_const _
  · refine Eventually.of_forall fun u => ?_
    have th : Tendsto (fun i => (B i).h u) atTop (𝓝 (height K u)) :=
      by
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [Metric.tendsto_nhds.mp hB ε hε] with i hi'
        rw [Real.dist_eq,abs_lt]
        have hh : (B i).h u - height K u ≤ dist (B i).K K :=
          UnifiedFlow.WeakMeasure.support_bound _ _ u
        have hh' : height K u - (B i).h u ≤ dist K (B i).K :=
          UnifiedFlow.WeakMeasure.support_bound _ _ u
        rw [dist_comm] at hh'
        exact ⟨neg_lt.mpr ((neg_sub _ _).trans_lt (hh'.trans_lt hi')),hh.trans_lt hi'⟩
    have tg := hg.continuousAt.tendsto.comp (hc.tendsto_at u)
    change Tendsto (fun i => g (affine (B i) u)) atTop (𝓝 (g 1)) at tg
    rw [hg₁] at tg
    have hm := (tg.const_mul (f u)).div (th.pow k) (pow_ne_zero k (height_pos hi u).ne')
    rw [mul_one] at hm
    exact hm

theorem area_test (A : Body 1) (f : C(Direction,ℝ)) :
    (∫ u, f u ∂areaMeasure 1 A.K) = ∫ u, f u * affine A u ^ 3 / A.h u ^ 3 ∂dω 1 := by
  rw [area_measure,integral_withDensity_eq_integral_toReal_smul
    (S_cont A).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (A.S_pos u).le,smul_eq_mul,affine_cube]
  have hh := A.h_pos u
  field_simp

theorem weak_equation (hB : Tendsto (fun i => (B i).K) atTop (𝓝 K))
    (hi : (0 : Space) ∈ interior (K : Set Space))
    (hl : ∀ i u, 1 / Real.sqrt 2 ≤ (B i).h u)
    (hc : TendstoUniformly (fun i => affine (B i)) (fun _ => 1) atTop) :
    areaMeasure 1 K = (dω 1).withDensity (fun u => ENNReal.ofReal (1 / height K u ^ 3)) := by
  refine UnifiedFlow.WeakMeasure.measure_eq_of_tests (n := 1)
    (ρ := fun u => 1 / height K u ^ 3)
    (continuous_const.div ((height_cont K).pow 3) fun u => pow_ne_zero 3 (height_pos hi u).ne')
    (fun u => one_div_pos.mpr (pow_pos (height_pos hi u) _)) (fun f => ?_)
  have ha := (ConvexBody.continuous_integral_areaMeasure 1 f).continuousAt.tendsto.comp hB
  have hh := integral_limit hB hi hl hc 3 f (g := fun z => z ^ 3) (continuous_id.pow 3)
    (one_pow _)
  have he : (∫ u, f u ∂areaMeasure 1 K) = ∫ u, f u / height K u ^ 3 ∂dω 1 :=
    tendsto_nhds_unique ha (hh.congr' (Eventually.of_forall fun i => (area_test (B i) f).symm))
  simpa only [← mul_div_assoc,mul_one] using he

theorem petty {c : ℝ} (hi : (0 : Space) ∈ interior (K : Set Space)) (hc : 0 < c)
    (he : areaMeasure 1 K = (dω 1).withDensity
      (fun u => ENNReal.ofReal (c / height K u ^ 3))) :
    GaussFlow.IsEllipsoid K := by
  apply GaussFlow.critical_equation (n := 1) (by decide) hi hc
  rw [he]
  congr 1
  funext u
  change ENNReal.ofReal (c / height K u ^ 3) = ENNReal.ofReal (c * height K u ^ (-((1+1:ℕ):ℝ)-1))
  rw [show -((1+1:ℕ):ℝ)-1 = -((3:ℕ):ℝ) by norm_num,
    Real.rpow_neg (height_pos hi u).le,Real.rpow_natCast,div_eq_mul_inv]

end CentroAffine.Geometry
namespace CentroAffine
open CentroAffine.Geometry

theorem Planar.ellipse {f : Profile} (_h : Planar f) (he : ∀ x, sigma f x = sigma f 0) :
    ∀ A : Body 1, f = A.h ∘ GaussFlow.Circle.u → GaussFlow.IsEllipsoid A.K := by
  rintro A rfl
  have hc : 0 < affine A (direction 0) := affine_pos A _
  apply petty A.inside (pow_pos hc 3)
  rw [area_measure]
  congr 1
  funext u
  obtain ⟨x,rfl⟩ := GaussFlow.Circle.surjective u
  have hh : affine A (direction x) = affine A (direction 0) :=
    (sigma_eq A x).symm.trans ((he x).trans (sigma_eq A 0))
  rw [← hh,affine_cube]
  change ENNReal.ofReal (A.S (direction x)) =
    ENNReal.ofReal (A.h (direction x) ^ 3 * A.S (direction x) / A.h (direction x) ^ 3)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (A.h_pos _).ne')]

end CentroAffine
